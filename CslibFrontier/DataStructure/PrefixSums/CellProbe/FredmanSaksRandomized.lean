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
# Update-prefix chronogram lower bounds for dynamic prefix parity

Barrel module extending `CslibFrontier/DataStructure/PrefixSums/CellProbe/LowerBound.lean` with
**update-prefix variants** of the chronogram lower bound for dynamic prefix parity, crediting the
chronogram method of Fredman and Saks [FredmanSaks1989] and the partial-sums exposition of
Pătraşcu and Demaine [PatrascuDemaine2006], §3.1:

1. **Deterministic schemes with amortized updates** (`FredmanSaksRandomized.Amortized`):
   step-indexed schemes `D : Cslib.CellProbe.IndexedScheme Op Result S w` bounded in total
   (amortized) update probes across bit-reversed update-only sequences, giving both a sum-form
   lower bound on actual single-query probes (`card_fs_mul_le_sum_probes`, with no query-budget
   premise) and pointwise probe-depth / logarithmic bounds (`le_mul_of_amortized`,
   `log_le_of_amortized`, `log_le_of_amortized_word`) assuming a pointwise bound on actual
   single-query probes on reachable post-update memories.
2. **Las Vegas (zero-error) randomized schemes** (`FredmanSaksRandomized.Randomized`):
   `Cslib.CellProbe.Randomized.Scheme`, via finite-horizon scheme-law fixing
   (`Cslib.CellProbe.Randomized.Scheme.runSeq_eq_indexedSchemeLaw_bind`, [Yao1977]) with
   simultaneous two-budget averaging on expected update probes across update-only sequences and
   actual expected single-query probes (aggregate over `(X, t, q)` in
   `le_mul_expectedProbes_of_randomized`, or pointwise on post-update memories in
   `log_le_of_randomized` and `log_le_of_randomized_word`).
3. **Certified `PrefixSums.spec (ZMod 2)` implementations** (`FredmanSaksRandomized.SpecBridge`):
   update-prefix chronogram bridges to deterministic
   `DataStructure.CellProbe.StateTransitionImpl`, randomized
   `DataStructure.CellProbe.Randomized.StateTransitionImpl`, and `ObliviousSequenceImpl` (reading
   `C.charge` only on `.add` and taking a pointwise bound on actual post-update single-query `.sum`
   probes).

## Main definitions

* `Cslib.DataStructure.PrefixSums.CellProbe.FSInput`: bit-assignment inputs for the `β ^ L`-step
  update-prefix chronogram sequence.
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
  `Cslib.DataStructure.PrefixSums.CellProbe.le_mul_of_amortized`: sum-form (no query-budget
  premise; lower-bounds the sum of actual single-query probes) and probe-depth (pointwise actual
  single-query bound) deterministic update-prefix chronogram bounds for step-indexed schemes.
* `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_amortized`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_amortized_word`: logarithmic deterministic
  update-prefix chronogram lower bounds on `Op n`.
* `Cslib.DataStructure.PrefixSums.CellProbe.le_mul_expectedProbes_of_randomized`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_randomized`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_randomized_word`: Las Vegas randomized
  update-prefix chronogram lower bounds via finite-horizon scheme-law fixing and simultaneous
  two-budget averaging [Yao1977] (aggregate expected single-query bound over `(X, t, q)` in
  `le_mul_expectedProbes_of_randomized`; pointwise expected single-query bounds in the logarithmic
  forms).
* `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_prefixSums_det_stateTransitionImpl`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_prefixSums_rand_stateTransitionImpl`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_prefixSums_obliviousSequenceImpl`:
  update-prefix chronogram bridges to certified `PrefixSums.spec (ZMod 2)` implementations
  (reading `C.charge` on `.add` only and bounding actual post-update `.sum` probes).

## Scope

* **Relation to Fredman–Saks (1989) and Pătraşcu–Demaine (2006):** these theorems are
  **update-prefix variants** using the chronogram method of [FredmanSaks1989] and the partial-sums
  exposition of [PatrascuDemaine2006], §3.1, with substantive differences from both references.
  Fredman and Saks ([FredmanSaks1989], STOC 1989, Section 4, Theorem 3' and Eq. (2)) lower-bound
  work over alternating updates and queries, count writes across that mixed history, and give
  `log (b w log n)` in the denominator; Pătraşcu and Demaine ([PatrascuDemaine2006], Section 3.1)
  work in the regime where word width is at least `log n`. By contrast, the Lean results here use
  bit-reversed update-only prefixes (`fsUpdates` / `fsPrefix`), count update probes (both reads and
  writes across the update-only sequence), give a separate single-query conclusion, and (in the
  randomized proof) fix a finite-horizon scheme law (`indexedSchemeLaw (β ^ L + 1)`) via
  simultaneous two-budget averaging ([Yao1977]).
* **Initial potential inside the logarithm base:** the logarithmic lower bounds fold `initPot`
  (or `C.initPotential`) additively into the update cost `initPot + tu` inside the base
  `β = max 32 (32 * (initPot + tu) * ((c + 1) * w + 1))` (and `64 * (initPot + tu) * ...` in the
  randomized case), via the coarse bound `initPot ≤ β ^ L * initPot`. Consequently, the full
  asymptotic trade-off `t_q = Ω(log n / log (t_u (w + 1)))` (for constant `c`) applies when
  `initPot = O(tu)` (in particular `initPot = 0`), whereas `initPot = Θ(n)` makes `Nat.log β n`
  degenerate.
* **Query-probe hypotheses (sum-form, aggregate expected, and pointwise):** not every theorem in
  this directory assumes a pointwise per-query `htq`:
  - `card_fs_mul_le_sum_probes` takes **no query-budget premise**; under `htu` and the parameter
    coupling `hH : (S * 2 ^ w + 1) ^ (16 * tu) ≤ 2 ^ (β / 2)` (coupling radix, update budget, and
    cell space/width), it directly lower-bounds the sum of actual single-query probes over
    `(X, t, q)`.
  - `le_mul_expectedProbes_of_randomized` assumes an **aggregate expected** bound (`htq`) summed
    over `(X, t, q)` (together with `htu` and `hH : (S * 2 ^ w + 1) ^ (32 * Tu) ≤ 2 ^ (β / 2)`).
  - The pointwise probe-depth, logarithmic, and bridge forms (`le_mul_of_amortized`,
    `log_le_of_amortized`, `log_le_of_amortized_word`, `log_le_of_randomized`,
    `log_le_of_randomized_word`, and the three `SpecBridge` bridges) assume a **pointwise** bound
    `htq` on actual single-query probes
    `(D.step ops.length (.query i)).probes (D.runSeq ops).2 ≤ tq` (or
    `(P.step (.sum len)).probes (P.runSeq ops).2 ≤ tq`), and in the randomized case actual expected
    probes `P.expectedStepProbes ops (.query i) ≤ tq` (or
    `P.expectedStepProbes ops (.sum len) ≤ tq`) averaged over `P.init` and all internal coins of
    `ops` and the query, on `fsPrefix` post-prefix memories (`le_mul_of_amortized`) or memories
    reachable after arbitrary update-only sequences `ops` (logarithmic and bridge forms).
* **Mutating queries, actual query probes, and unused `.sum` charges in `SpecBridge`:** the
  hypotheses allow both reads and writes during queries (including schemes that mutate memory and
  spend saved potential during queries) and impose a bound on **actual query probes** rather than on
  an amortized query charge. Accordingly, an amortized query charge alone does not give the required
  probe bound: all three bridges in `FredmanSaksRandomized.SpecBridge` read `C.charge` only on
  in-bounds `.add` operations (`htu`) and leave `C.charge` on `.sum` unused (unlike the fully
  amortized Pătraşcu–Demaine bridge in `InformationTransfer.lean`, which reads `C.charge` on both
  `.add` and `.sum`). In the `FredmanSaksRandomized` test suite, the `n = 4` buffered witness
  `bufferedPrefix4Impl` (`witness_buffered_sum_charge_lt_postUpdate_probes`) spends saved potential
  during queries, satisfies the deterministic bridge's query premise `htq` at `tq = 10` (its actual
  query probe count), and fails it at `tq = 2` (its amortized `.sum` charge).
* **Preserved public names:** existing public theorem names (`le_mul_of_amortized`,
  `log_le_of_amortized`, `log_le_of_amortized_word`, `log_le_of_randomized`, etc.) are retained for
  API stability; all have the update-prefix chronogram scope documented above.

## References

* [M. L. Fredman and M. E. Saks, *The cell probe complexity of dynamic data
  structures*][FredmanSaks1989]
* [M. Pătraşcu and E. D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe
  Model*][PatrascuDemaine2006]
* [A. C.-C. Yao, *Probabilistic Computations: Toward a Unified Measure of Complexity*][Yao1977]
-/
