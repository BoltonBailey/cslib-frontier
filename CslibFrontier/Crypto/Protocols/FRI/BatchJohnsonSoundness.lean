/-
Copyright (c) 2026 Mayank Rathee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FRI.BatchSoundness
public import CslibFrontier.Crypto.Protocols.FRI.JohnsonSoundness
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Smooth Summed Batched FRI IOP Soundness, Closed-Form Bounds, and BCS-FRI ROM Composition

This module proves whole-protocol batched FRI soundness and BCS-FRI ROM composition bounds,
combining the round-`0` unweighted affine-word escape bounds of
`CslibFrontier.Crypto.Protocols.FRI.BatchSoundness` with the per-round telescoping degree-`(l⁽ⁱ⁾-1)`
curve folding budgets of `CslibFrontier.Crypto.Protocols.FRI.Soundness` and
`CslibFrontier.Crypto.Protocols.FRI.JohnsonSoundness` through the generic interactive IOP union
bounds `Cslib.Crypto.Protocols.BCS.iopCommitPhase_map_true_le_sum` and
`Cslib.Crypto.Protocols.BCS.iopInteractiveGame_le_sum`
(`CslibFrontier.Crypto.Protocols.BCS.Interactive`), yielding unconditional whole-protocol
commit-phase, interactive IOP, and adaptive two-channel BCS random-oracle soundness upper bounds
for the `(params.m + 2)`-round smooth batched FRI protocol
`Cslib.Crypto.Protocols.FRI.friSmoothBatchIOP` (per-round folding arity `l⁽ⁱ⁾ = 2 ^ stepLog i ≥ 2`,
including binary 2-to-1 schedules via `FRISmoothParams.binary`) across the
unique-decoding, discrete Guruswami–Sudan, closed-form Johnson, and `η`-gap regimes
([BenSassonCarmonIshaiKoppartySaraf2020], accepted *Journal of the ACM* 2023 manuscript,
Section 8.2 on printed pp. 36–40 and Section 8.2.1 on printed pp. 41–43;
[BenSassonChiesaSpooner2016]; [ChiesaYogev2024]).

## Scope and relationship to the source theorems

* **Lemma 8.2, Section 8.2.1, Theorem 8.3, and BCS ROM (`bcs16`):**
  In [BenSassonCarmonIshaiKoppartySaraf2020], **Lemma 8.2** (printed pp. 38–39, Eq. (8.5)) bounds
  the batched FRI commit-phase failure probability `ε_C` and is proved in **Section 8.2.1**
  (printed pp. 41–43) via the union bound over bad events `E⁽⁰⁾, E⁽¹⁾, …, E⁽ʳ⁾` (Eqs. (8.6)–(8.10)
  on printed p. 42) and telescoping across active domains (printed p. 43).
  **Theorem 8.3** (printed p. 39, proved on printed p. 40 by applying Lemma 8.2) combines commit
  failure `ε_C` with `q` independent query repetitions (`≤ α ^ q`) to obtain interactive IOP
  soundness `ε_C + α ^ q` for tuple correlated agreement `batchCorrAgreeLang t α`. Both Lemma 8.2
  and Theorem 8.3 are **interactive IOP theorems**; all `bcsSoundnessGame` results in this module
  are separate **two-channel BCS random-oracle compiler compositions**
  ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024]).
* **Round-`0` event vs. Section 8.2.1 `E⁽⁰⁾` (defined before Eq. (8.8)), cutoffs, and `t = 0`:**
  Section 8.2.1 (printed pp. 41–42) defines the round-`0` bad event `E⁽⁰⁾` **immediately before
  Eq. (8.8)**—while Eq. (8.8) bounds its probability—via `μ⁽⁰⁾`-weighted agreement of the reported
  oracle `f⁽⁰⁾` strictly above `α⁽⁰⁾(ρ, m) = max(α, √ρ · (1 + 1 / (2 * m)))`, where `μ⁽⁰⁾(s) = 1`
  only where `f⁽⁰⁾(s) = stmt.eval x s` and `0` otherwise. High `μ⁽⁰⁾`-weighted agreement of `f⁽⁰⁾`
  implies at least as much unweighted agreement of `stmt.eval x`, whereas reporting
  `f⁽⁰⁾ ≠ stmt.eval x` everywhere makes `μ⁽⁰⁾ ≡ 0` and shows why the reverse implication can fail
  (in Lean's round ordering, `x = c₀.batchCoeffs` is sampled in round `0` before `f⁽⁰⁾` is chosen in
  round `1`, and `friSmoothDoomed` absorbs any discrepancy `f⁽⁰⁾ ≠ stmt.eval x` via
  `sum_agree_friSmoothOracleFilterWeight_le`). Containment therefore depends on comparing cutoffs:
  - For integer parameters `n = 2 ^ d`, `B = n - e - 1`, and `stmt ∉ params.batchProximityLang t e`,
    Lean's unweighted `stmt.eval x` round-`0` event (`> B / n`) contains `E⁽⁰⁾` whenever
    `B / n ≤ α⁽⁰⁾(ρ, m)` (general integer `(e, α, m)` cutoffs can differ, e.g. at `n = 16, k = 4,
    e = 7, α = 1 / 2, m = 3` where `> 8 / 16` admits nine positions while `> 7 / 12` starts at ten).
  - In the real-`α` commit-phase bounds (`> ⌊α₀ * 2 ^ d⌋₊`, bridged to integer proximity via
    `friBatchFloorThreshold_bounds` from `BatchProtocol.lean`),
    `friSmoothBatchCommitGame_le_of_johnson` uses `α₀ = max(α, √ρ · (1 + 1 / (2 * mJ)))`, so at
    matching Johnson multiplicity `mJ = m` (or whenever `m ≤ mJ`) the cutoffs satisfy
    `α₀ ≤ α⁽⁰⁾(ρ, m)` and Lean's unweighted round-`0` event **unconditionally contains** `E⁽⁰⁾`.
  - By contrast, `friSmoothBatchCommitGame_le_of_unique` uses `α₀ = max(α, (1 + ρ) / 2)` and
    contains `E⁽⁰⁾` under the explicit condition `(1 + ρ) / 2 ≤ α⁽⁰⁾(ρ, m)` (failing in general when
    `(1 + ρ) / 2 > α⁽⁰⁾(ρ, m)`: on `𝔽₁₇ˣ` with `n = 16, k = 4, α = 1 / 2, m = 3`, the paper's cutoff
    is `7 / 12` while the unique-decoding cutoff is `5 / 8`, and setting the base word to `0` on
    `10` positions and `X⁴` on `6` positions with direction `X⁴` satisfies common agreement
    `≤ 4 ≤ 8` yet, at batching scalar `0` with reported oracle equal to the base word so all weights
    are `1`, achieves `10` agreeing positions—clearing `7 / 12` while missing strict `> 5 / 8`).
    Likewise, `friSmoothBatchCommitGame_le_of_johnson_eta` uses `α₀ = max(α, √ρ + η)` and contains
    `E⁽⁰⁾` under the explicit condition `√ρ + η ≤ α⁽⁰⁾(ρ, m)` (for example when `η ≤ √ρ / (2 * m)`
    or `√ρ + η ≤ α`).
  All `t`-uniform theorems state **probability upper bounds** (at `t = 0`, `stmt.eval x = stmt.base`
  is independent of `x` and has round-`0` escape probability `0`).
* **Query schedules and read budgets:**
  `params.proofOracleQueries = kFinal + q * (aritySum + m + 2)` (`length_friSmoothBatchIOP_queries`,
  specializing to `kFinal + q * (3 * m + 2)` at `l⁽ⁱ⁾ = 2`) is the exact committed-proof-oracle
  opening list length (so verifier Merkle cost `q_V = params.proofOracleQueries * (L_path + 1)` is
  independent of `t`), while `friSmoothBatchInputQueries` is the `q`-position direct-read schedule
  and `batchInputWordReads t = (t + 1) * q` /
  `batchTotalWordQueries t = kFinal + q * (aritySum + m + t + 3)` are direct-read and combined
  word-query **budgets** (as an execution can reject early).
* **Original explicit Siegel constants, direct `η`, and smooth `2 ^ stepLog i`-to-1 folding:**
  `friSmoothBatchJohnsonCommitError`
  (`(2 - 1 / 2 ^ totalLog) * 1800 * (mJ + 1) ^ 6 * (2 ^ d) ^ 2 / (ρ * |F|)`) and
  `friSmoothBatchJohnsonEtaCommitError`
  (`(2 - 1 / 2 ^ totalLog) * 115200 * (2 ^ d) ^ 2 / (ρ * η ^ 6 * |F|)`, using `η` directly rather
  than `min(η, √ρ / 20)` in Eq. (1.3)) are this library's **original explicit Siegel finite bounds**
  for smooth per-round folding arity `l⁽ⁱ⁾ = 2 ^ stepLog i ≥ 2` (specializing to binary `l⁽ⁱ⁾ = 2`
  with `(2 - 1 / 2 ^ m)` via `FRISmoothParams.binary`; `mJ ≥ 1` vs. the paper's `m ≥ 3`), not
  uniformly smaller at small `mJ` than the displayed `(m + 1 / 2) ^ 7 / (2 * ρ ^ (3 / 2))` +
  `(2 * m + 1) * (|D⁰| + 1) / √ρ · ∑ l⁽ⁱ⁾` expressions of JACM Lemma 8.2 / Theorem 8.3. Exact
  correspondence with the paper's displayed constants remains open on `#5968`.

## Main definitions

* `Cslib.Crypto.Protocols.FRI.friSmoothBatchRoundEscape`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchSumError`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchFinalPasses`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchCommitGame`.
* `Cslib.Crypto.Protocols.FRI.friSmoothBatchUniqueCommitError`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchJohnsonCommitError`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchJohnsonEtaCommitError`: closed-form
  `(2 - 1 / 2 ^ totalLog)` smooth batched commit-phase error bounds.

## Main results

* `Cslib.Crypto.Protocols.FRI.friSmoothBatchCommitRound_escape_le_of_weightedCurveEscapePerRound`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchCommitGame_le_of_escape`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchIOP_interactiveGame_le_of_escape`.
* `Cslib.Crypto.Protocols.FRI.friSmoothBatchCommitGame_proximity_le_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchCommitGame_le_of_johnson_discrete`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchCommitGame_proximity_le_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchCommitGame_proximity_le_of_johnson_eta`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchCommitGame_le_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchCommitGame_le_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchCommitGame_le_of_johnson_eta`: unconditional integer-`e`
  and real-`α` (`⌊α₀ * 2 ^ d⌋₊`) smooth batched commit-phase upper bounds in the setting of
  Lemma 8.2.
* `Cslib.Crypto.Protocols.FRI.friSmoothBatchIOP_interactiveGame_proximity_le_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchIOP_interactiveGame_le_of_johnson_discrete`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchIOP_interactiveGame_proximity_le_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchIOP_interactiveGame_proximity_le_of_johnson_eta`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchIOP_interactiveGame_le_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchIOP_sound_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchIOP_interactiveGame_le_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchIOP_sound_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchIOP_interactiveGame_le_of_johnson_eta`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchIOP_sound_of_johnson_eta`: unconditional smooth
  interactive batched FRI soundness bounds and contrapositives in the setting of Theorem 8.3.
* `Cslib.Crypto.Protocols.FRI.friSmoothBatchBCS_romSoundness_bound_of_unique`,
  `FRI.friSmoothBatchBCS_romSoundness_bound_of_prover_verifier_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchBCS_corrAgree_romSoundness_bound_of_unique`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchBCS_romSoundness_bound_of_johnson_discrete`,
  `FRI.friSmoothBatchBCS_romSoundness_bound_of_prover_verifier_of_johnson_discrete`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchBCS_romSoundness_bound_of_johnson`,
  `FRI.friSmoothBatchBCS_romSoundness_bound_of_prover_verifier_of_johnson`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchBCS_romSoundness_bound_of_johnson_eta`,
  `FRI.friSmoothBatchBCS_romSoundness_bound_of_prover_verifier_of_johnson_eta`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBatchBCS_corrAgree_romSoundness_bound_of_johnson`,
  `FRI.friSmoothBatchBCS_corrAgree_romSoundness_bound_of_prover_verifier_of_johnson`: adaptive
  two-channel smooth batched BCS-FRI ROM soundness bounds.

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, *Proximity Gaps for Reed–Solomon
  Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev, *Fast Reed–Solomon Interactive Oracle Proofs
  of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

public section

namespace Cslib.Crypto.Protocols.FRI

section

open scoped BigOperators ENNReal
open Finset Cslib.Code Cslib.OracleComp Cslib.Crypto.Protocols.BCS Cslib.Probability

section SmoothConditionalSummedBridge

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (params : FRISmoothParams F)

/-- **Conditional step (per-round smooth batched folding escape bound assuming
`WeightedCurveEscapePerRound`)**: at folding round `i : Fin params.m` (`pref.length = i.val + 1`)
from a prefix doomed at threshold `B`, the escape probability over a uniform `FRIBatchChal` is at
most `ε_commit i`. -/
theorem friSmoothBatchCommitRound_escape_le_of_weightedCurveEscapePerRound (t : ℕ) {B : ℕ}
    {ε_commit : Fin params.m → ℝ≥0∞} (hesc : WeightedCurveEscapePerRound params B ε_commit)
    (stmt : FRIBatchStmt F params.d t)
    (pref : List (OracleTable params.d F × FRIBatchChal F params.d params.q t))
    {i : Fin params.m} (hlen : pref.length = i.val + 1) (π : OracleTable params.d F)
    (hdoomed : friSmoothBatchDoomed params t B stmt pref) :
    (PMF.uniformOfFintype (FRIBatchChal F params.d params.q t)).toOuterMeasure
        {c | ¬ friSmoothBatchGoodStep params t B stmt pref π c} ≤ ε_commit i := by
  cases pref with
  | nil => cases hlen
  | cons head rest =>
    rw [toOuterMeasure_not_friSmoothBatchGoodStep_cons]
    have htail_len : (friBatchTailTranscript rest).length = i.val := by simpa using hlen
    simpa [Fin.ext_iff, htail_len] using
      friSmoothCommitRound_escape_le_of_weightedCurveEscapePerRound params hesc
        (stmt.eval head.2.batchCoeffs) (friBatchTailTranscript rest) (htail_len ▸ i.isLt) π hdoomed

omit [Fintype F] [DecidableEq F] in
/-- Per-round escape budget vector for `(params.m + 2)`-round `friSmoothBatchIOP`. -/
@[expose] noncomputable def friSmoothBatchRoundEscape (ε_batch : ℝ≥0∞) (e : ℕ)
    (ε_commit : Fin params.m → ℝ≥0∞) : Fin (params.m + 2) → ℝ≥0∞ :=
  Fin.cases ε_batch (friSmoothRoundEscape params e ε_commit)

omit [Fintype F] [DecidableEq F] in
/-- Summed interactive smooth batched FRI soundness error
`ε_batch + (∑ i : Fin m, ε_commit i) + ((2 ^ d - e - 1) / 2 ^ d) ^ q`. -/
@[expose] noncomputable def friSmoothBatchSumError (ε_batch : ℝ≥0∞) (e : ℕ)
    (ε_commit : Fin params.m → ℝ≥0∞) : ℝ≥0∞ :=
  ε_batch + friSmoothSumError params e ε_commit

omit [Fintype F] [DecidableEq F] in
/-- Exact sum of `friSmoothBatchRoundEscape` across all `m + 2` rounds of `friSmoothBatchIOP`. -/
theorem sum_friSmoothBatchRoundEscape_eq (ε_batch : ℝ≥0∞) (e : ℕ)
    (ε_commit : Fin params.m → ℝ≥0∞) :
    (∑ j : Fin (params.m + 2), friSmoothBatchRoundEscape params ε_batch e ε_commit j) =
      friSmoothBatchSumError params ε_batch e ε_commit := by
  rw [Fin.sum_univ_succ, friSmoothBatchRoundEscape, Fin.cases_zero, friSmoothBatchSumError,
    ← sum_friSmoothRoundEscape_eq_friSmoothSumError]
  rfl

omit [Fintype F] [DecidableEq F] in
/-- Post-commit single-query acceptance predicate for an `(m + 1)`-round smooth batched commit
prefix `pref` and final committed oracle `πFinal`. -/
@[expose] def friSmoothBatchFinalPasses (t : ℕ) (stmt : FRIBatchStmt F params.d t)
    (pref : List (OracleTable params.d F × FRIBatchChal F params.d params.q t))
    (πFinal : OracleTable params.d F) (s : Fin (2 ^ params.d)) : Prop :=
  match pref with
  | [] => False
  | (_, c₀) :: rest =>
    friSmoothFinalPasses params (stmt.eval c₀.batchCoeffs) (friBatchTailTranscript rest) πFinal s

omit [DecidableEq F] in
/-- Smooth batched FRI commit-phase game (interactive commit-phase setting of
[BenSassonCarmonIshaiKoppartySaraf2020], Lemma 8.2 on printed pp. 38–39 and Section 8.2.1 on
printed pp. 41–43): runs `m + 1` interactive commit rounds (round `0` batching plus `m` smooth
folding rounds) and samples `πFinal ← P pref`, returning `true` iff strictly more than `B`
starting positions in `Fin (2 ^ d)` pass `friSmoothBatchFinalPasses`. -/
@[expose] noncomputable def friSmoothBatchCommitGame (t B : ℕ) (stmt : FRIBatchStmt F params.d t)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t)) : PMF Bool :=
  (iopRunRounds P (params.m + 1) []).bind fun pref =>
    (P pref).map fun πFinal =>
      letI : DecidablePred (fun s => friSmoothBatchFinalPasses params t stmt pref πFinal s) :=
        Classical.decPred _
      decide
        (B < (Finset.univ.filter fun s =>
          friSmoothBatchFinalPasses params t stmt pref πFinal s).card)

section EscapeUnionBounds

variable (t : ℕ) {e : ℕ} {ε_batch : ℝ≥0∞} {ε_commit : Fin params.m → ℝ≥0∞}
  (hbatch : SmoothBatchRound0Escape params t e ε_batch)
  (hesc : WeightedCurveEscapePerRound params (2 ^ params.d - e - 1) ε_commit)
include hbatch hesc

private theorem friSmoothBatchPerRoundEscape_of_escape :
    ∀ stmt ∉ params.batchProximityLang t e,
      ∀ (j : Fin (params.m + 2)) pref π,
        pref.length = j.val →
        friSmoothBatchDoomed params t (2 ^ params.d - e - 1) stmt pref →
        (PMF.uniformOfFintype (FRIBatchChal F params.d params.q t)).toOuterMeasure
          {c | ¬ friSmoothBatchGoodStep params t (2 ^ params.d - e - 1) stmt pref π c} ≤
        friSmoothBatchRoundEscape params ε_batch e ε_commit j := by
  intro stmt hfar j pref π hlen hdoomed
  cases j using Fin.cases with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hlen, friSmoothBatchRoundEscape, Fin.cases_zero]
    exact friSmoothBatchRound0_escape_le_of_escape params t hbatch hfar π
  | succ k =>
    rw [friSmoothBatchRoundEscape, Fin.cases_succ]
    by_cases hk : k.val < params.m
    · simp only [friSmoothRoundEscape, hk, ↓reduceDIte]
      exact friSmoothBatchCommitRound_escape_le_of_weightedCurveEscapePerRound params t hesc stmt
        pref (i := ⟨k.val, hk⟩) hlen π hdoomed
    · have hk_eq : k.val = params.m := by omega
      simpa only [friSmoothRoundEscape, hk, ↓reduceDIte] using
        friSmoothBatchQueryRound_escape_le params t (2 ^ params.d - e - 1) stmt pref
          (by simpa only [Fin.val_succ, hk_eq] using hlen) π hdoomed

variable {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchProximityLang t e)
  (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t))
include hfar

/-- **Conditional step (smooth batched FRI commit-phase union bound assuming
`SmoothBatchRound0Escape` and `WeightedCurveEscapePerRound`)**. -/
theorem friSmoothBatchCommitGame_le_of_escape :
    friSmoothBatchCommitGame params t (2 ^ params.d - e - 1) stmt P true ≤
      ε_batch + ∑ i : Fin params.m, ε_commit i := by
  have hrbr := friSmoothBatchIOP_rbrSound params t e
  refine (iopCommitPhase_map_true_le_sum (hrbr.init_doomed stmt hfar) (hrbr.step_doomed stmt)
    (params.m + 1) (Fin.cases ε_batch ε_commit)
    (fun j pref π hlen hdoomed => ?_) P _
    (fun pref πFinal hlen hdoomed => ?_)).trans_eq (by rw [Fin.sum_univ_succ, Fin.cases_zero]; rfl)
  · have hbound := friSmoothBatchPerRoundEscape_of_escape params t hbatch hesc stmt hfar
      j.castSucc pref π hlen hdoomed
    cases j using Fin.cases <;>
      simpa [friSmoothBatchRoundEscape, friSmoothRoundEscape] using hbound
  · cases pref with
    | nil => cases hlen
    | cons head rest =>
      have hcard := card_filter_friSmoothFinalPasses_le_of_friSmoothDoomed params
        (by simpa [List.length_cons] using hlen) πFinal hdoomed
      exact decide_eq_false <| not_lt_of_ge <| (congrArg Finset.card <| Finset.ext fun s => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl).trans_le hcard

/-- **Conditional step (summed interactive soundness for `friSmoothBatchIOP` assuming
`SmoothBatchRound0Escape` and `WeightedCurveEscapePerRound`)**. -/
theorem friSmoothBatchIOP_interactiveGame_le_of_escape :
    iopInteractiveGame (friSmoothBatchIOP params t) stmt P true ≤
      friSmoothBatchSumError params ε_batch e ε_commit :=
  (iopInteractiveGame_le_sum (friSmoothBatchIOP_rbrSound params t e)
    (friSmoothBatchRoundEscape params ε_batch e ε_commit)
    (friSmoothBatchPerRoundEscape_of_escape params t hbatch hesc) hfar P).trans_eq
    (sum_friSmoothBatchRoundEscape_eq params ε_batch e ε_commit)

end EscapeUnionBounds

omit [DecidableEq F] in
/-- Closed-form telescoping commit-phase error `(2 - 1 / 2 ^ totalLog) * (2 ^ d / |F|)` in the
unique-decoding regime. -/
@[expose] noncomputable def friSmoothBatchUniqueCommitError : ℝ :=
  (2 - (1 : ℝ) / (2 : ℝ) ^ params.totalLog) * ((2 ^ params.d : ℝ) / (Fintype.card F : ℝ))

omit [DecidableEq F] in
/-- Closed-form telescoping Siegel commit-phase error upper bound across round-`0` batching and all
`m` smooth folding rounds of `friSmoothBatchIOP` with multiplicity parameter `mJ` (original
explicit Siegel finite bound). -/
@[expose] noncomputable def friSmoothBatchJohnsonCommitError (mJ : ℕ) : ℝ :=
  (2 - (1 : ℝ) / (2 : ℝ) ^ params.totalLog) *
    (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
      (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ)))

omit [DecidableEq F] in
/-- Closed-form telescoping Siegel `η`-gap commit-phase error upper bound across round-`0` batching
and all `m` smooth folding rounds of `friSmoothBatchIOP` (using `η` directly rather than
`min(η, √ρ / 20)` in Eq. (1.3)). -/
@[expose] noncomputable def friSmoothBatchJohnsonEtaCommitError (η : ℝ) : ℝ :=
  (2 - (1 : ℝ) / (2 : ℝ) ^ params.totalLog) *
    (115200 * ((2 ^ params.d : ℝ) ^ 2) /
      (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (η ^ 6) * (Fintype.card F : ℝ)))

end SmoothConditionalSummedBridge

end

section

open scoped BigOperators ENNReal
open Finset Cslib.Code Cslib.OracleComp Cslib.Crypto.Protocols.BCS Cslib.Probability

section Helpers

/-- Combine an `ℝ≥0∞` ratio with a finite sum of ratios over a common denominator. -/
private theorem add_sum_natCast_div_ennreal {ι : Type*} (B₀ : ℕ) (s : Finset ι)
    (x : ι → ℕ) (D : ℕ) :
    ((B₀ : ℝ≥0∞) / (D : ℝ≥0∞)) + (∑ i ∈ s, ((x i : ℕ) : ℝ≥0∞) / (D : ℝ≥0∞)) =
      ((B₀ + ∑ i ∈ s, x i : ℕ) : ℝ≥0∞) / (D : ℝ≥0∞) := by
  simp only [Nat.cast_add, Nat.cast_sum, div_eq_mul_inv, add_mul, Finset.sum_mul]

/-- Nonnegativity of `1 - 1 / 2 ^ m`. -/
private theorem one_sub_inv_two_pow_nonneg (m : ℕ) : 0 ≤ 1 - (1 : ℝ) / (2 : ℝ) ^ m :=
  sub_nonneg.mpr <| div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)

/-- Nonnegativity of `2 - 1 / 2 ^ m`. -/
private theorem two_sub_inv_two_pow_nonneg (m : ℕ) : 0 ≤ 2 - (1 : ℝ) / (2 : ℝ) ^ m := by
  linarith [one_sub_inv_two_pow_nonneg m]

/-- Cast and bound `((2 ^ d - e - 1) / 2 ^ d) ^ q` by `ENNReal.ofReal (α ^ q)`. -/
private theorem query_pow_le_ofReal_pow {d e q : ℕ} {α : ℝ}
    (hq_lt : (((2 ^ d - e - 1 : ℕ) : ℝ) / (2 ^ d : ℝ)) < α) :
    (((2 ^ d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ d : ℝ≥0∞)) ^ q ≤ ENNReal.ofReal (α ^ q) := by
  have hr_nn : 0 ≤ ((2 ^ d - e - 1 : ℕ) : ℝ) / (2 ^ d : ℝ) := by positivity
  rw [show (2 ^ d : ℝ≥0∞) = ((2 ^ d : ℕ) : ℝ≥0∞) by norm_cast,
    ← ENNReal.ofReal_div_natCast _ _ (by positivity), Nat.cast_pow, Nat.cast_ofNat,
    ← ENNReal.ofReal_pow hr_nn q]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr_nn hq_lt.le q)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (params : FRISmoothParams F)

omit [DecidableEq F] in
/-- When `2 ^ d ≤ B`, strict threshold acceptance `B < card` in `friSmoothBatchCommitGame` has
probability zero. -/
private theorem friSmoothBatchCommitGame_eq_zero_of_two_pow_le (t B : ℕ) (hB : 2 ^ params.d ≤ B)
    (stmt : FRIBatchStmt F params.d t)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t)) :
    friSmoothBatchCommitGame params t B stmt P true = 0 := by
  have hconst (pref πFinal) :
      letI : DecidablePred (fun s => friSmoothBatchFinalPasses params t stmt pref πFinal s) :=
        Classical.decPred _
      decide (B < (Finset.univ.filter fun s =>
        friSmoothBatchFinalPasses params t stmt pref πFinal s).card) = false :=
    decide_eq_false <| not_lt_of_ge <|
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)).trans hB
  simp only [friSmoothBatchCommitGame, hconst]
  change ((iopRunRounds P (params.m + 1) []).bind fun pref =>
    (P pref).map (Function.const _ false)) true = 0
  simp only [PMF.map_const, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]

omit [DecidableEq F] in
/-- Real-to-integer floor threshold bridge for `friSmoothBatchCommitGame`. -/
private theorem friSmoothBatchCommitGame_le_of_floor (t : ℕ) {α α₀ : ℝ} {ε_C : ℝ≥0∞}
    (hα₀_nn : 0 ≤ α₀) (hα_le_α₀ : α ≤ α₀) {stmt : FRIBatchStmt F params.d t}
    (hagree_le : ∀ (D' : Finset (Fin (2 ^ params.d))) (v₀ : OracleTable params.d F),
      v₀ ∈ params.initialCode →
      ∀ v : Fin t → OracleTable params.d F, (∀ j, v j ∈ params.initialCode) →
        (∀ s ∈ D', stmt.base s = v₀ s ∧ ∀ j, stmt.terms j s = v j s) →
        (D'.card : ℝ) / (2 ^ params.d : ℝ) ≤ α)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t))
    (hprox : ∀ e₀ : ℕ, stmt ∉ params.batchProximityLang t e₀ →
      (e₀ : ℝ) / (2 ^ params.d : ℝ) < 1 - α₀ →
      friSmoothBatchCommitGame params t (2 ^ params.d - e₀ - 1) stmt P true ≤ ε_C) :
    friSmoothBatchCommitGame params t ⌊α₀ * (2 ^ params.d : ℝ)⌋₊ stmt P true ≤ ε_C := by
  by_cases hα₀_lt : α₀ < 1
  · obtain ⟨hiff, _, hB_eq, _, he_lt⟩ :=
      friBatchFloorThreshold_bounds params.initialCode t stmt hα₀_nn hα₀_lt
    exact hB_eq ▸ hprox _ (hiff.mp fun D' v₀ hv₀ v hv hag =>
      (hagree_le D' v₀ hv₀ v hv hag).trans hα_le_α₀) he_lt
  · have h2le : 2 ^ params.d ≤ ⌊α₀ * (2 ^ params.d : ℝ)⌋₊ := Nat.le_floor <| by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, one_mul] using
        mul_le_mul_of_nonneg_right (not_lt.mp hα₀_lt) (by positivity : (0 : ℝ) ≤ (2 ^ params.d : ℝ))
    simp [friSmoothBatchCommitGame_eq_zero_of_two_pow_le params t _ h2le stmt P]

/-- Real-density `batchCorrAgreeLang` to integer `batchProximityLang` bridge for
`friSmoothBatchIOP`. -/
private theorem friSmoothBatchIOP_interactiveGame_le_of_corrAgree_le (t : ℕ) {α ε_C : ℝ}
    (hε_nn : 0 ≤ ε_C) (hα_pos : 0 < α)
    {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchCorrAgreeLang t α)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t))
    (hprox : ∀ e : ℕ, stmt ∉ params.batchProximityLang t e →
      (e : ℝ) / (2 ^ params.d : ℝ) ≤ 1 - α →
      iopInteractiveGame (friSmoothBatchIOP params t) stmt P true ≤
        ENNReal.ofReal ε_C + (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^
          params.q) :
    iopInteractiveGame (friSmoothBatchIOP params t) stmt P true ≤
      ENNReal.ofReal (ε_C + α ^ params.q) := by
  by_cases hα_le : α ≤ 1
  · rw [FRISmoothParams.batchCorrAgreeLang,
      friBatchCorrAgreeLang_eq_proximityLang params.initialCode t hα_le] at hfar
    obtain ⟨_, hq_lt, he_le⟩ := friBatchCeilThreshold_bounds params.d hα_pos hα_le
    refine (hprox _ hfar he_le).trans ?_
    rw [ENNReal.ofReal_add hε_nn (pow_nonneg hα_pos.le _)]
    exact add_le_add le_rfl (query_pow_le_ofReal_pow hq_lt)
  · have h1pow : (1 : ℝ) ≤ α ^ params.q := one_le_pow₀ (not_le.mp hα_le).le
    exact (PMF.coe_le_one _ true).trans <| ENNReal.ofReal_one.symm.trans_le <|
      ENNReal.ofReal_le_ofReal (by linarith)

omit [DecidableEq F] in
/-- Upper-bound `friSmoothBatchRBRError` at ceiling threshold `2 ^ d - ⌈α * 2 ^ d⌉₊`. -/
private theorem friSmoothBatchRBRError_ceil_le (ε_batch : ℝ≥0∞) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 1) (B_commit : ℕ) :
    friSmoothBatchRBRError params ε_batch (2 ^ params.d - ⌈α * (2 ^ params.d : ℝ)⌉₊) B_commit ≤
      max ε_batch
        (max ((B_commit : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) (ENNReal.ofReal (α ^ params.q))) := by
  obtain ⟨_, hq_lt, _⟩ := friBatchCeilThreshold_bounds params.d hα_pos hα_le
  simp only [friSmoothBatchRBRError, friSmoothRBRError]
  exact max_le_max le_rfl (max_le_max le_rfl (query_pow_le_ofReal_pow hq_lt))

omit [Fintype F] [DecidableEq F] in
/-- Arithmetic slack helper converting `√ρ * (1 + 1 / (2 * mJ)) ≤ α` and `x ≤ 1 - α` into the
Johnson bound condition. -/
private theorem smooth_johnson_slack_of_le {mJ : ℕ} (hmJ : 1 ≤ mJ) {α x : ℝ}
    (hα : Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (1 + 1 / (2 * (mJ : ℝ))) ≤ α)
    (hx : x ≤ 1 - α) :
    0 < α ∧
      x ≤ 1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)) := by
  have hk₀R : (0 : ℝ) < (params.dim 0 : ℝ) := mod_cast params.one_le_dim 0
  have hsq : 0 < Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hmJR : (0 : ℝ) < (mJ : ℝ) := mod_cast hmJ
  have hmul : Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (1 + 1 / (2 * (mJ : ℝ))) =
      Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) +
        Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)) := by ring
  exact ⟨lt_of_lt_of_le (by positivity) hα, by linarith⟩

/-- Combined commit-phase and interactive IOP upper bounds from `SmoothBatchRound0Escape`,
`WeightedCurveGapPerRound`, and a commit-budget bound `≤ E_C`. -/
private theorem friSmoothBatchCommitAndIOP_le_of_gapPerRound (t : ℕ) {e : ℕ} {ε_batch E_C : ℝ≥0∞}
    {B_round : Fin params.m → ℕ} (hbatch : SmoothBatchRound0Escape params t e ε_batch)
    (hgap : WeightedCurveGapPerRound params (2 ^ params.d - e - 1) B_round)
    (hsum : ε_batch + (∑ i : Fin params.m, (B_round i : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ≤ E_C)
    {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchProximityLang t e)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t)) :
    friSmoothBatchCommitGame params t (2 ^ params.d - e - 1) stmt P true ≤ E_C ∧
      iopInteractiveGame (friSmoothBatchIOP params t) stmt P true ≤
        E_C + (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^ params.q := by
  have hesc := weightedCurveEscapePerRound_of_gapPerRound params hgap
  refine ⟨(friSmoothBatchCommitGame_le_of_escape params t hbatch hesc hfar P).trans hsum,
    (friSmoothBatchIOP_interactiveGame_le_of_escape params t hbatch hesc hfar P).trans ?_⟩
  rw [friSmoothBatchSumError, friSmoothSumError, ← add_assoc]
  exact add_le_add hsum le_rfl

omit [Fintype F] in
/-- Combine prover and verifier Merkle hash query budgets for `friSmoothBatchIOP`. -/
private theorem bcsMTCost_friSmoothBatchSoundnessProg (t : ℕ) {encSym : F → List Bool}
    {lang : Set (FRIBatchStmt F params.d t)}
    {P : OracleComp
      (BCSROMSpec (FRIBatchStmt F params.d t) (FRIBatchChal F params.d params.q t))
      (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)}
    {t_MT L_path : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    IsCostBounded bcsMTCost (bcsSoundnessProg (friSmoothBatchIOP params t) encSym lang P)
      (t_MT + params.proofOracleQueries * (L_path + 1)) :=
  isCostBounded_bcsMTCost_bcsSoundnessProg _ _ _ hMT fun x prf hmem =>
    isCostBounded_bcsMTCost_friSmoothBatchVerifyROM params t encSym x prf (hops x prf hmem)

/-- **Conditional step (ceiling-threshold `batchCorrAgreeLang` smooth batched BCS-FRI ROM
soundness assuming `SmoothBatchRound0Escape` and `WeightedCurveGapBound`)**. -/
private theorem friSmoothBatchBCS_corrAgree_romSoundness_bound_of_escape (t : ℕ) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) {B_commit : ℕ} {ε_batch : ℝ≥0∞}
    (hbatch : SmoothBatchRound0Escape params t (2 ^ params.d - ⌈α * (2 ^ params.d : ℝ)⌉₊) ε_batch)
    (hgap : WeightedCurveGapBound params
      (2 ^ params.d - (2 ^ params.d - ⌈α * (2 ^ params.d : ℝ)⌉₊) - 1) B_commit)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp
      (BCSROMSpec (FRIBatchStmt F params.d t) (FRIBatchChal F params.d params.q t))
      (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)}
    {t_FS Q_MT : ℕ} (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothBatchIOP params t) encSym (params.batchCorrAgreeLang t α) P)
      Q_MT) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchCorrAgreeLang t α) P σ true ≤
      ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
          (max ε_batch
              (max ((B_commit : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) (ENNReal.ofReal (α ^ params.q))) +
            ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIBatchChal F params.d params.q t))) +
        ((Q_MT : ℕ) : ℝ≥0∞) *
          (((3 * Q_MT + (params.m + 2) * (t_FS + (params.m + 2)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  rw [FRISmoothParams.batchCorrAgreeLang,
      friBatchCorrAgreeLang_eq_proximityLang params.initialCode t hα_le] at hMT ⊢
  refine (friSmoothBatchBCS_romSoundness_bound_of_escape params t hbatch hgap hdec σ hFS hMT).trans
    ?_
  have := friSmoothBatchRBRError_ceil_le params ε_batch hα_pos hα_le B_commit
  gcongr

end Helpers

end

section

open scoped BigOperators ENNReal
open Finset Cslib.Code Cslib.OracleComp Cslib.Crypto.Protocols.BCS Cslib.Probability

section SmoothUniqueDecoding

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (params : FRISmoothParams F)

omit [DecidableEq F] in
private theorem friSmoothBatchUniqueCommitError_nonneg :
    0 ≤ friSmoothBatchUniqueCommitError params :=
  mul_nonneg (two_sub_inv_two_pow_nonneg params.totalLog) (by positivity)

omit [DecidableEq F] in
private theorem smooth_unique_round0_add_sum_eq :
    (2 ^ params.d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        (∑ i : Fin params.m,
          (((params.arity i - 1) * params.domainSize (i.val + 1) : ℕ) : ℝ≥0∞) /
            (Fintype.card F : ℝ≥0∞)) =
      ((2 * 2 ^ params.d - 2 ^ (params.d - params.totalLog) : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞) := by
  have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.sub_le params.d params.totalLog)
  rw [show (2 ^ params.d : ℝ≥0∞) = ((2 ^ params.d : ℕ) : ℝ≥0∞) by norm_cast,
    add_sum_natCast_div_ennreal, params.sum_arity_sub_one_mul_domainSize,
    show 2 ^ params.d + (2 ^ params.d - 2 ^ (params.d - params.totalLog)) =
      2 * 2 ^ params.d - 2 ^ (params.d - params.totalLog) by omega]

omit [DecidableEq F] in
/-- Exact identity between `((2 * 2 ^ d - 2 ^ (d - totalLog)) : ℝ≥0∞) / |F|` and
`ENNReal.ofReal (friSmoothBatchUniqueCommitError params)`. -/
theorem friSmoothBatchUniqueCommitError_ennreal_eq :
    ((2 * 2 ^ params.d - 2 ^ (params.d - params.totalLog) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) =
      ENNReal.ofReal (friSmoothBatchUniqueCommitError params) := by
  have hr0_nn : 0 ≤ (2 ^ params.d : ℝ) / (Fintype.card F : ℝ) := by positivity
  have hrc_nn : 0 ≤ friSmoothUniqueCommitError params :=
    mul_nonneg (one_sub_inv_two_pow_nonneg params.totalLog) hr0_nn
  rw [← smooth_unique_round0_add_sum_eq, sum_friSmoothUniqueRoundEscape_eq,
    ← ENNReal.ofReal_natCast (Fintype.card F), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_div_of_pos (mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card F),
    ← ENNReal.ofReal_add hr0_nn hrc_nn]
  exact congrArg ENNReal.ofReal <| by
    simp only [friSmoothUniqueCommitError, friSmoothBatchUniqueCommitError]; ring

section BatchTheorems

variable (t : ℕ)

section ProximityIOP

variable {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
  {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchProximityLang t e)
  (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t))
include huniq hfar

omit [DecidableEq F] in
/-- **Unconditional unique-decoding smooth batched FRI commit-phase upper bound
(`batchProximityLang`)**. -/
theorem friSmoothBatchCommitGame_proximity_le_of_unique :
    friSmoothBatchCommitGame params t (2 ^ params.d - e - 1) stmt P true ≤
      ((2 * 2 ^ params.d - 2 ^ (params.d - params.totalLog) : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞) := by
  classical
  exact (friSmoothBatchCommitAndIOP_le_of_gapPerRound params t
    (smoothBatchRound0Escape_of_unique params t huniq)
    (weightedCurveGapPerRound_of_unique params huniq)
    (smooth_unique_round0_add_sum_eq params).le hfar P).1

/-- **Unconditional unique-decoding interactive smooth batched FRI soundness upper bound
(`batchProximityLang`)**. -/
theorem friSmoothBatchIOP_interactiveGame_proximity_le_of_unique :
    iopInteractiveGame (friSmoothBatchIOP params t) stmt P true ≤
      ((2 * 2 ^ params.d - 2 ^ (params.d - params.totalLog) : ℕ) : ℝ≥0∞) /
          (Fintype.card F : ℝ≥0∞) +
        (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^ params.q :=
  (friSmoothBatchCommitAndIOP_le_of_gapPerRound params t
    (smoothBatchRound0Escape_of_unique params t huniq)
    (weightedCurveGapPerRound_of_unique params huniq)
    (smooth_unique_round0_add_sum_eq params).le hfar P).2

end ProximityIOP

omit [Fintype F] [DecidableEq F] in
private theorem smooth_two_mul_add_dim_le_of_div_le {e : ℕ}
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤ 1 - (1 + (params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / 2) :
    2 * e + params.dim 0 ≤ 2 ^ params.d := by
  have hn : (0 : ℝ) < (2 ^ params.d : ℝ) := by positivity
  field_simp at he
  exact_mod_cast (by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; linarith :
    ((2 * e + params.dim 0 : ℕ) : ℝ) ≤ ((2 ^ params.d : ℕ) : ℝ))

omit [DecidableEq F] in
/-- **Unconditional real-`α` unique-decoding smooth batched FRI commit-phase upper bound**
(unique-decoding counterpart of [BenSassonCarmonIshaiKoppartySaraf2020], Lemma 8.2 on printed
pp. 38–39, bridged via `friBatchFloorThreshold_bounds`). -/
theorem friSmoothBatchCommitGame_le_of_unique {α : ℝ} {stmt : FRIBatchStmt F params.d t}
    (hagree_le : ∀ (D' : Finset (Fin (2 ^ params.d))) (v₀ : OracleTable params.d F),
      v₀ ∈ params.initialCode →
      ∀ v : Fin t → OracleTable params.d F, (∀ j, v j ∈ params.initialCode) →
        (∀ s ∈ D', stmt.base s = v₀ s ∧ ∀ j, stmt.terms j s = v j s) →
        (D'.card : ℝ) / (2 ^ params.d : ℝ) ≤ α)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t)) :
    let α₀ := max α ((1 + (params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / 2)
    friSmoothBatchCommitGame params t ⌊α₀ * (2 ^ params.d : ℝ)⌋₊ stmt P true ≤
      ENNReal.ofReal (friSmoothBatchUniqueCommitError params) := by
  intro α₀
  exact friSmoothBatchCommitGame_le_of_floor params t
    (le_trans (by positivity) (le_max_right _ _)) (le_max_left _ _) hagree_le P
    fun _ hnot he₀ => (friSmoothBatchCommitGame_proximity_le_of_unique params t
      (smooth_two_mul_add_dim_le_of_div_le params
        (by have : _ ≤ α₀ := le_max_right _ _; linarith)) hnot P).trans_eq
      (friSmoothBatchUniqueCommitError_ennreal_eq params)

section InteractiveReal

variable {α : ℝ} (hα : (1 + (params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / 2 ≤ α)
include hα

/-- **Unconditional real-`α` unique-decoding interactive smooth batched FRI soundness upper bound**
(unique-decoding counterpart of [BenSassonCarmonIshaiKoppartySaraf2020], Theorem 8.3 on printed
pp. 39–40). -/
theorem friSmoothBatchIOP_interactiveGame_le_of_unique
    {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchCorrAgreeLang t α)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t)) :
    iopInteractiveGame (friSmoothBatchIOP params t) stmt P true ≤
      ENNReal.ofReal (friSmoothBatchUniqueCommitError params + α ^ params.q) :=
  friSmoothBatchIOP_interactiveGame_le_of_corrAgree_le params t
    (friSmoothBatchUniqueCommitError_nonneg params) (lt_of_lt_of_le (by positivity) hα) hfar P
    fun _ hnot he_le => by
      simpa only [friSmoothBatchUniqueCommitError_ennreal_eq] using
        friSmoothBatchIOP_interactiveGame_proximity_le_of_unique params t
          (smooth_two_mul_add_dim_le_of_div_le params (he_le.trans (by linarith))) hnot P

/-- **Contrapositive real-`α` unique-decoding interactive smooth batched FRI soundness**. -/
theorem friSmoothBatchIOP_sound_of_unique (stmt : FRIBatchStmt F params.d t)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t))
    (hacc : ENNReal.ofReal (friSmoothBatchUniqueCommitError params + α ^ params.q) <
      iopInteractiveGame (friSmoothBatchIOP params t) stmt P true) :
    stmt ∈ params.batchCorrAgreeLang t α := by
  by_contra hfar
  exact not_lt_of_ge (friSmoothBatchIOP_interactiveGame_le_of_unique params t hα hfar P) hacc

end InteractiveReal

section ROMUnique

variable {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
  {encSym : F → List Bool} {decSym : List Bool → F}
  (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
  {P : OracleComp
    (BCSROMSpec (FRIBatchStmt F params.d t) (FRIBatchChal F params.d params.q t))
    (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)}
include huniq hdec

/-- **Unconditional adaptive two-channel smooth batched BCS-FRI ROM soundness in the
unique-decoding regime** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_romSoundness_bound_of_unique {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P)
      Q_MT) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P σ true ≤
      ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
          (friSmoothBatchRBRError params ((2 ^ params.d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
              e (2 ^ params.d - 2 ^ (params.d - params.firstStepLog)) +
            ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIBatchChal F params.d params.q t))) +
        ((Q_MT : ℕ) : ℝ≥0∞) *
          (((3 * Q_MT + (params.m + 2) * (t_FS + (params.m + 2)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBatchBCS_romSoundness_bound_of_escape params t
    (smoothBatchRound0Escape_of_unique params t huniq)
    (weightedCurveGapBound_of_unique params huniq) hdec σ hFS hMT

/-- **Unconditional adaptive two-channel smooth batched BCS-FRI ROM soundness with separate
prover/verifier Merkle budgets in the unique-decoding regime** ([BenSassonChiesaSpooner2016];
[ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_romSoundness_bound_of_prover_verifier_of_unique {t_MT t_FS L_path : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT) (hFS : IsCostBounded bcsFSCost P t_FS)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P σ true ≤
      ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
          (friSmoothBatchRBRError params ((2 ^ params.d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
              e (2 ^ params.d - 2 ^ (params.d - params.firstStepLog)) +
            ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIBatchChal F params.d params.q t))) +
        ((t_MT + params.proofOracleQueries * (L_path + 1) : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + params.proofOracleQueries * (L_path + 1)) +
              (params.m + 2) * (t_FS + (params.m + 2)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBatchBCS_romSoundness_bound_of_unique params t huniq hdec σ hFS
    (bcsMTCost_friSmoothBatchSoundnessProg params t hMT hops)

end ROMUnique

/-- **Unconditional adaptive two-channel smooth batched BCS-FRI ROM soundness on
`batchCorrAgreeLang` in the unique-decoding regime** (`(1 + ρ) / 2 ≤ α ≤ 1`;
[BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_corrAgree_romSoundness_bound_of_unique {α : ℝ}
    (hα : (1 + (params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / 2 ≤ α) (hα_le : α ≤ 1)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp
      (BCSROMSpec (FRIBatchStmt F params.d t) (FRIBatchChal F params.d params.q t))
      (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)}
    {t_FS Q_MT : ℕ} (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothBatchIOP params t) encSym (params.batchCorrAgreeLang t α) P)
      Q_MT) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchCorrAgreeLang t α) P σ true ≤
      ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
          (max ((2 ^ params.d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
              (max (((2 ^ params.d - 2 ^ (params.d - params.firstStepLog) : ℕ) : ℝ≥0∞) /
                  (Fintype.card F : ℝ≥0∞))
                (ENNReal.ofReal (α ^ params.q))) +
            ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIBatchChal F params.d params.q t))) +
        ((Q_MT : ℕ) : ℝ≥0∞) *
          (((3 * Q_MT + (params.m + 2) * (t_FS + (params.m + 2)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα
  have huniq := smooth_two_mul_add_dim_le_of_div_le params
    ((friBatchCeilThreshold_bounds params.d hα_pos hα_le).2.2.trans (by linarith))
  exact friSmoothBatchBCS_corrAgree_romSoundness_bound_of_escape params t hα_pos hα_le
    (smoothBatchRound0Escape_of_unique params t huniq)
    (weightedCurveGapBound_of_unique params huniq) hdec σ hFS hMT

end BatchTheorems

end SmoothUniqueDecoding

end

section

open scoped BigOperators ENNReal
open Finset Cslib.Code Cslib.OracleComp Cslib.Crypto.Protocols.BCS Cslib.Probability

section SmoothDiscreteJohnson

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (params : FRISmoothParams F) (t : ℕ)
  {e m₀ D₀ B_batch B_commit : ℕ} (he : e < 2 ^ params.d)
  (hm₀ : 1 ≤ m₀) (hk₀_le : params.dim 0 ≤ 2 ^ params.d - e)
  (hinterp₀ : 2 ^ params.d * (m₀ * (m₀ + 1) / 2) < #(Sudan.monomials (params.dim 0 - 1) D₀))
  (hroot₀ : D₀ < m₀ * (2 ^ params.d - e))
  (hbound₀ : ProximityGap.johnsonCurveBound (2 ^ params.d) m₀
    (params.dim 0 - 1) D₀ 1 (2 ^ params.d) ≤ B_batch)
  (mRound DRound : Fin params.m → ℕ) (hm : ∀ i : Fin params.m, 1 ≤ mRound i)
  (hk_le : ∀ i : Fin params.m,
    params.dim (i.val + 1) ≤ params.domainSize (i.val + 1) - e / 2 ^ params.cumLog (i.val + 1))
  (hinterp : ∀ i : Fin params.m,
    params.domainSize (i.val + 1) * (mRound i * (mRound i + 1) / 2) <
      #(Sudan.monomials (params.dim (i.val + 1) - 1) (DRound i)))
  (hroot : ∀ i : Fin params.m,
    DRound i < mRound i * (params.domainSize (i.val + 1) - e / 2 ^ params.cumLog (i.val + 1)))
include hm₀ hk₀_le hinterp₀ hroot₀ hbound₀ hm hk_le hinterp hroot

section IOPDiscrete

variable {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchProximityLang t e)
  (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t))
include hfar

omit [DecidableEq F] B_commit he in
/-- **Explicit-parameter Guruswami–Sudan step toward smooth batched FRI commit-phase soundness**
(after [BenSassonCarmonIshaiKoppartySaraf2020], Lemma 8.2 / Section 8.2.1 p. 42). -/
theorem friSmoothBatchCommitGame_le_of_johnson_discrete :
    friSmoothBatchCommitGame params t (2 ^ params.d - e - 1) stmt P true ≤
      ((B_batch + ∑ i : Fin params.m,
          ProximityGap.johnsonCurveBound (params.domainSize (i.val + 1)) (mRound i)
            (params.dim (i.val + 1) - 1) (DRound i) (params.arity i - 1) (2 ^ params.d) : ℕ) :
        ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  exact (friSmoothBatchCommitAndIOP_le_of_gapPerRound params t
    (smoothBatchRound0Escape_of_johnson_discrete params t hm₀ hk₀_le hinterp₀ hroot₀ hbound₀)
    (weightedCurveGapPerRound_of_johnson_discrete params
      (lt_two_pow_of_not_mem_friBatchProximityLang hfar) mRound DRound hm hk_le hinterp hroot)
    (add_sum_natCast_div_ennreal _ _ _ _).le hfar P).1

omit B_commit he in
/-- **Explicit-parameter Guruswami–Sudan step toward interactive smooth batched FRI soundness**. -/
theorem friSmoothBatchIOP_interactiveGame_le_of_johnson_discrete :
    iopInteractiveGame (friSmoothBatchIOP params t) stmt P true ≤
      ((B_batch + ∑ i : Fin params.m,
            ProximityGap.johnsonCurveBound (params.domainSize (i.val + 1)) (mRound i)
              (params.dim (i.val + 1) - 1) (DRound i) (params.arity i - 1) (2 ^ params.d) : ℕ) :
          ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^ params.q :=
  (friSmoothBatchCommitAndIOP_le_of_gapPerRound params t
    (smoothBatchRound0Escape_of_johnson_discrete params t hm₀ hk₀_le hinterp₀ hroot₀ hbound₀)
    (weightedCurveGapPerRound_of_johnson_discrete params
      (lt_two_pow_of_not_mem_friBatchProximityLang hfar) mRound DRound hm hk_le hinterp hroot)
    (add_sum_natCast_div_ennreal _ _ _ _).le hfar P).2

end IOPDiscrete

section ROMDiscrete

variable (hbound : ∀ i : Fin params.m,
    ProximityGap.johnsonCurveBound (params.domainSize (i.val + 1)) (mRound i)
      (params.dim (i.val + 1) - 1) (DRound i) (params.arity i - 1) (2 ^ params.d) ≤ B_commit)
  {encSym : F → List Bool} {decSym : List Bool → F}
  (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
  {P : OracleComp
    (BCSROMSpec (FRIBatchStmt F params.d t) (FRIBatchChal F params.d params.q t))
    (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)}
include he hbound hdec

/-- **Explicit-parameter Guruswami–Sudan adaptive two-channel smooth batched BCS-FRI ROM
soundness** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_romSoundness_bound_of_johnson_discrete {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P)
      Q_MT) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P σ true ≤
      ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
          (friSmoothBatchRBRError params ((B_batch : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) e B_commit +
            ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIBatchChal F params.d params.q t))) +
        ((Q_MT : ℕ) : ℝ≥0∞) *
          (((3 * Q_MT + (params.m + 2) * (t_FS + (params.m + 2)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBatchBCS_romSoundness_bound_of_escape params t
    (smoothBatchRound0Escape_of_johnson_discrete params t hm₀ hk₀_le hinterp₀ hroot₀ hbound₀)
    (weightedCurveGapBound_of_johnson_discrete params he mRound DRound hm hk_le hinterp hroot
      hbound) hdec σ hFS hMT

/-- **Explicit-parameter Guruswami–Sudan adaptive two-channel smooth batched BCS-FRI ROM soundness
with separate prover/verifier Merkle budgets** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_romSoundness_bound_of_prover_verifier_of_johnson_discrete
    {t_MT t_FS L_path : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P σ true ≤
      ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
          (friSmoothBatchRBRError params ((B_batch : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) e B_commit +
            ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIBatchChal F params.d params.q t))) +
        ((t_MT + params.proofOracleQueries * (L_path + 1) : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + params.proofOracleQueries * (L_path + 1)) +
              (params.m + 2) * (t_FS + (params.m + 2)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBatchBCS_romSoundness_bound_of_johnson_discrete params t he hm₀ hk₀_le hinterp₀ hroot₀
    hbound₀ mRound DRound hm hk_le hinterp hroot hbound hdec σ hFS
    (bcsMTCost_friSmoothBatchSoundnessProg params t hMT hops)

end ROMDiscrete

end SmoothDiscreteJohnson

end

section

open scoped BigOperators ENNReal
open Finset Cslib.Code Cslib.OracleComp Cslib.Crypto.Protocols.BCS Cslib.Probability

section SmoothClosedFormJohnsonIOP

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (params : FRISmoothParams F)

omit [DecidableEq F] in
private theorem friSmoothBatchJohnsonCommitError_nonneg (mJ : ℕ) :
    0 ≤ friSmoothBatchJohnsonCommitError params mJ := by
  have hk₀R : (0 : ℝ) < (params.dim 0 : ℝ) := mod_cast params.one_le_dim 0
  exact mul_nonneg (two_sub_inv_two_pow_nonneg params.totalLog) (by positivity)

omit [DecidableEq F] in
private theorem friSmoothBatchJohnsonEtaCommitError_nonneg {η : ℝ} (hη : 0 < η) :
    0 ≤ friSmoothBatchJohnsonEtaCommitError params η := by
  have hk₀R : (0 : ℝ) < (params.dim 0 : ℝ) := mod_cast params.one_le_dim 0
  exact mul_nonneg (two_sub_inv_two_pow_nonneg params.totalLog) (by positivity)

omit [DecidableEq F] in
private theorem round0_add_friSmoothJohnsonCommitError_eq (mJ : ℕ) :
    ENNReal.ofReal
        (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
          (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))) +
      ENNReal.ofReal (friSmoothJohnsonCommitError params mJ) =
    ENNReal.ofReal (friSmoothBatchJohnsonCommitError params mJ) := by
  have hk₀R : (0 : ℝ) < (params.dim 0 : ℝ) := mod_cast params.one_le_dim 0
  have hr0_nn : 0 ≤ 1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
      (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ)) := by positivity
  simp only [friSmoothJohnsonCommitError, friSmoothBatchJohnsonCommitError]
  rw [← ENNReal.ofReal_add hr0_nn (mul_nonneg (one_sub_inv_two_pow_nonneg params.totalLog) hr0_nn)]
  exact congrArg ENNReal.ofReal (by ring)

omit [DecidableEq F] in
private theorem friSmoothBatchJohnsonCommitError_le_eta {mJ : ℕ} {η : ℝ} (hη : 0 < η)
    (hpow : ((mJ + 1 : ℝ) ^ 6) ≤ 64 / (η ^ 6)) :
    friSmoothBatchJohnsonCommitError params mJ ≤ friSmoothBatchJohnsonEtaCommitError params η := by
  have hk₀R : (0 : ℝ) < (params.dim 0 : ℝ) := mod_cast params.one_le_dim 0
  have hFR : (0 : ℝ) < (Fintype.card F : ℝ) := mod_cast Fintype.card_pos
  refine mul_le_mul_of_nonneg_left ?_ (two_sub_inv_two_pow_nonneg params.totalLog)
  calc 1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
        (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))
      ≤ 1800 * (64 / (η ^ 6)) * ((2 ^ params.d : ℝ) ^ 2) /
          (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ)) := by gcongr
    _ = _ := by field_simp; ring

omit [DecidableEq F] in
private theorem smooth_exists_mJ_and_commitError_le_of_eta {e : ℕ} {η : ℝ} (hη : 0 < η)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) - η) :
    ∃ mJ : ℕ, 1 ≤ mJ ∧
      (e : ℝ) / (2 ^ params.d : ℝ) ≤
        1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
          Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)) ∧
      ENNReal.ofReal (friSmoothBatchJohnsonCommitError params mJ) ≤
        ENNReal.ofReal (friSmoothBatchJohnsonEtaCommitError params η) := by
  obtain ⟨mJ, hmJ, he_mJ, hpow⟩ := ProximityGap.exists_multiplicity_of_eta (params.one_le_dim 0)
    (by simpa [FRISmoothParams.domainSize] using params.dim_le_domainSize (Nat.zero_le params.m))
    hη (mod_cast he)
  exact ⟨mJ, hmJ, mod_cast he_mJ,
    ENNReal.ofReal_le_ofReal (friSmoothBatchJohnsonCommitError_le_eta params hη hpow)⟩

section BatchTheorems

variable (t : ℕ)

section ProximityJohnson

variable {e mJ : ℕ} (hmJ : 1 ≤ mJ)
  (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
    1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
      Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
  {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchProximityLang t e)
  (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t))
include hmJ he hfar

omit [DecidableEq F] in
/-- **Original explicit-constant Johnson smooth batched FRI commit-phase upper bound
(`batchProximityLang`)** up to `(e : ℝ) / 2 ^ d ≤ 1 - √ρ - √ρ / (2 * mJ)`. -/
theorem friSmoothBatchCommitGame_proximity_le_of_johnson :
    friSmoothBatchCommitGame params t (2 ^ params.d - e - 1) stmt P true ≤
      ENNReal.ofReal (friSmoothBatchJohnsonCommitError params mJ) := by
  classical
  exact (friSmoothBatchCommitAndIOP_le_of_gapPerRound params t
    (smoothBatchRound0Escape_of_johnson params t hmJ he)
    (weightedCurveGapPerRound_of_johnson params hmJ he)
    ((add_le_add le_rfl (sum_friSmoothJohnsonRoundEscape_le params mJ)).trans_eq
      (round0_add_friSmoothJohnsonCommitError_eq params mJ)) hfar P).1

/-- **Original explicit-constant Johnson interactive smooth batched FRI soundness upper bound
(`batchProximityLang`)** up to `(e : ℝ) / 2 ^ d ≤ 1 - √ρ - √ρ / (2 * mJ)`. -/
theorem friSmoothBatchIOP_interactiveGame_proximity_le_of_johnson :
    iopInteractiveGame (friSmoothBatchIOP params t) stmt P true ≤
      ENNReal.ofReal (friSmoothBatchJohnsonCommitError params mJ) +
        (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^ params.q :=
  (friSmoothBatchCommitAndIOP_le_of_gapPerRound params t
    (smoothBatchRound0Escape_of_johnson params t hmJ he)
    (weightedCurveGapPerRound_of_johnson params hmJ he)
    ((add_le_add le_rfl (sum_friSmoothJohnsonRoundEscape_le params mJ)).trans_eq
      (round0_add_friSmoothJohnsonCommitError_eq params mJ)) hfar P).2

end ProximityJohnson

section ProximityEta

variable {e : ℕ} {η : ℝ} (hη : 0 < η)
  (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
    1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) - η)
  {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchProximityLang t e)
  (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t))
include hη he hfar

omit [DecidableEq F] in
/-- **Original explicit-constant `η`-gap Johnson smooth batched FRI commit-phase upper bound
(`batchProximityLang`)** up to `(e : ℝ) / 2 ^ d ≤ 1 - √ρ - η` (`0 < η`). -/
theorem friSmoothBatchCommitGame_proximity_le_of_johnson_eta :
    friSmoothBatchCommitGame params t (2 ^ params.d - e - 1) stmt P true ≤
      ENNReal.ofReal (friSmoothBatchJohnsonEtaCommitError params η) := by
  obtain ⟨mJ, hmJ, he_mJ, hle⟩ := smooth_exists_mJ_and_commitError_le_of_eta params hη he
  exact (friSmoothBatchCommitGame_proximity_le_of_johnson params t hmJ he_mJ hfar P).trans hle

/-- **Original explicit-constant `η`-gap Johnson interactive smooth batched FRI soundness upper
bound (`batchProximityLang`)** up to `(e : ℝ) / 2 ^ d ≤ 1 - √ρ - η` (`0 < η`). -/
theorem friSmoothBatchIOP_interactiveGame_proximity_le_of_johnson_eta :
    iopInteractiveGame (friSmoothBatchIOP params t) stmt P true ≤
      ENNReal.ofReal (friSmoothBatchJohnsonEtaCommitError params η) +
        (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^ params.q := by
  obtain ⟨mJ, hmJ, he_mJ, hle⟩ := smooth_exists_mJ_and_commitError_le_of_eta params hη he
  exact (friSmoothBatchIOP_interactiveGame_proximity_le_of_johnson params t hmJ he_mJ hfar P).trans
    (add_le_add hle le_rfl)

end ProximityEta

omit [DecidableEq F] in
/-- **Original explicit-constant real-`α` Johnson smooth batched FRI commit-phase upper bound**
(in the setting of [BenSassonCarmonIshaiKoppartySaraf2020], Lemma 8.2 on printed pp. 38–39,
Eq. (8.5), and Section 8.2.1 on printed pp. 41–43, bridged via
`friBatchFloorThreshold_bounds`). -/
theorem friSmoothBatchCommitGame_le_of_johnson {mJ : ℕ} (hmJ : 1 ≤ mJ) {α : ℝ}
    {stmt : FRIBatchStmt F params.d t}
    (hagree_le : ∀ (D' : Finset (Fin (2 ^ params.d))) (v₀ : OracleTable params.d F),
      v₀ ∈ params.initialCode →
      ∀ v : Fin t → OracleTable params.d F, (∀ j, v j ∈ params.initialCode) →
        (∀ s ∈ D', stmt.base s = v₀ s ∧ ∀ j, stmt.terms j s = v j s) →
        (D'.card : ℝ) / (2 ^ params.d : ℝ) ≤ α)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t)) :
    let α₀ := max α (Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) *
      (1 + 1 / (2 * (mJ : ℝ))))
    friSmoothBatchCommitGame params t ⌊α₀ * (2 ^ params.d : ℝ)⌋₊ stmt P true ≤
      ENNReal.ofReal (friSmoothBatchJohnsonCommitError params mJ) := by
  intro α₀
  exact friSmoothBatchCommitGame_le_of_floor params t
    (le_trans (by positivity) (le_max_right _ _)) (le_max_left _ _) hagree_le P
    fun e₀ hnot_e₀ he₀_lt => friSmoothBatchCommitGame_proximity_le_of_johnson params t hmJ
      (smooth_johnson_slack_of_le params hmJ (le_max_right _ _) he₀_lt.le).2 hnot_e₀ P

omit [DecidableEq F] in
/-- **Original explicit-constant real-`α` `η`-gap smooth batched FRI commit-phase upper bound**
(using `η` directly rather than `min(η, √ρ / 20)` in Eq. (1.3)). -/
theorem friSmoothBatchCommitGame_le_of_johnson_eta {η α : ℝ} (hη : 0 < η)
    {stmt : FRIBatchStmt F params.d t}
    (hagree_le : ∀ (D' : Finset (Fin (2 ^ params.d))) (v₀ : OracleTable params.d F),
      v₀ ∈ params.initialCode →
      ∀ v : Fin t → OracleTable params.d F, (∀ j, v j ∈ params.initialCode) →
        (∀ s ∈ D', stmt.base s = v₀ s ∧ ∀ j, stmt.terms j s = v j s) →
        (D'.card : ℝ) / (2 ^ params.d : ℝ) ≤ α)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t)) :
    let α₀ := max α (Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) + η)
    friSmoothBatchCommitGame params t ⌊α₀ * (2 ^ params.d : ℝ)⌋₊ stmt P true ≤
      ENNReal.ofReal (friSmoothBatchJohnsonEtaCommitError params η) := by
  intro α₀
  exact friSmoothBatchCommitGame_le_of_floor params t
    (le_trans (by positivity) (le_max_right _ _)) (le_max_left _ _) hagree_le P
    fun e₀ hnot_e₀ he₀_lt => friSmoothBatchCommitGame_proximity_le_of_johnson_eta params t hη
      (by have : _ ≤ α₀ := le_max_right _ _; linarith) hnot_e₀ P

section InteractiveJohnson

variable {mJ : ℕ} (hmJ : 1 ≤ mJ) {α : ℝ}
  (hα : Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (1 + 1 / (2 * (mJ : ℝ))) ≤ α)
include hmJ hα

/-- **Original explicit-constant real-`α` Johnson interactive smooth batched FRI soundness upper
bound** (in the setting of [BenSassonCarmonIshaiKoppartySaraf2020], Theorem 8.3 on printed
pp. 39–40). -/
theorem friSmoothBatchIOP_interactiveGame_le_of_johnson
    {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchCorrAgreeLang t α)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t)) :
    iopInteractiveGame (friSmoothBatchIOP params t) stmt P true ≤
      ENNReal.ofReal (friSmoothBatchJohnsonCommitError params mJ + α ^ params.q) :=
  friSmoothBatchIOP_interactiveGame_le_of_corrAgree_le params t
    (friSmoothBatchJohnsonCommitError_nonneg params mJ)
    (smooth_johnson_slack_of_le params hmJ hα le_rfl).1 hfar P fun _ hnot_e he_le =>
      friSmoothBatchIOP_interactiveGame_proximity_le_of_johnson params t hmJ
        (smooth_johnson_slack_of_le params hmJ hα he_le).2 hnot_e P

/-- **Contrapositive original explicit-constant real-`α` Johnson interactive smooth batched FRI
soundness** (in the setting of [BenSassonCarmonIshaiKoppartySaraf2020], Theorem 8.3 on printed
pp. 39–40). -/
theorem friSmoothBatchIOP_sound_of_johnson (stmt : FRIBatchStmt F params.d t)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t))
    (hacc : ENNReal.ofReal (friSmoothBatchJohnsonCommitError params mJ + α ^ params.q) <
      iopInteractiveGame (friSmoothBatchIOP params t) stmt P true) :
    stmt ∈ params.batchCorrAgreeLang t α := by
  by_contra hfar
  exact not_lt_of_ge (friSmoothBatchIOP_interactiveGame_le_of_johnson params t hmJ hα hfar P) hacc

end InteractiveJohnson

section InteractiveEta

variable {η α : ℝ} (hη : 0 < η)
  (hα : Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) + η ≤ α)
include hη hα

/-- **Original explicit-constant real-`α` `η`-gap interactive smooth batched FRI soundness upper
bound** (using `η` directly rather than `min(η, √ρ / 20)` in Eq. (1.3)). -/
theorem friSmoothBatchIOP_interactiveGame_le_of_johnson_eta
    {stmt : FRIBatchStmt F params.d t} (hfar : stmt ∉ params.batchCorrAgreeLang t α)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t)) :
    iopInteractiveGame (friSmoothBatchIOP params t) stmt P true ≤
      ENNReal.ofReal (friSmoothBatchJohnsonEtaCommitError params η + α ^ params.q) :=
  friSmoothBatchIOP_interactiveGame_le_of_corrAgree_le params t
    (friSmoothBatchJohnsonEtaCommitError_nonneg params hη)
    (lt_of_lt_of_le (by positivity) hα) hfar P fun _ hnot_e he_le =>
      friSmoothBatchIOP_interactiveGame_proximity_le_of_johnson_eta params t hη (by linarith)
        hnot_e P

/-- **Contrapositive original explicit-constant real-`α` `η`-gap interactive smooth batched FRI
soundness** (using `η` directly rather than `min(η, √ρ / 20)` in Eq. (1.3)). -/
theorem friSmoothBatchIOP_sound_of_johnson_eta (stmt : FRIBatchStmt F params.d t)
    (P : InteractiveIOPProver params.d F (FRIBatchChal F params.d params.q t))
    (hacc : ENNReal.ofReal (friSmoothBatchJohnsonEtaCommitError params η + α ^ params.q) <
      iopInteractiveGame (friSmoothBatchIOP params t) stmt P true) :
    stmt ∈ params.batchCorrAgreeLang t α := by
  by_contra hfar
  exact not_lt_of_ge
    (friSmoothBatchIOP_interactiveGame_le_of_johnson_eta params t hη hα hfar P) hacc

end InteractiveEta

end BatchTheorems

end SmoothClosedFormJohnsonIOP

end

section

open scoped BigOperators ENNReal
open Finset Cslib.Code Cslib.OracleComp Cslib.Crypto.Protocols.BCS Cslib.Probability

section SmoothClosedFormJohnsonROM

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (params : FRISmoothParams F) (t : ℕ)

section ProximityJohnson

variable {e mJ : ℕ} (hmJ : 1 ≤ mJ)
  (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
    1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) -
      Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) / (2 * (mJ : ℝ)))
  {encSym : F → List Bool} {decSym : List Bool → F}
  (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
  {P : OracleComp
    (BCSROMSpec (FRIBatchStmt F params.d t) (FRIBatchChal F params.d params.q t))
    (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)}
include hmJ he hdec

/-- **Original explicit-constant Johnson adaptive two-channel smooth batched BCS-FRI ROM
soundness** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_romSoundness_bound_of_johnson {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P)
      Q_MT) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P σ true ≤
      ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
          (friSmoothBatchRBRError params
              (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
                (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
              e (friSmoothJohnsonCommitBound params mJ) +
            ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIBatchChal F params.d params.q t))) +
        ((Q_MT : ℕ) : ℝ≥0∞) *
          (((3 * Q_MT + (params.m + 2) * (t_FS + (params.m + 2)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBatchBCS_romSoundness_bound_of_escape params t
    (smoothBatchRound0Escape_of_johnson params t hmJ he)
    (weightedCurveGapBound_of_johnson params hmJ he) hdec σ hFS hMT

/-- **Original explicit-constant Johnson adaptive two-channel smooth batched BCS-FRI ROM soundness
with separate prover/verifier Merkle budgets** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_romSoundness_bound_of_prover_verifier_of_johnson {t_MT t_FS L_path : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT) (hFS : IsCostBounded bcsFSCost P t_FS)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P σ true ≤
      ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
          (friSmoothBatchRBRError params
              (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
                (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
              e (friSmoothJohnsonCommitBound params mJ) +
            ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIBatchChal F params.d params.q t))) +
        ((t_MT + params.proofOracleQueries * (L_path + 1) : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + params.proofOracleQueries * (L_path + 1)) +
              (params.m + 2) * (t_FS + (params.m + 2)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBatchBCS_romSoundness_bound_of_johnson params t hmJ he hdec σ hFS
    (bcsMTCost_friSmoothBatchSoundnessProg params t hMT hops)

end ProximityJohnson

section ProximityEta

variable {e : ℕ} {η : ℝ} (hη : 0 < η)
  (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
    1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) - η)
  {encSym : F → List Bool} {decSym : List Bool → F}
  (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
  {P : OracleComp
    (BCSROMSpec (FRIBatchStmt F params.d t) (FRIBatchChal F params.d params.q t))
    (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)}
include hη he hdec

/-- **Original explicit-constant `η`-gap Johnson adaptive two-channel smooth batched BCS-FRI ROM
soundness** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_romSoundness_bound_of_johnson_eta {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P)
      Q_MT) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P σ true ≤
      ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
          (friSmoothBatchRBRError params
              (ENNReal.ofReal (115200 * ((2 ^ params.d : ℝ) ^ 2) /
                (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (η ^ 6) * (Fintype.card F : ℝ))))
              e (friSmoothJohnsonEtaCommitBound params η) +
            ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIBatchChal F params.d params.q t))) +
        ((Q_MT : ℕ) : ℝ≥0∞) *
          (((3 * Q_MT + (params.m + 2) * (t_FS + (params.m + 2)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBatchBCS_romSoundness_bound_of_escape params t
    (smoothBatchRound0Escape_of_johnson_eta params t hη he)
    (weightedCurveGapBound_of_johnson_eta params hη he) hdec σ hFS hMT

/-- **Original explicit-constant `η`-gap Johnson adaptive two-channel smooth batched BCS-FRI ROM
soundness with separate prover/verifier Merkle budgets** ([BenSassonChiesaSpooner2016];
[ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_romSoundness_bound_of_prover_verifier_of_johnson_eta
    {t_MT t_FS L_path : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e) P σ true ≤
      ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
          (friSmoothBatchRBRError params
              (ENNReal.ofReal (115200 * ((2 ^ params.d : ℝ) ^ 2) /
                (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (η ^ 6) * (Fintype.card F : ℝ))))
              e (friSmoothJohnsonEtaCommitBound params η) +
            ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIBatchChal F params.d params.q t))) +
        ((t_MT + params.proofOracleQueries * (L_path + 1) : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + params.proofOracleQueries * (L_path + 1)) +
              (params.m + 2) * (t_FS + (params.m + 2)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBatchBCS_romSoundness_bound_of_johnson_eta params t hη he hdec σ hFS
    (bcsMTCost_friSmoothBatchSoundnessProg params t hMT hops)

end ProximityEta

section CorrAgreeJohnson

variable {mJ : ℕ} (hmJ : 1 ≤ mJ) {α : ℝ}
  (hα : Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (1 + 1 / (2 * (mJ : ℝ))) ≤ α)
  (hα_le : α ≤ 1)
  {encSym : F → List Bool} {decSym : List Bool → F}
  (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
  {P : OracleComp
    (BCSROMSpec (FRIBatchStmt F params.d t) (FRIBatchChal F params.d params.q t))
    (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)}
include hmJ hα hα_le hdec

/-- **Original explicit-constant real-`α` Johnson adaptive two-channel smooth batched BCS-FRI ROM
soundness on `batchCorrAgreeLang`** (`√ρ * (1 + 1 / (2 * mJ)) ≤ α ≤ 1`;
[BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_corrAgree_romSoundness_bound_of_johnson {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothBatchIOP params t) encSym (params.batchCorrAgreeLang t α) P)
      Q_MT) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchCorrAgreeLang t α) P σ true ≤
      ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
          (max (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
                (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
              (max ((friSmoothJohnsonCommitBound params mJ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
                (ENNReal.ofReal (α ^ params.q))) +
            ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIBatchChal F params.d params.q t))) +
        ((Q_MT : ℕ) : ℝ≥0∞) *
          (((3 * Q_MT + (params.m + 2) * (t_FS + (params.m + 2)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have hα_pos := (smooth_johnson_slack_of_le params hmJ hα le_rfl).1
  have he_slack := (smooth_johnson_slack_of_le params hmJ hα
    (friBatchCeilThreshold_bounds params.d hα_pos hα_le).2.2).2
  exact friSmoothBatchBCS_corrAgree_romSoundness_bound_of_escape params t hα_pos hα_le
    (smoothBatchRound0Escape_of_johnson params t hmJ he_slack)
    (weightedCurveGapBound_of_johnson params hmJ he_slack) hdec σ hFS hMT

/-- **Original explicit-constant real-`α` Johnson adaptive two-channel smooth batched BCS-FRI ROM
soundness with separate prover/verifier Merkle budgets on `batchCorrAgreeLang`**
(`√ρ * (1 + 1 / (2 * mJ)) ≤ α ≤ 1`; [BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). -/
theorem friSmoothBatchBCS_corrAgree_romSoundness_bound_of_prover_verifier_of_johnson
    {t_MT t_FS L_path : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchCorrAgreeLang t α) P σ true ≤
      ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
          (max (ENNReal.ofReal (1800 * ((mJ + 1 : ℝ) ^ 6) * ((2 ^ params.d : ℝ) ^ 2) /
                (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (Fintype.card F : ℝ))))
              (max ((friSmoothJohnsonCommitBound params mJ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
                (ENNReal.ofReal (α ^ params.q))) +
            ((t_FS + (params.m + 2) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIBatchChal F params.d params.q t))) +
        ((t_MT + params.proofOracleQueries * (L_path + 1) : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + params.proofOracleQueries * (L_path + 1)) +
              (params.m + 2) * (t_FS + (params.m + 2)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBatchBCS_corrAgree_romSoundness_bound_of_johnson params t hmJ hα hα_le hdec σ hFS
    (bcsMTCost_friSmoothBatchSoundnessProg params t hMT hops)

end CorrAgreeJohnson

end SmoothClosedFormJohnsonROM

end

end Cslib.Crypto.Protocols.FRI
