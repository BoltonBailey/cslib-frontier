/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BCS.Interactive
public import CslibFrontier.Crypto.Protocols.FRI.Soundness.Weights
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal
import CslibFrontier.Probability.PMF.UniformBound

/-!
# Smooth FRI Round-by-Round Invariant, Curve Proximity-Gap Contracts, and Per-Round Escape

This module defines the round-by-round soundness predicates and error budgets for single-word smooth
FRI `Cslib.Crypto.Protocols.FRI.friSmoothIOP`, proves the unconditional round-by-round invariant and
query-round escape bound, introduces the polymorphic per-round degree-`(l⁽ⁱ⁾ - 1)` weighted curve
proximity-gap and escape contracts, proves the conditional unique-decoding weighted curve upgrade,
and derives per-round commit-phase escape bounds
([BenSassonBentovHoreshRiabzev2018]; [BenSassonCarmonIshaiKoppartySaraf2020]).

## Main definitions

* `Cslib.Crypto.Protocols.FRI.friSmoothCommitDoomed`,
  `Cslib.Crypto.Protocols.FRI.friSmoothDoomed`, `Cslib.Crypto.Protocols.FRI.friSmoothGoodStep`:
  smooth round-by-round doomed-state and good-step predicates.
* `Cslib.Crypto.Protocols.FRI.friSmoothRoundEscape`,
  `Cslib.Crypto.Protocols.FRI.friSmoothSumError`,
  `Cslib.Crypto.Protocols.FRI.friSmoothSupRBRError`,
  `Cslib.Crypto.Protocols.FRI.friSmoothRBRError`,
  `Cslib.Crypto.Protocols.FRI.friSmoothCommitGame`: per-round, summed, and uniform escape error
  budgets together with the single-word commit-phase game.
* `Cslib.Crypto.Protocols.FRI.WeightedCurveGapPerRound`,
  `Cslib.Crypto.Protocols.FRI.WeightedCurveGapBound`,
  `Cslib.Crypto.Protocols.FRI.WeightedCurveEscapePerRound`,
  `Cslib.Crypto.Protocols.FRI.UniqueCurveGapHypothesis`: polymorphic per-round curve proximity-gap
  and escape-probability contracts.

## Main results

* `Cslib.Crypto.Protocols.FRI.friSmoothIOP_rbrSound`: unconditional `IOPRoundByRoundSoundness`
  invariant for smooth `friSmoothIOP`.
* `Cslib.Crypto.Protocols.FRI.card_filter_friSmoothFinalPasses_le_of_friSmoothDoomed`,
  `Cslib.Crypto.Protocols.FRI.friSmoothQueryRound_escape_le`: unconditional query-round escape
  bound `≤ (B / 2 ^ d) ^ q`.
* `Cslib.Crypto.Protocols.FRI.weightedCurveGapPerRound_of_uniqueCurveGap`,
  `Cslib.Crypto.Protocols.FRI.weightedCurveGapBound_of_uniqueCurveGap`: conditional unique-decoding
  weighted curve upgrade.
* `Cslib.Crypto.Protocols.FRI.friSmoothCommitRound_escape_le_of_weightedCurveEscapePerRound`,
  `Cslib.Crypto.Protocols.FRI.friSmoothCommitRound_escape_le_of_weightedCurveGapPerRound`,
  `Cslib.Crypto.Protocols.FRI.friSmoothCommitRound_escape_le_of_weightedCurveGap`: conditional
  per-round commit-phase escape reductions.

## Implementation notes

* `friSmoothDoomed_nil_iff` (`@[simp]`) exposes the round-`0` doomed condition directly as an
  unweighted agreement bound against `params.initialCode`, reused both here and in batched FRI
  soundness (`CslibFrontier.Crypto.Protocols.FRI.BatchSoundness`).
* Commit-round escape pulls the bad-challenge event back along `FRIChal.foldScalar` via
  `uniformOfFintype_friChal_map_foldScalar` and lifts simultaneous weighted agreement on folded
  components back to the unfolded Reed–Solomon code via
  `exists_mem_reedSolomon_weighted_agree_lift`.

## References

* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev, *Fast Reed–Solomon Interactive Oracle Proofs
  of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, *Proximity Gaps for Reed–Solomon
  Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
-/

public section

namespace Cslib.Crypto.Protocols.FRI

open scoped BigOperators ENNReal
open Cslib.Code
open Cslib.OracleComp
open Cslib.Crypto.Protocols.BCS
open Cslib.Probability

/-! ### Smooth Round-by-Round Predicates, Error Budgets, and Commit Game -/

section SmoothSoundnessDefs

variable {F : Type} [Field F]

/-- Smooth commit-round doomed predicate at round `i ≤ m`: no codeword in `params.rsCode i` achieves
`friSmoothPreWeight`-weighted agreement `> B` with `friSmoothTargetWord`. -/
@[expose] def friSmoothCommitDoomed [DecidableEq F] (params : FRISmoothParams F) (B : ℕ)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (i : ℕ) (hi : i ≤ params.m) : Prop :=
  ∀ c ∈ params.rsCode i,
    (∑ j ∈ Finset.univ.filter (fun j => friSmoothTargetWord params stmt pref i hi j = c j),
      friSmoothPreWeight params stmt pref i hi j) ≤ B

/-- **Smooth FRI round-by-round doomed-state predicate**:
* For prefixes of length `i ≤ m`, `friSmoothCommitDoomed` holds at round `i`.
* For complete transcripts of length `m + 1`, at least one of the `q` queried starting positions
  fails `friSmoothTranscriptSingleAccepts`.
* For unreachable lengths `> m + 1`, holds trivially (`True`). -/
@[expose] def friSmoothDoomed [DecidableEq F] (params : FRISmoothParams F) (B : ℕ)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q)) : Prop :=
  if h : pref.length ≤ params.m then
    friSmoothCommitDoomed params B stmt pref pref.length h
  else if pref.length = params.m + 1 then
    ∃ a : Fin params.q,
      ¬ friSmoothTranscriptSingleAccepts params stmt pref (prefQueryIdxs pref params.m a)
  else
    True

/-- On the empty transcript prefix `[]`, `friSmoothDoomed params B stmt []` holds iff every
codeword in `params.initialCode` agrees with `stmt` on at most `B` coordinates. -/
@[simp]
theorem friSmoothDoomed_nil_iff [DecidableEq F] (params : FRISmoothParams F) (B : ℕ)
    (stmt : OracleTable params.d F) :
    friSmoothDoomed params B stmt [] ↔
      ∀ c ∈ params.initialCode,
        (Finset.univ.filter fun j : Fin (2 ^ params.d) => stmt j = c j).card ≤ B := by
  rw [friSmoothDoomed, dite_eq_left (by simp)]
  change (∀ c ∈ params.initialCode,
    (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ params.d) => stmt j = c j), 1) ≤ B) ↔ _
  simp

/-- **Smooth FRI round-by-round good-step predicate**: for `pref.length ≤ m`, extending `pref` by
`(π, c)` preserves `friSmoothDoomed`; for unreachable lengths `> m`, holds trivially (`True`) so the
escape event `{c | ¬ friSmoothGoodStep ... c}` is empty. -/
@[expose] def friSmoothGoodStep [DecidableEq F] (params : FRISmoothParams F) (B : ℕ)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (π : OracleTable params.d F) (c : FRIChal F params.d params.q) : Prop :=
  if pref.length ≤ params.m then
    friSmoothDoomed params B stmt (pref ++ [(π, c)])
  else
    True

/-- Per-round escape budget vector for single-word `(m + 1)`-round `friSmoothIOP`: `ε_commit i` in
folding rounds `0 ≤ i < m`, and `((2 ^ d - e - 1) / 2 ^ d) ^ q` in the final query round `m`. -/
@[expose] noncomputable def friSmoothRoundEscape (params : FRISmoothParams F) (e : ℕ)
    (ε_commit : Fin params.m → ℝ≥0∞) (j : Fin (params.m + 1)) : ℝ≥0∞ :=
  if hj : j.val < params.m then
    ε_commit ⟨j.val, hj⟩
  else
    (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^ params.q

/-- Summed interactive smooth FRI soundness error
`(∑ i : Fin m, ε_commit i) + ((2 ^ d - e - 1) / 2 ^ d) ^ q`. -/
@[expose] noncomputable def friSmoothSumError (params : FRISmoothParams F) (e : ℕ)
    (ε_commit : Fin params.m → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ i : Fin params.m, ε_commit i) +
    (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^ params.q

/-- The sum of `friSmoothRoundEscape` over all `m + 1` rounds equals `friSmoothSumError`. -/
theorem sum_friSmoothRoundEscape_eq_friSmoothSumError (params : FRISmoothParams F) (e : ℕ)
    (ε_commit : Fin params.m → ℝ≥0∞) :
    (∑ j : Fin (params.m + 1), friSmoothRoundEscape params e ε_commit j) =
      friSmoothSumError params e ε_commit := by
  rw [Fin.sum_univ_castSucc, friSmoothSumError]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [friSmoothRoundEscape]
  · simp [friSmoothRoundEscape]

/-- Uniform per-round escape error `sup_j (friSmoothRoundEscape params e ε_commit j)` across all
`m + 1` rounds of `friSmoothIOP`. -/
@[expose] noncomputable def friSmoothSupRBRError (params : FRISmoothParams F) (e : ℕ)
    (ε_commit : Fin params.m → ℝ≥0∞) : ℝ≥0∞ :=
  Finset.univ.sup (friSmoothRoundEscape params e ε_commit)

/-- Uniform per-round escape error for smooth FRI: the maximum of the commit-round error
`B_commit / |F|` and the batched query-round error `((2 ^ d - e - 1) / 2 ^ d) ^ q`. -/
@[expose] noncomputable def friSmoothRBRError [Fintype F] (params : FRISmoothParams F)
    (e B_commit : ℕ) : ℝ≥0∞ :=
  max ((B_commit : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
    ((((2 ^ params.d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^ params.q)

/-- For a uniform commit-round error `B_commit / |F|`, `friSmoothSupRBRError` is bounded above by
`friSmoothRBRError`. -/
theorem friSmoothSupRBRError_const_le_friSmoothRBRError [Fintype F] (params : FRISmoothParams F)
    (e B_commit : ℕ) :
    friSmoothSupRBRError params e (fun _ => (B_commit : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ≤
      friSmoothRBRError params e B_commit := by
  refine Finset.sup_le fun j _ => ?_
  unfold friSmoothRoundEscape
  split_ifs
  exacts [le_max_left _ _, le_max_right _ _]

/-- Single-word smooth FRI commit-phase game: runs `m` interactive smooth folding rounds and samples
the final committed oracle `πFinal ← P pref`, returning `true` iff strictly more than `B` starting
points in `Fin (2 ^ d)` pass `friSmoothFinalPasses`. -/
@[expose] noncomputable def friSmoothCommitGame [Fintype F] (params : FRISmoothParams F)
    (B : ℕ) (stmt : OracleTable params.d F)
    (P : InteractiveIOPProver params.d F (FRIChal F params.d params.q)) : PMF Bool :=
  open scoped Classical in
  (iopRunRounds P params.m []).bind fun pref =>
    (P pref).map fun πFinal =>
      decide (B < (Finset.univ.filter fun s => friSmoothFinalPasses params stmt pref πFinal s).card)

end SmoothSoundnessDefs

/-! ### Weighted Curve Gap / Escape Contracts -/

section SmoothCurveGapContracts

variable {F : Type} [Field F]

/-- **Polymorphic per-round weighted degree-`(l⁽ⁱ⁾ - 1)` curve proximity-gap contract** across all
`m` smooth FRI folding rounds at agreement threshold `B` and per-round exceptional-scalar budgets
`B_commit : Fin params.m → ℕ`. -/
@[expose] def WeightedCurveGapPerRound [DecidableEq F] (params : FRISmoothParams F)
    (B : ℕ) (B_commit : Fin params.m → ℕ) : Prop :=
  ∀ (i : Fin params.m) (W : Fin (params.domainSize (i.val + 1)) → ℕ),
    (∀ j, W j ≤ 2 ^ params.cumLog (i.val + 1)) →
    (∑ j, W j ≤ 2 ^ params.d) →
    ∀ (u : Fin (params.arity i) → Fin (params.domainSize (i.val + 1)) → F),
      (∀ v : Fin (params.arity i) → Fin (params.domainSize (i.val + 1)) → F,
        (∀ r, v r ∈ params.rsCode (i.val + 1)) →
        (∑ j ∈ Finset.univ.filter (fun j => ∀ r : Fin (params.arity i), u r j = v r j), W j) ≤
          B) →
      ∀ Z : Finset F,
        (∀ z ∈ Z, ∃ v ∈ params.rsCode (i.val + 1),
          B < ∑ j ∈ Finset.univ.filter
            (fun j => (∑ r : Fin (params.arity i), z ^ r.val • u r) j = v j), W j) →
        Z.card ≤ B_commit i

/-- Pointwise monotonicity of `WeightedCurveGapPerRound` in the per-round scalar budget. -/
theorem WeightedCurveGapPerRound.mono [DecidableEq F] {params : FRISmoothParams F} {B : ℕ}
    {B₁ B₂ : Fin params.m → ℕ} (hgap : WeightedCurveGapPerRound params B B₁)
    (hle : ∀ i : Fin params.m, B₁ i ≤ B₂ i) :
    WeightedCurveGapPerRound params B B₂ :=
  fun i W hW_le hW_sum u hno Z hZ =>
    (hgap i W hW_le hW_sum u hno Z hZ).trans (hle i)

/-- **Polymorphic uniform weighted curve proximity-gap contract** for all `m` smooth FRI folding
rounds at agreement threshold `B` and uniform bad-scalar budget `B_commit` (definitionally equal to
`WeightedCurveGapPerRound params B (fun _ => B_commit)`). -/
@[expose] def WeightedCurveGapBound [DecidableEq F] (params : FRISmoothParams F)
    (B B_commit : ℕ) : Prop :=
  WeightedCurveGapPerRound params B (fun _ => B_commit)

/-- **Polymorphic per-round weighted curve escape-probability contract** across all `m` smooth FRI
folding rounds at agreement threshold `B` and per-round escape probability budgets
`ε_commit : Fin params.m → ℝ≥0∞` (matching [BenSassonCarmonIshaiKoppartySaraf2020, Theorem 7.2]
with degree-`(l⁽ⁱ⁾ - 1)` curves). -/
@[expose] def WeightedCurveEscapePerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) (B : ℕ) (ε_commit : Fin params.m → ℝ≥0∞) : Prop :=
  ∀ (i : Fin params.m) (W : Fin (params.domainSize (i.val + 1)) → ℕ),
    (∀ j, W j ≤ 2 ^ params.cumLog (i.val + 1)) →
    (∑ j, W j ≤ 2 ^ params.d) →
    ∀ (u : Fin (params.arity i) → Fin (params.domainSize (i.val + 1)) → F),
      (∀ v : Fin (params.arity i) → Fin (params.domainSize (i.val + 1)) → F,
        (∀ r, v r ∈ params.rsCode (i.val + 1)) →
        (∑ j ∈ Finset.univ.filter (fun j => ∀ r : Fin (params.arity i), u r j = v r j), W j) ≤
          B) →
      (PMF.uniformOfFintype F).toOuterMeasure
        {z : F | ∃ v ∈ params.rsCode (i.val + 1),
          B < ∑ j ∈ Finset.univ.filter
            (fun j => (∑ r : Fin (params.arity i), z ^ r.val • u r) j = v j), W j} ≤
        ε_commit i

/-- Pointwise monotonicity of `WeightedCurveEscapePerRound` in the per-round escape budget. -/
theorem WeightedCurveEscapePerRound.mono [Fintype F] [DecidableEq F]
    {params : FRISmoothParams F} {B : ℕ} {ε₁ ε₂ : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params B ε₁)
    (hle : ∀ i : Fin params.m, ε₁ i ≤ ε₂ i) :
    WeightedCurveEscapePerRound params B ε₂ :=
  fun i W hW_le hW_sum u hno => (hesc i W hW_le hW_sum u hno).trans (hle i)

/-- Every integer per-round bad-scalar bound `WeightedCurveGapPerRound params B B_commit` induces a
per-round escape-probability bound `ε_commit i = B_commit i / |F|`. -/
theorem weightedCurveEscapePerRound_of_gapPerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {B : ℕ} {B_commit : Fin params.m → ℕ}
    (hgap : WeightedCurveGapPerRound params B B_commit) :
    WeightedCurveEscapePerRound params B
      (fun i => (B_commit i : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
  intro i W hW_le hW_sum u hno_corr
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr
    (hgap i W hW_le hW_sum u hno_corr _ fun z hz => (Finset.mem_filter.mp hz).2)) _

end SmoothCurveGapContracts

/-! ### Smooth Unique-Decoding Curve-Gap Upgrade -/

section SmoothUniqueDecodingUpgrade

variable {F : Type} [Field F]

/-- Unweighted degree-`(l⁽ⁱ⁾ - 1)` curve proximity-gap hypothesis across all `m` smooth FRI folding
rounds at unique-decoding radii `e / 2 ^ cumLog (i + 1)` (matching
[BenSassonCarmonIshaiKoppartySaraf2020, Theorem 6.1]). -/
@[expose] def UniqueCurveGapHypothesis [DecidableEq F] (params : FRISmoothParams F) (e : ℕ) :
    Prop :=
  ∀ (i : Fin params.m)
    (u : Fin (params.arity i) → Fin (params.domainSize (i.val + 1)) → F) (Z : Finset F),
    (params.arity i - 1) * params.domainSize (i.val + 1) < Z.card →
    (∀ z ∈ Z, ∃ v ∈ params.rsCode (i.val + 1),
      hammingDist (∑ r : Fin (params.arity i), z ^ r.val • u r) v ≤
        e / 2 ^ params.cumLog (i.val + 1)) →
    ∃ D' : Finset (Fin (params.domainSize (i.val + 1))),
      ∃ v : Fin (params.arity i) → Fin (params.domainSize (i.val + 1)) → F,
        (∀ r, v r ∈ params.rsCode (i.val + 1)) ∧
        params.domainSize (i.val + 1) - e / 2 ^ params.cumLog (i.val + 1) ≤ D'.card ∧
        ∀ j ∈ D', ∀ r : Fin (params.arity i), u r j = v r j

omit [Field F] in
private theorem hammingDist_le_div_of_weighted_agree [DecidableEq F] {N M total e : ℕ}
    (hMN : M * N = total) {W : Fin N → ℕ} (hW : ∀ j, W j ≤ M)
    {x y : Fin N → F} (hwt : total - e - 1 < ∑ j ∈ Finset.univ.filter (fun j => x j = y j), W j) :
    hammingDist x y ≤ e / M := by
  let S := Finset.univ.filter fun j : Fin N => x j = y j
  have hsum : (∑ j ∈ S, W j) ≤ M * S.card :=
    (Finset.sum_le_sum fun j _ => hW j).trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hpart : S.card + hammingDist x y = N := by
    simpa only [S, Fintype.card_fin] using card_filter_eq_add_hammingDist x y
  have hmul : M * S.card + M * hammingDist x y = total := by rw [← mul_add, hpart, hMN]
  change total - e - 1 < ∑ j ∈ S, W j at hwt
  have hM : 0 < M := Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt (hwt.trans_le hsum))
  rw [Nat.le_div_iff_mul_le hM, mul_comm]
  omega

/-- **Conditional step (shrinking per-round smooth unique-decoding weighted upgrade)**: inside the
unique-decoding regime `2 * e + params.dim 0 ≤ 2 ^ d`, assuming `UniqueCurveGapHypothesis params e`
yields `WeightedCurveGapPerRound` via `Folding.lean`'s `weighted_agree_of_curve_many` with
telescoping budget `fun i => (params.arity i - 1) * params.domainSize (i.val + 1)` (whose sum over
all `m` rounds is `2 ^ d - 2 ^ (d - totalLog) < 2 ^ d`). This does not itself prove the unweighted
curve proximity-gap theorem. -/
theorem weightedCurveGapPerRound_of_uniqueCurveGap [DecidableEq F]
    (params : FRISmoothParams F) {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    (hgap : UniqueCurveGapHypothesis params e) :
    WeightedCurveGapPerRound params (2 ^ params.d - e - 1)
      (fun i => (params.arity i - 1) * params.domainSize (i.val + 1)) := by
  intro i W hW_le _ u hno_corr Z hZ_good
  have hMN := params.two_pow_cumLog_mul_domainSize (i := i.val + 1) i.isLt
  -- Assume for contradiction that `#Z > (arity i - 1) * domainSize (i + 1)` and apply `hgap`.
  by_contra! hZ_gt
  obtain ⟨D', v, hv_rs, hD'_card, hD'_agree⟩ := hgap i u Z hZ_gt fun z hz => by
    obtain ⟨w, hw, hwt⟩ := hZ_good z hz
    exact ⟨w, hw, hammingDist_le_div_of_weighted_agree hMN hW_le hwt⟩
  -- Lift per-scalar weighted agreement back to simultaneous weighted agreement via unique decoding.
  refine not_lt_of_ge (hno_corr v hv_rs) <| weighted_agree_of_curve_many
    (le_trans (by omega) (params.two_le_arity i)) W u v Z _
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ <| by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_le
          (Finset.univ : Finset (Fin (params.domainSize (i.val + 1)))) _) hZ_gt)
    fun z hz => ?_
  obtain ⟨w, hw_rs, hw_wt⟩ := hZ_good z hz
  have hpart := card_filter_eq_add_hammingDist
    (∑ r : Fin (params.arity i), z ^ r.val • u r) (∑ r : Fin (params.arity i), z ^ r.val • v r)
  rw [Fintype.card_fin] at hpart
  have hcard : D'.card ≤ (Finset.univ.filter fun j =>
      (∑ r : Fin (params.arity i), z ^ r.val • u r) j =
        (∑ r : Fin (params.arity i), z ^ r.val • v r) j).card :=
    Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
      simpa [Finset.sum_apply] using Finset.sum_congr rfl fun r _ =>
        congrArg (z ^ r.val • ·) (hD'_agree j hj r)⟩
  have hcurve_rs : (∑ r : Fin (params.arity i), z ^ r.val • v r) ∈ params.rsCode (i.val + 1) :=
    Submodule.sum_mem _ fun r _ => (params.rsCode (i.val + 1)).smul_mem _ (hv_rs r)
  -- Unique decoding forces `w` to coincide with the combined codeword `∑ r, z ^ r • v r`.
  rw [eq_of_hammingDist_le_reedSolomon
    (cosetEval_injective params.hg params.hω (params.cumLog_le_d i.isLt))
    (by simpa only [Fintype.card_fin] using params.two_mul_div_add_dim_le huniq i)
    hw_rs hcurve_rs
    (hammingDist_le_div_of_weighted_agree hMN hW_le hw_wt) (by omega)] at hw_wt
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hw_wt

/-- **Conditional step (uniform smooth unique-decoding weighted upgrade)**: inside the
unique-decoding regime `2 * e + params.dim 0 ≤ 2 ^ d`, assuming `UniqueCurveGapHypothesis params e`
yields uniform `WeightedCurveGapBound` with round-`0` budget `2 ^ d - 2 ^ (d - firstStepLog)` via
`FRISmoothParams.arity_sub_one_mul_domainSize_le_first`. -/
theorem weightedCurveGapBound_of_uniqueCurveGap [DecidableEq F]
    (params : FRISmoothParams F) {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    (hgap : UniqueCurveGapHypothesis params e) :
    WeightedCurveGapBound params (2 ^ params.d - e - 1)
      (2 ^ params.d - 2 ^ (params.d - params.firstStepLog)) :=
  (weightedCurveGapPerRound_of_uniqueCurveGap params huniq hgap).mono
    params.arity_sub_one_mul_domainSize_le_first

end SmoothUniqueDecodingUpgrade

/-! ### Unconditional Round-by-Round Soundness, Query Escape, and Commit Escape -/

section SmoothEscapeBounds

variable {F : Type} [Field F]

private theorem friSmoothCommitDoomed_congr_round [DecidableEq F] (params : FRISmoothParams F)
    (B : ℕ) (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    {i₁ i₂ : ℕ} (h : i₁ = i₂) (hi₁ : i₁ ≤ params.m) (hi₂ : i₂ ≤ params.m) :
    friSmoothCommitDoomed params B stmt pref i₁ hi₁ ↔
      friSmoothCommitDoomed params B stmt pref i₂ hi₂ :=
  h ▸ Iff.rfl

/-- **Unconditional round-by-round soundness invariant for smooth `friSmoothIOP`**: for every
distance threshold `e : ℕ`, `friSmoothIOP params` satisfies `IOPRoundByRoundSoundness` with respect
to `params.proximityLang e`, `friSmoothDoomed params (2 ^ params.d - e - 1)`, and
`friSmoothGoodStep params (2 ^ params.d - e - 1)`. -/
theorem friSmoothIOP_rbrSound [DecidableEq F] (params : FRISmoothParams F) (e : ℕ) :
    IOPRoundByRoundSoundness (friSmoothIOP params) (params.proximityLang e)
      (friSmoothDoomed params (2 ^ params.d - e - 1))
      (friSmoothGoodStep params (2 ^ params.d - e - 1)) where
  init_doomed stmt hnot := by
    rw [friSmoothDoomed_nil_iff]
    intro c hc
    have he_lt : e < hammingDist stmt c := Nat.lt_of_not_ge fun h => hnot ⟨c, hc, h⟩
    have hpart := Fintype.card_fin (2 ^ params.d) ▸ card_filter_eq_add_hammingDist stmt c
    omega
  step_doomed stmt pref π c _ hgood := by
    by_cases h : pref.length ≤ params.m
    · simpa only [friSmoothGoodStep, h, ↓reduceIte] using hgood
    · simp only [friSmoothDoomed, List.length_append, List.length_singleton]
      split_ifs <;> omega
  reject_of_doomed stmt oracles chals hdoomed := by
    rw [friSmoothDoomed, dite_eq_right (by simp), ite_eq_left (by simp),
      prefQueryIdxs_ofFn _ _ (Nat.lt_succ_self _)] at hdoomed
    obtain ⟨a, ha⟩ := hdoomed
    exact Bool.eq_false_iff.mpr fun hacc => ha <|
      (friSmoothTranscriptSingleAccepts_ofFn_iff params stmt oracles chals _).mpr
        ((iopVerify_friSmoothIOP_eq_true_iff params stmt chals oracles).mp hacc a)

omit [Field F] in
/-- Projecting a uniform `FRIChal F d q` onto its folding scalar `foldScalar` yields the uniform
distribution on `F`. -/
theorem uniformOfFintype_friChal_map_foldScalar [Fintype F] [Nonempty F] (d q : ℕ) :
    (PMF.uniformOfFintype (FRIChal F d q)).map FRIChal.foldScalar =
      PMF.uniformOfFintype F := by
  have : Nonempty (Fin q → Fin (2 ^ d)) := ⟨fun _ => ⟨0, Nat.two_pow_pos d⟩⟩
  have hfs : FRIChal.foldScalar = Prod.fst ∘ FRIChal.equivProd F d q := rfl
  rw [hfs, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (FRIChal.equivProd F d q),
    Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]

omit [Field F] in
/-- Cardinality of `FRIChal` elements whose `q` query starting indices all lie in `S`. -/
private theorem card_filter_queryIdxs_mem [Fintype F] {d q : ℕ}
    (S : Finset (Fin (2 ^ d))) :
    (Finset.univ.filter fun c : FRIChal F d q => ∀ a : Fin q, c.queryIdxs a ∈ S).card =
      Fintype.card F * S.card ^ q := by
  rw [← Fintype.card_subtype, Fintype.card_congr
    { toFun := fun ⟨c, hc⟩ => (c.foldScalar, fun a : Fin q => (⟨c.queryIdxs a, hc a⟩ : S))
      invFun := fun ⟨z, f⟩ => ⟨⟨z, fun a => (f a).val⟩, fun a => (f a).property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }]
  simp [Fintype.card_prod, Fintype.card_coe]

/-- When `pref.length = m` and `pref` is doomed at threshold `B`, at most `B` starting points in
`Fin (2 ^ d)` pass `friSmoothFinalPasses` against any final oracle `π`. -/
theorem card_filter_friSmoothFinalPasses_le_of_friSmoothDoomed [DecidableEq F]
    (params : FRISmoothParams F) {B : ℕ} {stmt : OracleTable params.d F}
    {pref : List (OracleTable params.d F × FRIChal F params.d params.q)}
    (hlen : pref.length = params.m) (π : OracleTable params.d F)
    (hdoomed : friSmoothDoomed params B stmt pref) :
    (Finset.univ.filter fun s => friSmoothFinalPasses params stmt pref π s).card ≤ B := by
  simp only [friSmoothDoomed, hlen.le, ↓reduceDIte] at hdoomed
  exact (card_filter_friSmoothFinalPasses_le params stmt pref hlen π).trans
    (((friSmoothCommitDoomed_congr_round params B stmt pref hlen hlen.le le_rfl).mp hdoomed)
      (friSmoothFinalCodeword params π) (friSmoothFinalCodeword_mem_rsCode params π))

/-- **Unconditional smooth query-round escape bound**: when `pref.length = m` and `pref` is doomed
at threshold `B`, the probability over a uniform `FRIChal` that all `q` query repetitions pass is
at most `(B / 2 ^ d) ^ q`. -/
theorem friSmoothQueryRound_escape_le [Fintype F] [DecidableEq F] (params : FRISmoothParams F)
    (B : ℕ) (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hlen : pref.length = params.m) (π : OracleTable params.d F)
    (hdoomed : friSmoothDoomed params B stmt pref) :
    (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params B stmt pref π c} ≤
      ((B : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^ params.q := by
  classical
  -- Rewrite the escape event as all `q` sampled starting indices landing in `goodS`.
  let goodS := Finset.univ.filter fun s => friSmoothFinalPasses params stmt pref π s
  have hbad_eq : {c : FRIChal F params.d params.q | ¬ friSmoothGoodStep params B stmt pref π c} =
      {c | ∀ a : Fin params.q, c.queryIdxs a ∈ goodS} := by
    ext c
    rw [Set.mem_ofPred_eq, friSmoothGoodStep, ite_eq_left hlen.le, friSmoothDoomed,
      dite_eq_right (by simp [hlen]), ite_eq_left (by simp [hlen]),
      ← hlen, prefQueryIdxs_append_self]
    simp [friSmoothTranscriptSingleAccepts_append_iff params stmt pref hlen π c, goodS]
  have hcard := card_filter_friSmoothFinalPasses_le_of_friSmoothDoomed params hlen π hdoomed
  rw [hbad_eq]
  -- Compare the uniform probability directly via exact cardinality counting on `FRIChal`.
  refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div
    (α := FRIChal F params.d params.q) (P := fun c => ∀ a : Fin params.q, c.queryIdxs a ∈ goodS)
    (A := B ^ params.q) (B := (2 ^ params.d) ^ params.q)
    (Nat.pow_pos (Nat.pow_pos (by omega))) ?_).trans_eq ?_
  · rw [card_filter_queryIdxs_mem goodS, card_friChal]
    calc (2 ^ params.d) ^ params.q * (Fintype.card F * goodS.card ^ params.q)
        = goodS.card ^ params.q * (Fintype.card F * (2 ^ params.d) ^ params.q) := by ring
      _ ≤ B ^ params.q * (Fintype.card F * (2 ^ params.d) ^ params.q) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard _)
  · simp [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

private theorem sum_agree_foldComp_le_of_commitDoomed [DecidableEq F] (params : FRISmoothParams F)
    {B : ℕ} (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (ir : Fin params.m) (π : OracleTable params.d F)
    (hcommit : friSmoothCommitDoomed params B stmt pref ir.val ir.isLt.le)
    (v : Fin (params.arity ir) → Fin (params.domainSize (ir.val + 1)) → F)
    (hv : ∀ r, v r ∈ params.rsCode (ir.val + 1)) :
    (∑ j ∈ Finset.univ.filter (fun j => ∀ r : Fin (params.arity ir),
        foldComp (params.g ^ (2 ^ params.cumLog ir.val)) (params.ω ^ (2 ^ params.cumLog ir.val))
          (fun idx => restrictOracle (i := params.cumLog ir.val) π
            (params.fiberDomainEquiv ir idx)) r j = v r j),
      friSmoothNextWeight params stmt pref ir.val ir.isLt π j) ≤ B := by
  -- Transport Reed–Solomon membership of each component `v r` to the powered coset domain.
  have hpow (x : F) : (x ^ (2 ^ params.cumLog ir.val)) ^ params.arity ir =
      x ^ (2 ^ params.cumLog (ir.val + 1)) := by
    rw [params.cumLog_succ ir, FRISmoothParams.arity, ← pow_mul, ← pow_add]
  have hωi : IsPrimitiveRoot (params.ω ^ (2 ^ params.cumLog ir.val))
      (params.arity ir * params.domainSize (ir.val + 1)) :=
    params.domainSize_eq_arity_mul_succ ir ▸
      isPrimitiveRoot_pow_two_pow params.hω (params.cumLog_le_d ir.isLt.le)
  have hv' (r : Fin (params.arity ir)) : v r ∈ reedSolomon
      (cosetPoint ((params.g ^ (2 ^ params.cumLog ir.val)) ^ params.arity ir)
        ((params.ω ^ (2 ^ params.cumLog ir.val)) ^ params.arity ir)
        (params.domainSize (ir.val + 1))) (params.dim (ir.val + 1)) := by
    simpa only [FRISmoothParams.rsCode, FRISmoothParams.eval, cosetEval, hpow] using hv r
  -- Lift simultaneous component agreement back to an unfolded codeword `c ∘ eqv.symm ∈ rsCode i`.
  let eqv := params.fiberDomainEquiv ir
  obtain ⟨c, hc_rs, -, hc_sum⟩ := exists_mem_reedSolomon_weighted_agree_lift
    (pow_ne_zero _ params.hg) (params.arity_cast_ne_zero ir) (Nat.pow_pos (by omega)) hωi
    (fun idx => restrictOracle (i := params.cumLog ir.val) π (eqv idx)) v hv'
    (fun idx => friSmoothOracleFilterWeight params stmt pref ir.val ir.isLt.le π (eqv idx))
  obtain ⟨p, hp, hpeq⟩ := mem_reedSolomon.mp hc_rs
  have hc'_rs : (c ∘ eqv.symm) ∈ params.rsCode ir.val := mem_reedSolomon.mpr
    ⟨p, (params.dim_eq_arity_mul_succ ir).symm ▸ hp, funext fun y => congrFun hpeq (eqv.symm y)⟩
  refine (hc_sum.trans_eq ?_).trans
    ((sum_agree_friSmoothOracleFilterWeight_le params stmt pref ir.val ir.isLt.le π
      (c ∘ eqv.symm)).trans (hcommit _ hc'_rs))
  simp only [Finset.sum_filter, Function.comp_apply]
  exact (Finset.sum_congr rfl fun idx _ => by simp).trans (Equiv.sum_comp eqv _)

/-- **Conditional step (smooth commit-round escape bound assuming `WeightedCurveEscapePerRound`)**:
when `pref.length < m` and `pref` is doomed at threshold `B`, the probability over a uniform
`FRIChal` that the `l⁽ⁱ⁾`-to-1 folded target escapes to `> B` weighted agreement with
`params.rsCode (pref.length + 1)` is at most `ε_commit ⟨pref.length, hpm⟩`. Reuses
`Folding.lean`'s `exists_mem_reedSolomon_weighted_agree_lift` and `foldWord_eq_sum_smul`. -/
theorem friSmoothCommitRound_escape_le_of_weightedCurveEscapePerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {B : ℕ} {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params B ε_commit)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hpm : pref.length < params.m) (π : OracleTable params.d F)
    (hdoomed : friSmoothDoomed params B stmt pref) :
    (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params B stmt pref π c} ≤
      ε_commit ⟨pref.length, hpm⟩ := by
  let ir : Fin params.m := ⟨pref.length, hpm⟩
  have hcommit : friSmoothCommitDoomed params B stmt pref pref.length hpm.le := by
    simpa only [friSmoothDoomed, hpm.le, ↓reduceDIte] using hdoomed
  let u := foldComp (params.g ^ (2 ^ params.cumLog pref.length))
    (params.ω ^ (2 ^ params.cumLog pref.length))
    (fun idx => restrictOracle (i := params.cumLog pref.length) π (params.fiberDomainEquiv ir idx))
  let W_next := friSmoothNextWeight params stmt pref pref.length hpm π
  -- Pull the bad-challenge event back along `FRIChal.foldScalar` to the degree-`(l⁽ⁱ⁾ - 1)` curve.
  have hbad_eq : {c : FRIChal F params.d params.q | ¬ friSmoothGoodStep params B stmt pref π c} =
      FRIChal.foldScalar ⁻¹' {z : F | ∃ v ∈ params.rsCode (pref.length + 1),
        B < ∑ j ∈ Finset.univ.filter
          (fun j => (∑ r : Fin (params.arity ir), z ^ r.val • u r) j = v j), W_next j} := by
    ext c
    have hle' : (pref ++ [(π, c)]).length ≤ params.m := by simp [Nat.succ_le_of_lt hpm]
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq, friSmoothGoodStep,
      ite_eq_left hpm.le, friSmoothDoomed, dite_eq_left hle',
      friSmoothCommitDoomed_congr_round params B stmt (pref ++ [(π, c)]) (by simp) hle' hpm,
      friSmoothCommitDoomed, friSmoothTargetWord_append_step params stmt pref hpm π c,
      friSmoothPreWeight_append_step params stmt pref hpm π c]
    simp [foldWord_eq_sum_smul, W_next, u, ir]
  rw [hbad_eq, ← PMF.toOuterMeasure_map_apply,
    uniformOfFintype_friChal_map_foldScalar params.d params.q]
  exact hesc ir W_next (friSmoothNextWeight_le params stmt pref _ hpm π)
    (sum_friSmoothNextWeight_le params stmt pref _ hpm π) u
    (sum_agree_foldComp_le_of_commitDoomed params stmt pref ir π hcommit)

/-- **Conditional step (smooth commit-round escape bound assuming `WeightedCurveGapPerRound`)**:
discharging `WeightedCurveGapPerRound` is left to the caller. -/
theorem friSmoothCommitRound_escape_le_of_weightedCurveGapPerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {B : ℕ} {B_commit : Fin params.m → ℕ}
    (hgap : WeightedCurveGapPerRound params B B_commit)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hpm : pref.length < params.m) (π : OracleTable params.d F)
    (hdoomed : friSmoothDoomed params B stmt pref) :
    (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params B stmt pref π c} ≤
      (B_commit ⟨pref.length, hpm⟩ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
  friSmoothCommitRound_escape_le_of_weightedCurveEscapePerRound params
    (weightedCurveEscapePerRound_of_gapPerRound params hgap) stmt pref hpm π hdoomed

/-- **Conditional step (smooth commit-round escape bound assuming `WeightedCurveGapBound`)**:
discharging `WeightedCurveGapBound` is left to the caller. -/
theorem friSmoothCommitRound_escape_le_of_weightedCurveGap [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {B B_commit : ℕ}
    (hgap : WeightedCurveGapBound params B B_commit)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hpm : pref.length < params.m) (π : OracleTable params.d F)
    (hdoomed : friSmoothDoomed params B stmt pref) :
    (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params B stmt pref π c} ≤
      (B_commit : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
  friSmoothCommitRound_escape_le_of_weightedCurveGapPerRound params hgap stmt pref hpm π hdoomed

end SmoothEscapeBounds

end Cslib.Crypto.Protocols.FRI
