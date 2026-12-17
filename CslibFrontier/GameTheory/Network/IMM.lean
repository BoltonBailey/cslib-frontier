/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.IMM.Execution
public import CslibFrontier.GameTheory.Network.IMM.Parameters
public import CslibFrontier.GameTheory.Network.ReverseInfluenceSampling.ReachabilityCost
public import CslibFrontier.GameTheory.Network.TriggeringModel
import CslibFrontier.GameTheory.Network.IMM.Approximation
import CslibFrontier.GameTheory.Network.IMM.Online
import CslibFrontier.GameTheory.Network.TriggeringModel.Exploration
import CslibFrontier.GameTheory.Network.IMM.Expectation
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Influence maximization by martingales under the triggering model

This module proves a step toward [TangShiXiao2015], Theorem 4, p. 1545. The expected
machine running time remains open.
[Issue #17903](https://github.com/cslib-community/cslib-frontier/issues/17903)
tracks triggering-set sampling, threshold arithmetic and greedy selection on the Word-RAM.

Algorithm 3 keeps the samples used to estimate the lower bound in Algorithm 2. The proof
controls all eligible prefixes simultaneously, including the one chosen by the algorithm.

## Main definitions

* `TriggeringModel.imm` runs the online algorithm with fresh triggering draws.

## Main results

* `TriggeringModel.imm_eq_map_run` identifies the joint law of the seeds, sample count,
  probe count and charge with the law of `Schedule.run` on a finite independent tape.
* `TriggeringModel.imm_approx_and_expected_work` proves the approximation guarantee
  and bounds the expected charge of the same run. A record has weight equal to
  the sum of `max 1 (inDegree v)` over its vertices, as in `TriggeringModel.cost_rrDraw`.
  We charge this once for generation and again for each selection using that record.
  Every selection also incurs `n * k` candidate slots. These are abstract weights.
  They omit input preparation, deduplication, indexing, threshold arithmetic and
  the implementation of triggering draws.

## Proof outline

`Schedule.evalWith_online` transfers the joint law of seeds and counters to an independent
tape. On this tape `measure_failure` bounds the probability of a bad stopped prefix and
`integral_volume` bounds its expected selection charges. Generation costs at most another
copy of that volume. The factor `66050 = 2 * 33024 + 2` also includes the candidate slots.

## References

* [TangShiXiao2015], §§2.2–3.4, Algorithms 1–3, equations (5), (6), (9) and Theorem 4.
-/

public section

namespace Cslib.GameTheory.Network.TriggeringModel

open Cslib.OracleComp Cslib.Probability Finset MeasureTheory Real IMM

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  {G : Digraph V} [DecidableRel G.Adj] (M : TriggeringModel G)
  {xs : List V} {k N : ℕ} {ε ℓ : ℝ} {μ : PMF (Finset V)} {O : Finset V}

/-- Algorithm 3 of [TangShiXiao2015], with ties resolved in the order of `xs`.
Each draw opens entire triggering sets on first visit. For accounting we use the
graph's predecessor lists, padding an empty row to one slot as in `cost_rrDraw`. -/
noncomputable def imm (xs : List V) (k : ℕ) (ε ℓ : ℝ) : PMF (Result V) :=
  let n := Fintype.card V
  let P := schedule n k ε ℓ
  let incoming := fun v => (G.inNeighbors v).toList
  evalWith M.rrHandler (P.online (rrCost incoming) xs k (rrDraw G) (P.horizon n))

/-- Running IMM online has the same joint output law as running on an independent
tape of RR sets. This identity needs no accuracy or sample size assumptions. -/
theorem imm_eq_map_run (xs : List V) (k : ℕ) (ε ℓ : ℝ) :
    let n := Fintype.card V
    let P := schedule n k ε ℓ
    let incoming := fun v => (G.inNeighbors v).toList
    M.imm xs k ε ℓ =
      (PMF.pi (fun _ : Fin (P.horizon n) => M.rrLaw)).map (P.run (rrCost incoming) xs k) := by
  unfold imm
  simp only [Schedule.evalWith_online, M.evalWith_rrDraw]

omit [Nonempty V] in
private theorem integral_charges [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    (hxs : O ⊆ xs.toFinset) (hn : 2 ≤ Fintype.card V)
    (hk : 0 < k) (he : 0 < ε) (he' : ε ≤ 1) (hl : 0 ≤ ℓ)
    (hO : O.card = k) (hs : ∀ v, hit μ {v} ≤ hit μ O) :
    let n := Fintype.card V
    let P := schedule n k ε ℓ
    let incoming := fun v => (G.inNeighbors v).toList
    P.probe (rounds n) ≤ N →
    (∫ ω, P.charges (rrCost incoming) xs k ω ∂Measure.pi (fun _ : Fin N => μ.toMeasure)) ≤
      66050 * ((n : ℝ) + ∑ v, (G.inDegree v : ℝ)) * (((k : ℝ) + ℓ) * log n / ε ^ 2) := by
  intro n P incoming hN
  let K := ((k : ℝ) + ℓ) * log n / ε ^ 2
  let W := (n : ℝ) + ∑ v, (G.inDegree v : ℝ)
  let ν := Measure.pi (fun _ : Fin N => μ.toMeasure)
  let vol := P.volume (rrCost incoming) xs k (N := N)
  obtain ⟨hK, hR, -, -⟩ := schedule_size hn hk (hO.symm.le.trans (card_le_univ O)) he he' hl
  have hK0 : 0 ≤ K := by change 1 ≤ 2 * K at hK; linarith
  have hw : (rrCost incoming univ : ℝ) ≤ W := by
    have rows := rrCost_univ_le_card_add_sum_inDegree incoming (G := G) (by simp [incoming])
      (fun v => (G.inNeighbors v).nodup_toList)
    unfold W
    exact_mod_cast rows
  have hvol : (∫ ω, vol ω ∂ν) ≤ 33024 * W * K :=
    (integral_volume incoming hxs hn hk he he' hl hO hs hN).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) hK0)
  have hpoint (ω : Fin N → Finset V) :
      P.charges (rrCost incoming) xs k ω ≤ 2 * vol ω + 2 * K * W := by
    apply add_le_add
    · rw [two_mul]
      apply add_le_add_left
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => sum_nonneg fun j _ => Nat.cast_nonneg _)
    · rw [mul_right_comm]
      exact mul_le_mul ((mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr (P.stop_le xs k ω)) 1) (Nat.cast_nonneg k)).trans hR)
        (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _) (by positivity)
  have hint : Integrable vol ν := Integrable.of_finite
  have hi := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite hpoint
  rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hi
  change _ ≤ 66050 * W * K
  linarith only [hi, hvol]

omit [Nonempty V] [DecidableRel G.Adj] in
private theorem optimal (hkn : k ≤ Fintype.card V) :
    ∃ O : Finset V, O.card = k ∧ ∀ S : Finset V, S.card ≤ k → M.influence S ≤ M.influence O := by
  have hU : k ≤ (univ : Finset V).card := by simpa using hkn
  obtain ⟨S, hs, he⟩ := exists_subset_card_eq hU
  classical
  obtain ⟨O, ho, hm⟩ := exists_max_image (univ.powersetCard k) M.influence
    ⟨S, mem_powersetCard.mpr ⟨hs, he⟩⟩
  refine ⟨O, (mem_powersetCard.mp ho).2, fun T hT => ?_⟩
  obtain ⟨U, hTU, hsU, hU⟩ := exists_subsuperset_card_eq (subset_univ T) hT hU
  exact (M.monotone_influence hTU).trans (hm U (mem_powersetCard.mpr ⟨hsU, hU⟩))

private theorem confidence {n : ℕ} (hn : 2 ≤ n) (hl : 0 ≤ ℓ) :
    exp (-(ℓ * log (2 * n))) ≤ 1 / (n : ℝ) ^ ℓ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [rpow_def_of_pos hn0, one_div, ← exp_neg, mul_comm ℓ]
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (log_le_log hn0 (by linarith)) hl))

/-- A step toward [TangShiXiao2015], Theorem 4. The expected running time of a concrete
machine implementation remains open. The Word-RAM target is tracked in
[issue #17903](https://github.com/cslib-community/cslib-frontier/issues/17903).
On any finite triggering model on `n ≥ 2` vertices with `1 ≤ k ≤ n`, `0 < ε ≤ 1`
and `ℓ ≥ 0`, Algorithm 3 selects exactly `k` seeds. With probability at least
`1 - n^(-ℓ)` they achieve a `1 - 1/e - ε` fraction of the best influence.
The confidence bound is informative for `ℓ > 0` and the approximation factor is positive
for `ε < 1 - exp (-1)`. The expectation bounds the abstract `Schedule.charges` for
generation, all selections and candidate slots. -/
theorem imm_approx_and_expected_work (hxs : xs.toFinset = univ) (hn : 2 ≤ Fintype.card V)
    (hk : 0 < k) (hkn : k ≤ Fintype.card V) (he : 0 < ε) (he' : ε ≤ 1) (hl : 0 ≤ ℓ) :
    let n := Fintype.card V
    let law := M.imm xs k ε ℓ
    (∀ out ∈ law.support, out.seeds.card = k ∧ 0 < out.samples ∧
        out.samples ≤ (schedule n k ε ℓ).horizon n) ∧
      1 - 1 / (n : ℝ) ^ ℓ ≤ (law.toOuterMeasure
        {out | ∀ T : Finset V, T.card ≤ k →
          (1 - exp (-1) - ε) * M.influence T ≤ M.influence out.seeds}).toReal ∧
      (∑' out, (law out).toReal * out.cost) ≤
        66050 * ((n : ℝ) + ∑ v, (G.inDegree v : ℝ)) * (((k : ℝ) + ℓ) * log n / ε ^ 2) := by
  intro n
  let P := schedule n k ε ℓ
  rw [M.imm_eq_map_run]
  let μ := M.rrLaw
  have hhit (S : Finset V) : M.influence S = n * hit μ S := M.influence_eq_card_mul_rr_hit S
  let : MeasurableSpace (Finset V) := ⊤
  let : MeasurableSingletonClass (Finset V) := ⟨fun _ => trivial⟩
  let N := P.horizon n
  let ν := Measure.pi (fun _ : Fin N => μ.toMeasure)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨O, hO, hmax⟩ := M.optimal hkn
  have hx : O ⊆ xs.toFinset := hxs ▸ subset_univ O
  have hq (S : Finset V) (hS : S.card ≤ k) : hit μ S ≤ hit μ O := by
    apply (mul_le_mul_iff_right₀ hn0).mp
    rw [← hhit, ← hhit]
    exact hmax S hS
  have hbase (S : Finset V) (hS : S.card = k) : (k : ℝ) ≤ Fintype.card V * hit μ S := by
    rw [← hhit, ← hS]
    exact M.card_le_influence S
  refine ⟨?_, ?_, ?_⟩
  · intro out hout
    rw [PMF.support_map] at hout
    obtain ⟨ω, -, rfl⟩ := hout
    have ht : P.length xs k ω ≤ N := P.length_le xs k ω
    rw [Schedule.run_eq]
    refine ⟨(P.card_seeds xs k ω).trans (by rw [hxs, card_univ, min_eq_left hkn]), ?_⟩
    change 0 < min (P.length xs k ω) N ∧ min (P.length xs k ω) N ≤ N
    rw [min_eq_left ht]
    exact ⟨lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _), ht⟩
  · have ht : P.target ≤ N * hit μ O := by
      refine (P.target_lt_required_mul (rounds n)
        (show 0 < 1 / (n : ℝ) by positivity)).le.trans ?_
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hn0).mpr
        ((show (1 : ℝ) ≤ k by exact_mod_cast hk).trans (hbase O hO))) (Nat.cast_nonneg _)
    have fail := measure_failure (N := N) (μ := μ) hx he hl hO hbase ht
    let E := {ω : Fin N → Finset V | hit μ (P.seeds xs k ω) < (1 - exp (-1) - ε) * hit μ O}
    have good : 1 - 1 / (n : ℝ) ^ ℓ ≤ ν.real Eᶜ := by
      rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
      exact sub_le_sub_left (fail.trans (confidence hn hl)) 1
    rw [PMF.toOuterMeasure_map_apply,
      ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite _).measurableSet,
      PMF.toMeasure_pi]
    refine good.trans (measureReal_mono ?_)
    intro ω hω T hT
    rw [Schedule.run_eq]
    rcases le_or_gt (1 - exp (-1) - ε) 0 with hr | hr
    · exact (mul_nonpos_of_nonpos_of_nonneg hr
        ((Nat.cast_nonneg _).trans (M.card_le_influence T))).trans
          ((Nat.cast_nonneg _).trans (M.card_le_influence _))
    refine (mul_le_mul_of_nonneg_left (hmax T hT) hr.le).trans ?_
    rw [hhit O, hhit, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt hω) hn0.le
  · rw [PMF.tsum_map_toReal_mul _ (Set.toFinite _), tsum_fintype]
    have hh := integral_charges (G := G) (μ := μ) (N := N) hx hn hk he he' hl hO
      (fun v => hq {v} (by rw [card_singleton]; exact hk)) (le_max_left _ _)
    rw [← PMF.toMeasure_pi, _root_.PMF.integral_eq_sum] at hh
    simpa only [smul_eq_mul, Schedule.run_eq] using hh

end Cslib.GameTheory.Network.TriggeringModel
