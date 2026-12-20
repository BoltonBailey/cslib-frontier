/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CrossInterpolation
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch

/-!
# Quantum pivot detection for an open tensor network

Partition the exterior bits of an open network into row and column bits. Its partially
contracted tensor is a matrix, whose total sum is the contraction obtained by capping every
exterior bit with the all-one table. Exact cross interpolation reconstructs this sum from
selected row and column marginals once a nonsingular selected minor reaches the matrix rank.

The discrepancy oracle tests a bordered determinant, so its predicate uses no division. For
any nonsingular selected minor, either the cross reconstructs the whole exterior tensor, or
the existing random-iteration Grover algorithm finds a discrepancy with probability at least
`1/4`. A discrepancy certifies that the exterior matrix has greater rank than the selected
minor. The search makes `Nat.sqrt d` phase queries, where `d` is the number of pairs of boundary
assignments. This is one search stage in the quantum query model, counting calls to the residual
phase oracle. Its implementation from boundary-entry evaluations has a separate cost, and no
gate-complexity bound is asserted here. The adaptive analysis below composes independent
attempts with a classical verification after each measurement. Implementing the oracle and
connecting this analysis to `ClauseNetwork` counting are tracked in #12376.

The construction combines the existing open-network contraction semantics, exact cross
interpolation, and the search analysis of
[Boyer, Brassard, Høyer, Tapp][BoyerBrassardHoyerTapp1998].
The bridge is original here; it does not assert a new quantum search theorem.

## Main definitions

* `Cslib.Circuits.Frontier.OpenBitNetwork.boundaryMatrix`: the exterior tensor viewed as a matrix.
* `Cslib.Circuits.Frontier.OpenBitNetwork.crossOracle`: the division-free discrepancy predicate.
* `Cslib.Circuits.Frontier.OpenBitNetwork.crossPivotError`: failure probability of adaptive pivot
  discovery with verified retries.

## Main results

* `Cslib.Circuits.Frontier.OpenBitNetwork.cross_reconstruct_or_search`: exact contraction from
  selected marginals, or quantum discovery of a discrepancy certifying a larger rank.
* `Cslib.Circuits.Frontier.OpenBitNetwork.crossPivotError_le`: cumulative false-stop bound by the
  rank deficit for adaptive growth from any nonsingular minor.
-/

public section

namespace Cslib.Circuits.Frontier.OpenBitNetwork

open Finset Matrix
open Cslib.ForMathlib.Matrix (crossInterpolation crossInterpolation_eq_of_rank_le
  crossResidualNumerator crossResidualNumerator_ne_zero_iff rank_lt_of_ne_crossInterpolation
  sum_crossInterpolation)
open scoped BigOperators

variable {K I J V E : Type*} [Fintype I] [Fintype J] [Fintype V] [Fintype E] [DecidableEq E]

/-- The exterior tensor with the `I` bits indexing rows and the `J` bits indexing columns.
Internal wires are contracted before either boundary assignment is summed. -/
@[expose] noncomputable def boundaryMatrix [CommSemiring K]
    (N : OpenBitNetwork K (I ⊕ J) V E) : Matrix (I → Bool) (J → Bool) K :=
  fun x y => N.contraction (Sum.elim x y)

/-- Capping every exterior bit with the all-one table sums every entry of the boundary matrix.
This includes an empty row side or column side, each of which has one assignment. -/
theorem contraction_cap_eq_sum_boundaryMatrix [DecidableEq I] [DecidableEq J] [CommSemiring K]
    (N : OpenBitNetwork K (I ⊕ J) V E) :
    (N.cap (Equiv.emptySum Empty (I ⊕ J)) (fun _ _ => 1)).contraction Empty.elim =
      ∑ x, ∑ y, N.boundaryMatrix x y := by
  rw [contraction_cap]
  simp only [Finset.prod_const_one, one_mul]
  rw [← Fintype.sum_prod_type (f := fun p : (I → Bool) × (J → Bool) => N.boundaryMatrix p.1 p.2)]
  convert Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J Bool)
    (fun z => N.contraction ((Empty.elim ⊕ᵥ z) ∘ (Equiv.emptySum Empty (I ⊕ J)).symm))
    (fun p => N.boundaryMatrix p.1 p.2) fun z =>
      congrArg N.contraction (funext fun x => by cases x <;> rfl)

variable {k d : ℕ}

open scoped Classical in
/-- Mark a boundary pair when its bordered determinant is nonzero. With a nonsingular selected
minor, this is exactly disagreement with the cross interpolant. `index` specifies the query
register's numbering of boundary assignments. -/
@[expose] noncomputable def crossOracle [CommRing K] (N : OpenBitNetwork K (I ⊕ J) V E)
    (rows : Fin k → (I → Bool))
    (cols : Fin k → (J → Bool)) (index : Fin d ≃ (I → Bool) × (J → Bool)) : Fin d → Bool :=
  fun z => decide (crossResidualNumerator N.boundaryMatrix rows cols (index z).1 (index z).2 ≠ 0)

variable [Field K] (N : OpenBitNetwork K (I ⊕ J) V E)

/-- A nonsingular cross either reconstructs the capped contraction from selected marginals,
or a concrete `Nat.sqrt d`-query Grover stage finds a discrepancy with probability at least
`1/4`. The discrepancy also certifies that the boundary matrix has rank greater than `k`.
This is a single-stage query statement, counting calls to the residual phase oracle. -/
theorem cross_reconstruct_or_search [DecidableEq I] [DecidableEq J] (rows : Fin k → (I → Bool))
    (cols : Fin k → (J → Bool)) (index : Fin d ≃ (I → Bool) × (J → Bool))
    (hdet : (N.boundaryMatrix.submatrix rows cols).det ≠ 0) :
    (crossInterpolation N.boundaryMatrix rows cols = N.boundaryMatrix ∧
      (N.cap (Equiv.emptySum Empty (I ⊕ J)) (fun _ _ => 1)).contraction Empty.elim =
        (fun a => ∑ x, N.boundaryMatrix x (cols a)) ⬝ᵥ
          ((N.boundaryMatrix.submatrix rows cols)⁻¹ *ᵥ
            fun a => ∑ y, N.boundaryMatrix (rows a) y)) ∨
    (k < N.boundaryMatrix.rank ∧
      1 / 4 ≤ ∑ z with N.crossOracle rows cols index z = true,
        Quantum.regProb
          (Quantum.run (Quantum.randomGrover d (Nat.sqrt d + 1))
            (Quantum.randomGroverInit d (Nat.sqrt d + 1))
            (N.crossOracle rows cols index) (Nat.sqrt d)) z) := by
  by_cases h : crossInterpolation N.boundaryMatrix rows cols = N.boundaryMatrix
  · left
    refine ⟨h, ?_⟩
    calc
      (N.cap (Equiv.emptySum Empty (I ⊕ J)) (fun _ _ => 1)).contraction Empty.elim =
          ∑ x, ∑ y, N.boundaryMatrix x y := N.contraction_cap_eq_sum_boundaryMatrix
      _ = ∑ x, ∑ y, crossInterpolation N.boundaryMatrix rows cols x y :=
        congrArg (fun M : Matrix (I → Bool) (J → Bool) K => ∑ x, ∑ y, M x y) h.symm
      _ = _ := sum_crossInterpolation N.boundaryMatrix rows cols
  · right
    obtain ⟨x, hx⟩ := Function.ne_iff.mp h
    obtain ⟨y, hxy⟩ := Function.ne_iff.mp hx
    refine ⟨rank_lt_of_ne_crossInterpolation hdet (Ne.symm hxy), ?_⟩
    have hd : 0 < d := Nat.zero_lt_of_lt (index.symm (x, y)).isLt
    apply (Quantum.randomGrover_search hd).2.2
    refine ⟨index.symm (x, y), ?_⟩
    simp only [crossOracle, Equiv.apply_symm_apply, decide_eq_true_eq]
    exact (crossResidualNumerator_ne_zero_iff hdet x y).mpr (Ne.symm hxy)

open scoped Classical in
/-- Error probability for adaptive pivot discovery with independent trials. Each stage runs up to
`tries` fresh `randomGrover` attempts against `crossOracle` and classically verifies each measured
index. The first verified mark appends its row and column and advances to the next stage; a miss
retries with one fewer attempt. Stopping—after exhausting `tries` attempts or reaching zero
remaining stages—fails (`1`) when the cross does not reconstruct `N.boundaryMatrix` and succeeds
(`0`) when it does. -/
@[expose] noncomputable def crossPivotError
    (index : Fin d ≃ (I → Bool) × (J → Bool)) (tries : ℕ) :
    ℕ → {k : ℕ} → (Fin k → (I → Bool)) → (Fin k → (J → Bool)) → ℝ
  | 0, _, rows, cols =>
    if crossInterpolation N.boundaryMatrix rows cols = N.boundaryMatrix then 0 else 1
  | stages + 1, _, rows, cols =>
    let mark := N.crossOracle rows cols index
    let w := Quantum.regProb (Quantum.run (Quantum.randomGrover d (Nat.sqrt d + 1))
      (Quantum.randomGroverInit d (Nat.sqrt d + 1)) mark (Nat.sqrt d))
    let p := ∑ z with mark z = true, w z
    let c := ∑ z with mark z = true, w z * crossPivotError index tries stages
      (Fin.snoc rows (index z).1) (Fin.snoc cols (index z).2)
    (fun err => c + (1 - p) * err)^[tries]
      (if crossInterpolation N.boundaryMatrix rows cols = N.boundaryMatrix then 0 else 1)

private theorem cross_retry_error_le {p c b : ℝ} (tries : ℕ)
    (hp : 1 / 4 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ b) (hc : c ≤ p * b) :
    (fun err => c + (1 - p) * err)^[tries] 1 ≤ b + (3 / 4) ^ tries := by
  induction tries with
  | zero => simp [hb]
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp')
    have h' := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (3 / 4 : ℝ) ^ t)
    linarith

/-- Original adaptive error bound. From any nonsingular `k`-minor, if `stages` covers the rank
deficit `N.boundaryMatrix.rank - k`, the adaptive error is at most
`(N.boundaryMatrix.rank - k) * (3 / 4) ^ tries` because each verified pivot increases the
nonsingular minor's order by one and an exact cross admits no verified mark. In particular, with
any rank bound `r ≥ N.boundaryMatrix.rank`, taking `stages = r` from the empty minor and choosing
`r * (3 / 4) ^ tries ≤ δ` gives error at most `δ`. Each attempt uses `Nat.sqrt d` residual phase
queries and one classical verification; the final exact cross needs two marginals per selected
index, as in `cross_reconstruct_or_search`. -/
theorem crossPivotError_le
    (index : Fin d ≃ (I → Bool) × (J → Bool)) (tries stages : ℕ)
    (rows : Fin k → (I → Bool)) (cols : Fin k → (J → Bool))
    (hdet : (N.boundaryMatrix.submatrix rows cols).det ≠ 0)
    (hrank : N.boundaryMatrix.rank ≤ k + stages) :
    N.crossPivotError index tries stages rows cols ≤
      ((N.boundaryMatrix.rank - k : ℕ) : ℝ) * (3 / 4) ^ tries := by
  classical
  induction stages generalizing k with
  | zero =>
    rw [Nat.add_zero] at hrank
    simp only [crossPivotError, crossInterpolation_eq_of_rank_le hdet hrank, ↓reduceIte]
    positivity
  | succ s ih =>
    rw [crossPivotError]
    by_cases h : crossInterpolation N.boundaryMatrix rows cols = N.boundaryMatrix
    · have hfalse : ∀ z, N.crossOracle rows cols index z ≠ true := fun z hz =>
        (crossResidualNumerator_ne_zero_iff hdet _ _).mp (of_decide_eq_true hz)
          (congrFun (congrFun h.symm _) _)
      have hfilt : (Finset.univ.filter fun z => N.crossOracle rows cols index z = true) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun z _ => hfalse z
      have hid : (fun err : ℝ => 0 + (1 - 0) * err) = id := funext fun err => by simp
      simp only [h, ↓reduceIte, hfilt, Finset.sum_empty, hid, Function.iterate_id, id_eq]
      positivity
    · simp only [h, ↓reduceIte]
      have hp :=
        (N.cross_reconstruct_or_search rows cols index hdet).resolve_left fun h' => h h'.1
      have hd : 0 < d :=
        Nat.zero_lt_of_lt (index.symm (fun _ => false, fun _ => false)).isLt
      have hw : ∀ z, 0 ≤ Quantum.regProb (Quantum.run (Quantum.randomGrover d (Nat.sqrt d + 1))
          (Quantum.randomGroverInit d (Nat.sqrt d + 1))
          (N.crossOracle rows cols index) (Nat.sqrt d)) z :=
        fun _ => Quantum.measureProb_nonneg _ _
      have hsub : ((N.boundaryMatrix.rank - k : ℕ) : ℝ) * (3 / 4) ^ tries =
          ((N.boundaryMatrix.rank - (k + 1) : ℕ) : ℝ) * (3 / 4) ^ tries + (3 / 4) ^ tries := by
        have hk : N.boundaryMatrix.rank - k = N.boundaryMatrix.rank - (k + 1) + 1 := by
          have := hp.1
          omega
        rw [hk, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [hsub]
      refine cross_retry_error_le tries hp.2 ?_ (by positivity) ?_
      · refine le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hw z) ?_
        rw [Quantum.sum_regProb, Quantum.norm_run, (Quantum.randomGrover_search hd).1, one_pow]
      · rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (hw z)
        apply ih
        · rw [Matrix.det_snoc_eq_det_border]
          exact of_decide_eq_true (Finset.mem_filter.mp hz).2
        · omega

end Cslib.Circuits.Frontier.OpenBitNetwork
