/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.EpochCommit
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.MinorCompression
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.OnlineCompression
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Pivot
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGameModel
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.SupportRecovery
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Calibrated Subspace Decision Procedure and Presentation Kernel Bridge

This module formalizes conditional label-correctness steps adapted from §3.2 of
[OpenAI2026StronglyPolynomialLP] and the deterministic marked-coordinate subspace decision
procedure of Section 2.3, together with the complementary row-basis presentation bridge feeding
directly into `solveLP` (`SupportRecovery`). Full calibration (Theorem 3, p. 10 — which constructs
online rational basis answers for arbitrary real paired-slot row bases and precision, with common
epoch demands, reciprocal scaling, a restart bound, and a time guarantee) remains tracked in
#18393:

1. **Canonical minor keys and checked primal lookups** (`canonicalPrefixIndex`,
   `canonicalPrefixIndex_spec`, `prefixAssignment`, `dualPrefixAssignment`, `pairMinorLog`,
   `checkedPrimalMinor`): maps every unordered prefix-minor pivot key to its canonical sorted
   `NonzeroPairMinor D E` entry without altering determinant magnitudes.
2. **Circuit/pivot registration and rational Gram projector query** (`minorCircuitFamily`,
   `registered_primal_circuit`, `registered_dual_circuit`,
   `PivotSystemSpec.exactPivotFrameRow_registered`, `computeGramProjector`, `geometricMinorLabel`,
   `MinorQuery.rekey`, `geometricLabel`): registers primal/dual circuits and rounded pivot frames
   against one global minor assignment and executes `fwLabel (1 - computeGramProjector tables) i`
   in at most `r * n` minor queries.
3. **Conditional label-correctness steps (adapted from §3.2) and complementary subspace
   alternative** (`ValidNearLabel`, `circuitInstance`, `complementary_rowSpan`,
   `rational_row_witness_iff_real`, `exists_winning_circuit_side`,
   `geometricLabel_correct_assignment`, `geometricLabel_correct`): assuming a global
   `FourLogAccuracy` assignment (and a compatible completed transcript for the latter),
   `geometricLabel` certifies one marked coordinate over complementary rational subspaces.
4. **Restartable generator service and dimension-only clocks** (`priceToMinor`, `atGenerators`,
   `generatorService`, `generatorService_recovers`, `priceLogMinorCalls`, `minorRestartBudget`,
   `minorCostMagnitude`, `subspaceQueryClock`, `subspaceMinorCallsPolynomial`,
   `AdmissibleMinorAssignment`, `SubspaceRequestCorrect`, `subspaceDecisionRun`,
   `subspaceDecision`, `subspaceDecision_correct`, `subspaceDecisionRun_minorCalls`): reduces
   marked-coordinate rational subspace decision to an online minor compressor and an extremal-price
   sign learner with dimension-polynomial minor-call complexity.
5. **Presentation kernel bridge** (`gramSolutions`, `kernelMatrix`, `Presentation.generatorMatrix`,
   `Presentation.basisRows`, `Presentation.dualGeneratorMatrix`,
   `Presentation.complementary_basis_spec`): converts any `Presentation K n` into orthogonal
   full-row-rank complementary bases `(D, E)` with `r + s = n` and
   `span K (Set.range D.row) = u.denote`.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.canonicalPrefixIndex`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.prefixAssignment`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.dualPrefixAssignment`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pairMinorLog`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.checkedPrimalMinor`: canonical minor
  indexing and totalized prefix assignments.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.computeGramProjector`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.geometricMinorLabel`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.geometricLabel`: executable rational
  Gram-projector label query on canonical nonzero minors.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.ValidNearLabel`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.circuitInstance`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.generatorService`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.subspaceDecisionRun`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.subspaceDecision`: restartable subspace
  decision procedure and dimension-only query clocks.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.kernelMatrix`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Presentation.generatorMatrix`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Presentation.basisRows`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Presentation.dualGeneratorMatrix`:
  exact complementary basis extraction from subspace presentations.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.canonicalPrefixIndex_spec`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.computeGramProjector_eq`:
  magnitude preservation under column sorting and exactness of rational Gram-projector computation.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.geometricLabel_correct_assignment`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.geometricLabel_correct`:
  conditional label-correctness steps adapted from §3.2 (assuming a global `FourLogAccuracy`
  assignment, and a compatible completed transcript for the latter, certifying one marked
  coordinate over complementary rational subspaces; full Theorem 3 calibration, p. 10, remains
  tracked in #18393).
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_winning_circuit_side`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.generatorService_recovers`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.subspaceDecisionRun_spec`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.subspaceDecision_correct`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.subspaceDecisionRun_minorCalls`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.subspaceMinorCalls_bound`: soundness and
  strongly polynomial minor-call bound for calibrated subspace decision.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Presentation.complementary_basis_spec`:
  exact complementary row bases for any `Presentation K n`.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  §3.2 (conditional label-correctness steps; full Theorem 3 calibration, p. 10, tracked in #18393)
  and Section 2.3
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Geometry.{MinorKeys,CanonicalMinorQuery}`,
  `OAI.Optimization.LinearProgramming.Geometry.{RegisteredCircuits,RegisteredPivot,GramAlgorithm}`,
  `OAI.Optimization.LinearProgramming.Geometry.{Query,QueryKeys,Hidden,RationalSubspace}`,
  `OAI.Optimization.LinearProgramming.Geometry.{WinningAssignment,LabelTheorem,OracleSimulation}`,
  `OAI.Optimization.LinearProgramming.Geometry.{GeneratorService,DimensionBounds,SubspaceDecision}`,
  and `OAI.Optimization.LinearProgramming.Recovery.Kernel`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Finset Matrix Module Submodule SignType Cslib.LinearAlgebra.CircuitImbalance
open scoped BigOperators Matrix

section CanonicalMinorKeys

variable {k r s n : ℕ}

/-- Map a prefix key `(k, S)` with `k ≤ r` and `S.card = k` to its sorted `SquareMinorIndex`. -/
@[expose] def canonicalPrefixIndex (r : ℕ) (key : PivotKey n) : Option (SquareMinorIndex r n) :=
  if h : key.1 ≤ r ∧ key.2.card = key.1 then
    let hn : key.1 ≤ n := by simpa only [← h.2, Fintype.card_fin] using key.2.card_le_univ
    some ⟨⟨key.1, Nat.lt_succ_of_le hn⟩, Fin.castLEOrderEmb h.1, key.2.orderEmbOfFin h.2⟩
  else none

/-- Reordering an injective column tuple into sorted order preserves `|det|`. -/
theorem abs_det_sorted_columns {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix (Fin k) (Fin n) K) (col : Fin k → Fin n) (S : Finset (Fin n))
    (hS : ∀ i, col i ∈ S) (hcard : S.card = k) (hc : Function.Injective col) :
    |(A.submatrix id col).det| = |(A.submatrix id (S.orderEmbOfFin hcard)).det| := by
  let order := S.orderIsoOfFin hcard
  let p (i : Fin k) : Fin k := order.symm ⟨col i, hS i⟩
  have hp (i) : S.orderEmbOfFin hcard (p i) = col i := by
    change (order (order.symm ⟨col i, hS i⟩)).val = _
    simp
  have hinj : Function.Injective p :=
    fun i j hij => hc ((hp i).symm.trans ((congrArg _ hij).trans (hp j)))
  let e := Equiv.ofBijective p hinj.bijective_of_finite
  let M := A.submatrix id (S.orderEmbOfFin hcard)
  have hperm : A.submatrix id col = M.submatrix id e := by
    ext i j
    change A i (col j) = A i (S.orderEmbOfFin hcard (p j))
    rw [hp]
  rw [hperm, Matrix.det_permute', abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs <;> simp [hs, M]

/-- Image of `Fin.lastCases j J` equals `insert j (univ.image J)`. -/
theorem image_lastCases (J : Fin k → Fin n) (j : Fin n) :
    univ.image (Fin.lastCases j J) = insert j (univ.image J) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · left; simp
    · right; exact ⟨i, by simp⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.last k, by simp⟩
    · exact ⟨i.castSucc, by simp⟩

/-- Every nonzero bordered minor `circuitMinor` corresponds to an admissible sorted
`SquareMinorIndex` of equal absolute determinant. -/
theorem canonicalPrefixIndex_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix (Fin r) (Fin n) K) (hr : k + 1 ≤ r) (J : Fin k → Fin n) (j : Fin n)
    (hnz : circuitMinor (A.submatrix (Fin.castLE hr) id) J j ≠ 0) :
    ∃ u : SquareMinorIndex r n,
      canonicalPrefixIndex r (pivotKey J j) = some u ∧
      let ⟨_, rows, cols⟩ := u
      |(A.submatrix rows cols).det| = |circuitMinor (A.submatrix (Fin.castLE hr) id) J j| := by
  let col : Fin (k + 1) → Fin n := Fin.lastCases j J
  let S := insert j (univ.image J)
  have hinj : Function.Injective col := by
    intro x y he
    by_contra hxy
    apply hnz
    exact Matrix.det_zero_of_column_eq hxy fun i => congrArg (fun z => A (Fin.castLE hr i) z) he
  have hcard : S.card = k + 1 := by
    rw [show S = univ.image col from (image_lastCases J j).symm]
    simpa using Finset.card_image_of_injective univ hinj
  have hmem (i) : col i ∈ S := by
    rw [show S = univ.image col from (image_lastCases J j).symm]
    exact mem_image_of_mem _ (mem_univ i)
  have hn : k + 1 ≤ n := by
    have := S.card_le_univ
    simpa [hcard] using this
  let u : SquareMinorIndex r n :=
    ⟨⟨k + 1, Nat.lt_succ_of_le hn⟩, Fin.castLEOrderEmb hr, S.orderEmbOfFin hcard⟩
  refine ⟨u, ?_, ?_⟩
  · simp [canonicalPrefixIndex, pivotKey, hr,
      show (insert j (univ.image J)).card = k + 1 from hcard, u, S]
  · exact (abs_det_sorted_columns (A.submatrix (Fin.castLE hr) id) col S hmem hcard hinj).symm

/-- Totalized primal prefix lookup induced by a global minor assignment `f`. -/
@[expose] noncomputable def prefixAssignment (D : Matrix (Fin r) (Fin n) ℚ)
    (E : Matrix (Fin s) (Fin n) ℚ) (f : NonzeroPairMinor D E → ℚ) (key : PivotKey n) : ℚ :=
  open Classical in
  match canonicalPrefixIndex r key with
  | none => 0
  | some u => if h : pairMinorValue D E (.inl u) ≠ 0 then f ⟨.inl u, h⟩ else 0

/-- Totalized dual prefix lookup induced by a global minor assignment `f`. -/
@[expose] noncomputable def dualPrefixAssignment (D : Matrix (Fin r) (Fin n) ℚ)
    (E : Matrix (Fin s) (Fin n) ℚ) (f : NonzeroPairMinor D E → ℚ) (key : PivotKey n) : ℚ :=
  open Classical in
  match canonicalPrefixIndex s key with
  | none => 0
  | some u => if h : pairMinorValue D E (.inr u) ≠ 0 then f ⟨.inr u, h⟩ else 0

/-- True base-2 logarithm of the absolute determinant of a canonical nonzero pair minor. -/
@[expose] noncomputable def pairMinorLog (D : Matrix (Fin r) (Fin n) ℚ)
    (E : Matrix (Fin s) (Fin n) ℚ) (u : NonzeroPairMinor D E) : ℝ :=
  Real.logb 2 |((pairMinorValue D E u.val : ℚ) : ℝ)|

/-- Every nonzero primal bordered minor matches `prefixAssignment` and `pairMinorLog`. -/
theorem prefixAssignment_matches (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (f : NonzeroPairMinor D E → ℚ) (hr : k + 1 ≤ r) (J : Fin k → Fin n) (j : Fin n)
    (hnz : circuitMinor (D.submatrix (Fin.castLE hr) id) J j ≠ 0) :
    ∃ u, f u = prefixAssignment D E f (pivotKey J j) ∧
      pairMinorLog D E u =
        Real.logb 2 |((circuitMinor (D.submatrix (Fin.castLE hr) id) J j : ℚ) : ℝ)| := by
  obtain ⟨a, ha, he⟩ := canonicalPrefixIndex_spec D hr J j hnz
  have hval : pairMinorValue D E (.inl a) ≠ 0 := by
    intro hz; change (D.submatrix a.2.1 a.2.2).det = 0 at hz
    exact hnz (abs_eq_zero.mp (he.symm.trans (by rw [hz, abs_zero])))
  refine ⟨⟨.inl a, hval⟩, ?_, ?_⟩
  · simp [prefixAssignment, ha, hval]
  · unfold pairMinorLog
    apply congrArg (Real.logb 2)
    exact_mod_cast he

/-- Every nonzero dual bordered minor matches `dualPrefixAssignment` and `pairMinorLog`. -/
theorem dualPrefixAssignment_matches (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (f : NonzeroPairMinor D E → ℚ) (hr : k + 1 ≤ s) (J : Fin k → Fin n) (j : Fin n)
    (hnz : circuitMinor (E.submatrix (Fin.castLE hr) id) J j ≠ 0) :
    ∃ u, f u = dualPrefixAssignment D E f (pivotKey J j) ∧
      pairMinorLog D E u =
        Real.logb 2 |((circuitMinor (E.submatrix (Fin.castLE hr) id) J j : ℚ) : ℝ)| := by
  obtain ⟨a, ha, he⟩ := canonicalPrefixIndex_spec E hr J j hnz
  have hval : pairMinorValue D E (.inr a) ≠ 0 := by
    intro hz; change (E.submatrix a.2.1 a.2.2).det = 0 at hz
    exact hnz (abs_eq_zero.mp (he.symm.trans (by rw [hz, abs_zero])))
  refine ⟨⟨.inr a, hval⟩, ?_, ?_⟩
  · simp [dualPrefixAssignment, ha, hval]
  · unfold pairMinorLog
    apply congrArg (Real.logb 2)
    exact_mod_cast he

/-- Computable decoder verifying nonzeroness of a primal minor via `Elimination.determinant`. -/
@[expose] def checkedPrimalMinor (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (key : PivotKey n) : Option (NonzeroPairMinor D E) :=
  match canonicalPrefixIndex r key with
  | none => none
  | some ⟨k, rows, cols⟩ =>
    if hn : Elimination.determinant (D.submatrix rows cols) = 0 then none
    else some ⟨.inl ⟨k, rows, cols⟩, by
      change (D.submatrix rows cols).det ≠ 0
      simpa only [Elimination.determinant_eq] using hn⟩

/-- Evaluating `f` through `checkedPrimalMinor` agrees identically with `prefixAssignment`. -/
theorem checkedPrimalMinor_value (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (f : NonzeroPairMinor D E → ℚ) (key : PivotKey n) :
    (checkedPrimalMinor D E key).elim 0 f = prefixAssignment D E f key := by
  classical
  unfold checkedPrimalMinor prefixAssignment
  cases hk : canonicalPrefixIndex r key with
  | none => rfl
  | some u =>
    simp only [Elimination.determinant_eq, pairMinorValue]
    split
    · rename_i h; simp [h]
    · rename_i h; simp [h]; rfl

end CanonicalMinorKeys

section RegisteredCircuitsAndQueries

variable {a n r s : ℕ} {κ : Type*}

/-- Compressed nonnegative full-height circuit family indexed by unordered prefix keys. -/
@[expose] noncomputable def minorCircuitFamily (A : Matrix (Fin r) (Fin n) ℚ)
    (keyLog : PivotKey n → ℚ) : Finset (Fin n → ℝ) :=
  fullCircuitFamily r (A.map (Rat.castHom ℝ)) fun J j => (keyLog (pivotKey J j) : ℝ)

private theorem abs_signedCircuit_real {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin n) ℚ)
    (code : (Fin k → Fin n) × Bool) (j : Fin n) :
    |signedCircuit (A.map (Rat.castHom ℝ)) code j| = |((circuitMinor A code.1 j : ℚ) : ℝ)| := by
  have hmap : circuitMinor (A.map (Rat.castHom ℝ)) code.1 j =
      ((circuitMinor A code.1 j : ℚ) : ℝ) := ((Rat.castHom ℝ).map_det _).symm
  unfold signedCircuit
  split
  · simpa only [Pi.neg_apply, abs_neg] using congrArg abs hmap
  · exact congrArg abs hmap

private theorem registeredCircuit_of_matching (A : Matrix (Fin r) (Fin n) ℚ)
    (keyLog : PivotKey n → ℚ) (ell : κ → ℝ) (f : κ → ℚ)
    (matching : ∀ {k : ℕ} (hk : k + 1 ≤ r) (J : Fin k → Fin n) (j : Fin n),
      circuitMinor (A.submatrix (Fin.castLE hk) id) J j ≠ 0 →
      ∃ u, f u = keyLog (pivotKey J j) ∧
        ell u = Real.logb 2 |((circuitMinor (A.submatrix (Fin.castLE hk) id) J j : ℚ) : ℝ)|)
    (t : Fin n → ℝ) {c : Fin n → ℝ} (hc : c ∈ minorCircuitFamily A keyLog) :
    RegisteredVector (span ℝ (Set.range (A.map (Rat.castHom ℝ)).row)) ell (fun u => (f u : ℝ))
      t (priceNormalize t c) := by
  cases r with
  | zero => simp [minorCircuitFamily, fullCircuitFamily] at hc
  | succ k =>
    let L (J : Fin k → Fin n) (j : Fin n) : ℝ := keyLog (pivotKey J j)
    change c ∈ compressedCircuitFamily (A.map (Rat.castHom ℝ)) L at hc
    obtain ⟨code, _, rfl⟩ :=
      (mem_compressedCircuitFamily (D := A.map (Rat.castHom ℝ)) (f := L)).mp hc
    let raw := signedCircuit (A.map (Rat.castHom ℝ)) code
    refine ⟨raw, (fun j => (keyLog (pivotKey code.1 j) : ℝ)), 1, ?_, by norm_num, ?_, ?_⟩
    · unfold raw signedCircuit
      split
      · exact Submodule.neg_mem _ (circuitMinor_mem_rowSpan _ _)
      · exact circuitMinor_mem_rowSpan _ _
    · intro j hj
      have ha := abs_signedCircuit_real A code j
      have hnz : circuitMinor A code.1 j ≠ 0 := by
        intro h0
        exact hj (abs_eq_zero.mp (ha.trans (by simp [h0])))
      have hid : A.submatrix (Fin.castLE (show k + 1 ≤ k + 1 from le_rfl)) id = A := rfl
      obtain ⟨u, hfu, heu⟩ :=
        matching (show k + 1 ≤ k + 1 from le_rfl) code.1 j (by simpa only [hid] using hnz)
      refine ⟨u, congrArg (fun z : ℚ => (z : ℝ)) hfu, ?_⟩
      rw [hid] at heu
      exact heu.trans (congrArg (Real.logb 2) ha.symm)
    · simpa only [one_mul] using priceNormalize_normalizedMinorRow raw _ t

/-- Registration of all compressed primal circuit representatives against `pairMinorLog D E`. -/
theorem registered_primal_circuit (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (f : NonzeroPairMinor D E → ℚ) (t : Fin n → ℝ) {c : Fin n → ℝ}
    (hc : c ∈ minorCircuitFamily D (prefixAssignment D E f)) :
    RegisteredVector (span ℝ (Set.range (D.map (Rat.castHom ℝ)).row))
      (pairMinorLog D E) (fun u => (f u : ℝ)) t (priceNormalize t c) :=
  registeredCircuit_of_matching D _ _ f (fun hk J j => prefixAssignment_matches D E f hk J j) t hc

/-- Registration of all compressed dual circuit representatives against `pairMinorLog D E`. -/
theorem registered_dual_circuit (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (f : NonzeroPairMinor D E → ℚ) (t : Fin n → ℝ) {c : Fin n → ℝ}
    (hc : c ∈ minorCircuitFamily E (dualPrefixAssignment D E f)) :
    RegisteredVector (span ℝ (Set.range (E.map (Rat.castHom ℝ)).row))
      (pairMinorLog D E) (fun u => (f u : ℝ)) t (priceNormalize t c) :=
  registeredCircuit_of_matching E _ _ f
    (fun hk J j => dualPrefixAssignment_matches D E f hk J j) t hc

/-- Every member of `minorCircuitFamily` lies in the nonnegative unit cube `[0, 1] ^ n`. -/
theorem minorCircuitFamily_unitCube (A : Matrix (Fin r) (Fin n) ℚ) (keyLog : PivotKey n → ℚ)
    {c : Fin n → ℝ} (hc : c ∈ minorCircuitFamily A keyLog) (i : Fin n) : 0 ≤ c i ∧ c i ≤ 1 := by
  cases r with
  | zero => simp [minorCircuitFamily, fullCircuitFamily] at hc
  | succ k =>
    let L (J : Fin k → Fin n) (j : Fin n) : ℝ := keyLog (pivotKey J j)
    change c ∈ compressedCircuitFamily (A.map (Rat.castHom ℝ)) L at hc
    exact compressedCircuitFamily_unitCube (D := A.map (Rat.castHom ℝ)) (f := L) hc i

private theorem register_pivot_extension {D : Matrix (Fin r) (Fin n) ℚ} {price : Fin n → ℚ}
    {localLogs : PivotKey n → ℚ} {ha : a ≤ r} {rows : Fin a → PivotRow n}
    (cert : PivotSystemSpec D price localLogs ha rows) (ell g : κ → ℝ) (v : Fin a)
    (matchLog : ∀ j, (rows v).raw j ≠ 0 →
      ∃ u, g u = localLogs (pivotKey (earlierPivots rows v) j) ∧
        ell u = Real.logb 2 |((rows v).raw j : ℝ)|) :
    RegisteredVector (span ℝ (Set.range (D.map (Rat.castHom ℝ)).row)) ell g
      (fun j => (price j : ℝ)) (exactPivotFrameRow rows price localLogs v) := by
  let σ := sign (((rows v).raw (rows v).pivot : ℚ) : ℝ)
  have hσ : |(σ : ℝ)| ≤ 1 := by cases σ <;> norm_num [SignType.cast]
  exact ⟨fun j => ((rows v).raw j : ℝ),
    fun j => (localLogs (pivotKey (earlierPivots rows v) j) : ℝ), (σ : ℝ),
    cert.raw_mem_realRowSpan v, hσ, fun j hj => matchLog j (fun hz => hj (by simp [hz])), rfl⟩

/-- Registration of every primal exact oriented pivot-frame row against `pairMinorLog D E`. -/
theorem PivotSystemSpec.exactPivotFrameRow_registered {D : Matrix (Fin r) (Fin n) ℚ}
    {E : Matrix (Fin s) (Fin n) ℚ} {price : Fin n → ℚ} {f : NonzeroPairMinor D E → ℚ}
    {ha : a ≤ r} {rows : Fin a → PivotRow n}
    (cert : PivotSystemSpec D price (prefixAssignment D E f) ha rows) (v : Fin a) :
    RegisteredVector (span ℝ (Set.range (D.map (Rat.castHom ℝ)).row))
      (pairMinorLog D E) (fun u => (f u : ℝ)) (fun j => (price j : ℝ))
      (exactPivotFrameRow rows price (prefixAssignment D E f) v) := by
  apply register_pivot_extension cert
  intro j hj
  rw [(cert.stage v).minors] at hj ⊢
  obtain ⟨u, hu, hlog⟩ :=
    prefixAssignment_matches D E f (Nat.le_trans v.isLt ha) (earlierPivots rows v) j hj
  exact ⟨u, congrArg ((↑) : ℚ → ℝ) hu, hlog⟩

/-- Registration of every dual exact oriented pivot-frame row against `pairMinorLog D E`. -/
theorem PivotSystemSpec.exactPivotFrameRow_dualRegistered {D : Matrix (Fin r) (Fin n) ℚ}
    {E : Matrix (Fin s) (Fin n) ℚ} {price : Fin n → ℚ} {f : NonzeroPairMinor D E → ℚ}
    {ha : a ≤ s} {rows : Fin a → PivotRow n}
    (cert : PivotSystemSpec E price (dualPrefixAssignment D E f) ha rows) (v : Fin a) :
    RegisteredVector (span ℝ (Set.range (E.map (Rat.castHom ℝ)).row))
      (pairMinorLog D E) (fun u => (f u : ℝ)) (fun j => (price j : ℝ))
      (exactPivotFrameRow rows price (dualPrefixAssignment D E f) v) := by
  apply register_pivot_extension cert
  intro j hj
  rw [(cert.stage v).minors] at hj ⊢
  obtain ⟨u, hu, hlog⟩ :=
    dualPrefixAssignment_matches D E f (Nat.le_trans v.isLt ha) (earlierPivots rows v) j hj
  exact ⟨u, congrArg ((↑) : ℚ → ℝ) hu, hlog⟩

/-- Materialize a rectangular matrix in nested vectors before reuse. -/
@[expose] def tabulateRect {K : Type*} (A : Matrix (Fin r) (Fin n) K) : Matrix (Fin r) (Fin n) K :=
  let table := Vector.ofFn fun i => Vector.ofFn fun j => A i j
  fun i j => (table.get i).get j

@[simp, scoped grind =]
theorem tabulateRect_eq {K : Type*} (A : Matrix (Fin r) (Fin n) K) : tabulateRect A = A := by
  ext i j
  change ((Vector.ofFn (fun a : Fin r => Vector.ofFn (fun b : Fin n => A a b))).get i).get j =
    A i j
  have row : (Vector.ofFn (fun a : Fin r => Vector.ofFn (fun b : Fin n => A a b))).get i =
      Vector.ofFn (fun b : Fin n => A i b) :=
    Vector.getElem_ofFn (f := fun a : Fin r => Vector.ofFn (fun b : Fin n => A a b)) i.isLt
  rw [row]
  exact Vector.getElem_ofFn (f := fun b : Fin n => A i b) j.isLt

/-- Exact rational Gram inverse via division-free Bird determinants and one reciprocal. -/
@[expose] def gramInverse {K : Type*} [Field K] [DecidableEq K] (G : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin r) (Fin r) K :=
  let d := Elimination.determinant G
  if d = 0 then 0 else
    let inv := d⁻¹
    tabulateRect fun i j => inv * Elimination.determinant (G.updateRow j (Pi.single i 1))

@[simp, scoped grind =]
theorem gramInverse_eq {K : Type*} [Field K] [DecidableEq K] (G : Matrix (Fin r) (Fin r) K) :
    gramInverse G = G⁻¹ := by
  classical
  by_cases h : G.det = 0
  · simp [gramInverse, h, Matrix.nonsing_inv_apply_not_isUnit G (by simp [h])]
  · ext i j
    simp only [gramInverse, Elimination.determinant_eq, h, ↓reduceIte, Matrix.inv_def,
      Ring.inverse_eq_inv, Matrix.adjugate_apply, Matrix.smul_apply, smul_eq_mul]
    exact congrFun (congrFun (tabulateRect_eq _) i) j

/-- Computable rational row-space Gram projector `Dᵀ (D Dᵀ)⁻¹ D`. -/
@[expose] def computeGramProjector {K : Type*} [Field K] [DecidableEq K]
    (D : Matrix (Fin r) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  let d := tabulateRect D
  let g := tabulateRect (d * dᵀ)
  let inv := gramInverse g
  let left := tabulateRect (dᵀ * inv)
  tabulateRect (left * d)

@[simp, scoped grind =]
theorem computeGramProjector_eq {K : Type*} [Field K] [DecidableEq K]
    (D : Matrix (Fin r) (Fin n) K) : computeGramProjector D = rowGramProjector D := by
  simp [computeGramProjector, rowGramProjector]

/-- Concrete designated-coordinate minor-query program computing `fwLabel (1 - P) i`. -/
@[expose] def geometricMinorLabel (D : Matrix (Fin r) (Fin n) ℚ) (t : Fin n → ℚ) (i : Fin n) :
    MinorQuery (PivotKey n) Bool :=
  (pivotPrefix D t r le_rfl).bind fun
    | none => .done false
    | some rows =>
      let tables := roundedPivotMatrix rows t (geoCutoff n)
      let P := computeGramProjector tables
      .done (fwLabel (1 - P) i)

/-- `geometricMinorLabel` issues at most `r * n` minor queries. -/
theorem geometricMinorLabel_bounded (D : Matrix (Fin r) (Fin n) ℚ)
    (t : Fin n → ℚ) (i : Fin n) : (geometricMinorLabel D t i).Bounded (r * n) := by
  unfold geometricMinorLabel
  apply MinorQuery.bounded_mono (MinorQuery.bounded_bind _ _ (pivotPrefix_bounded ..) (m := 0) ?_)
    (by omega)
  rintro (_ | rows) <;> exact True.intro

/-- Evaluation of `geometricMinorLabel` under any full prefix assignment on independent rows. -/
theorem geometricMinorLabel_eval (D : Matrix (Fin r) (Fin n) ℚ)
    (hD : LinearIndependent ℚ D.row) (f : PivotKey n → ℚ) (t : Fin n → ℚ) (i : Fin n) :
    ∃ rows : Fin r → PivotRow n, PivotSystemSpec D t f le_rfl rows ∧
      MinorQuery.eval f (geometricMinorLabel D t i) =
        fwLabel (1 - rowGramProjector (roundedPivotMatrix rows t (geoCutoff n))) i := by
  obtain ⟨rows, he, hs⟩ := pivotPrefix_eval D t f r le_rfl hD
  refine ⟨rows, hs, ?_⟩
  simp only [geometricMinorLabel, MinorQuery.eval_bind, he, MinorQuery.eval,
    computeGramProjector_eq]

/-- Reindex a `MinorQuery` through a partial decoder `index : κ → Option ι`, assigning `0`
directly when `index k = none`. -/
@[expose] def MinorQuery.rekey {κ ι α : Type*} (index : κ → Option ι) :
    MinorQuery κ α → MinorQuery ι α
  | .done a => .done a
  | .query k next =>
    match index k with
    | none => rekey index (next 0)
    | some u => .query u fun q => rekey index (next q)

/-- Evaluation of `MinorQuery.rekey`. -/
theorem MinorQuery.eval_rekey {κ ι α : Type*} (index : κ → Option ι) (f : ι → ℚ)
    (p : MinorQuery κ α) : eval f (rekey index p) = eval (fun k => (index k).elim 0 f) p := by
  induction p with
  | done => rfl
  | query k next ih =>
    cases hk : index k with
    | none => simpa only [rekey, hk, eval, Option.elim_none] using ih 0
    | some u => simpa only [rekey, hk, eval, Option.elim_some] using ih (f u)

/-- `MinorQuery.rekey` preserves query-count bounds. -/
theorem MinorQuery.bounded_rekey {κ ι α : Type*} (index : κ → Option ι) (p : MinorQuery κ α)
    {b : ℕ} (h : Bounded p b) : Bounded (rekey index p) b := by
  induction b generalizing p with
  | zero => cases p <;> simp_all [Bounded, rekey]
  | succ b ih =>
    cases p with
    | done => exact True.intro
    | query k next =>
      cases hk : index k with
      | none =>
        simp only [rekey, hk]
        exact bounded_mono (ih _ (h 0)) (by omega)
      | some u =>
        simp only [rekey, hk, Bounded]
        exact fun q => ih _ (h q)

/-- Conditional designated-query label algorithm adapted from §3.2 of
[OpenAI2026StronglyPolynomialLP], routed to canonical nonzero pair minors. -/
@[expose] def geometricLabel (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (t : Fin n → ℚ) (i : Fin n) : MinorQuery (NonzeroPairMinor D E) Bool :=
  MinorQuery.rekey (checkedPrimalMinor D E) (geometricMinorLabel D t i)

/-- `geometricLabel` evaluates identically to `geometricMinorLabel` under `prefixAssignment`. -/
theorem geometricLabel_eval (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (f : NonzeroPairMinor D E → ℚ) (t : Fin n → ℚ) (i : Fin n) :
    MinorQuery.eval f (geometricLabel D E t i) =
      MinorQuery.eval (prefixAssignment D E f) (geometricMinorLabel D t i) := by
  simp only [geometricLabel, MinorQuery.eval_rekey, checkedPrimalMinor_value]

/-- `geometricLabel` makes at most `r * n` canonical nonzero minor queries. -/
theorem geometricLabel_bounded (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (t : Fin n → ℚ) (i : Fin n) : (geometricLabel D E t i).Bounded (r * n) :=
  MinorQuery.bounded_rekey _ _ (geometricMinorLabel_bounded ..)

/-- Run-length bound `log.length + restartCost out ≤ r * n` for `geometricLabel`. -/
theorem geometricLabel_run_length (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (t : Fin n → ℚ) (i : Fin n) {log out}
    (hrun : MinorQuery.Run (geometricLabel D E t i) log out) :
    log.length + MinorQuery.restartCost out ≤ r * n :=
  hrun.call_bound (geometricLabel_bounded ..)

end RegisteredCircuitsAndQueries

section HiddenCostsAndLabelTheorem

variable {N n r s k : ℕ}

/-- Complementary circuit envelopes partition the coordinates into active primal vs active dual. -/
theorem fullCircuitEnvelope_alternative (D : Matrix (Fin r) (Fin N) ℝ)
    (E : Matrix (Fin s) (Fin N) ℝ) (hD : LinearIndependent ℝ D.row)
    (hE : LinearIndependent ℝ E.row)
    (hcomp : span ℝ (Set.range E.row) = dotOrthogonal (span ℝ (Set.range D.row)))
    (f : (Fin (r - 1) → Fin N) → Fin N → ℝ) (g : (Fin (s - 1) → Fin N) → Fin N → ℝ) (i : Fin N) :
    (0 < circuitEnvelope (fullCircuitFamily r D f) i) ↔
      ¬ (0 < circuitEnvelope (fullCircuitFamily s E g) i) := by
  rw [fullCircuitEnvelope_pos_iff D hD, fullCircuitEnvelope_pos_iff E hE, hcomp]
  exact subspace_coordinate_alternative _ i

/-- Near-extremal label soundness predicate for one compressed circuit family `C`. -/
@[expose] def ValidNearLabel (C : Finset (Fin N → ℝ)) (flag : Bool)
    (q : PriceGame.Query N) (b : Bool) : Prop :=
  0 < circuitEnvelope C q.index →
    (∀ j, 0 < circuitEnvelope C j →
      circuitCost C q.index + (if flag then (q.prices q.index : ℝ) else -(q.prices q.index : ℝ)) ≤
        circuitCost C j + (if flag then (q.prices j : ℝ) else -(q.prices j : ℝ)) + 2) →
    b = flag

/-- Real-cost extremal-price game `PriceGame.Instance` induced by a compressed circuit family. -/
@[expose] noncomputable def circuitInstance {R : ℕ} (C : Finset (Fin N → ℝ)) (flag : Bool)
    (anchor : Fin N) (ha : 0 < circuitEnvelope C anchor)
    (bound : ∀ i, 0 < circuitEnvelope C i → circuitCost C i ∈ Set.Icc 0 (R : ℝ)) :
    PriceGame.Instance N anchor :=
  PriceGame.unitInstance flag (Finset.univ.filter fun i => 0 < circuitEnvelope C i)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) (circuitCost C) R
    (fun i hi => (bound i (Finset.mem_filter.mp hi).2).1)
    (fun i hi => (bound i (Finset.mem_filter.mp hi).2).2)

@[simp]
theorem circuitInstance_range {R : ℕ} (C : Finset (Fin N → ℝ)) (flag : Bool) (anchor : Fin N)
    (ha : 0 < circuitEnvelope C anchor)
    (bound : ∀ i, 0 < circuitEnvelope C i → circuitCost C i ∈ Set.Icc 0 (R : ℝ)) (hR : 1 ≤ R) :
    (circuitInstance C flag anchor ha bound).range = R :=
  PriceGame.unitInstance_range _ _ _ _ _ hR _ _

/-- `ValidNearLabel` discharges the `PriceGame.nearTwo` contract on `circuitInstance`. -/
theorem validNearLabel_on_instance {R : ℕ} (C : Finset (Fin N → ℝ)) (flag : Bool) (anchor : Fin N)
    (ha : 0 < circuitEnvelope C anchor)
    (bound : ∀ i, 0 < circuitEnvelope C i → circuitCost C i ∈ Set.Icc 0 (R : ℝ))
    (q : PriceGame.Query N) {b : Bool} (hv : ValidNearLabel C flag q b)
    (hn : PriceGame.nearTwo (circuitInstance C flag anchor ha bound) q) : b = flag :=
  hv (Finset.mem_filter.mp hn.1).2
    fun j hj => hn.2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- `dotOrthogonal` of a matrix row span equals the right kernel `ker D.mulVecLin`. -/
theorem rowSpan_dotOrthogonal_eq_ker {K : Type*} [Field K] (D : Matrix (Fin r) (Fin n) K) :
    dotOrthogonal (span K (Set.range D.row)) = LinearMap.ker D.mulVecLin := by
  ext y
  constructor
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    change D.row i ⬝ᵥ y = 0
    rw [dotProduct_comm]
    exact h _ (subset_span ⟨i, rfl⟩)
  · intro h x hx
    rw [← range_vecMulLinear] at hx
    obtain ⟨u, rfl⟩ := hx
    change y ⬝ᵥ (u ᵥ* D) = 0
    have hz : D *ᵥ y = 0 := LinearMap.mem_ker.mp h
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, hz, dotProduct_zero]

/-- Orthogonal independent row bases with `r + s = n` span complementary subspaces. -/
theorem complementary_rowSpan {K : Type*} [Field K] (D : Matrix (Fin r) (Fin n) K)
    (E : Matrix (Fin s) (Fin n) K) (hD : LinearIndependent K D.row)
    (hE : LinearIndependent K E.row) (hDE : D * Eᵀ = 0) (hsize : r + s = n) :
    span K (Set.range E.row) = dotOrthogonal (span K (Set.range D.row)) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro y hy x hx
    rw [dotProduct_comm]
    exact rowSpan_dot_eq_zero D E hDE hx hy
  · rw [rowSpan_dotOrthogonal_eq_ker, Matrix.finrank_span_range_row]
    have h := D.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, hD.rank_matrix, Fintype.card_fin] at h
    rw [hE.rank_matrix, Fintype.card_fin]
    omega

/-- Full row rank over an ordered field is preserved under any field homomorphism `f : K →+* L`. -/
theorem independent_rows_map {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Field L] (f : K →+* L) (D : Matrix (Fin r) (Fin n) K) (hD : LinearIndependent K D.row) :
    LinearIndependent L (D.map f).row := by
  let E := D.map f
  have hG := (gram_det_isUnit_of_independent_rows D hD).map f.toMonoidHom
  have hf : (E * Eᵀ).det = f (D * Dᵀ).det := by
    rw [f.map_det]
    change (E * Eᵀ).det = ((D * Dᵀ).map f).det
    rw [Matrix.map_mul]
    rfl
  have hInv : IsUnit (E * Eᵀ) := (Matrix.isUnit_iff_isUnit_det _).mpr (hf.symm ▸ hG)
  apply Matrix.vecMul_injective_iff.mp
  intro u v huv
  apply Matrix.vecMul_injective_of_isUnit hInv
  change u ᵥ* (E * Eᵀ) = v ᵥ* (E * Eᵀ)
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  exact congrArg (fun z => z ᵥ* Eᵀ) huv

/-- Ring homomorphisms commute with `circuitMinor`. -/
theorem circuitMinor_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (D : Matrix (Fin (k + 1)) (Fin n) K) (J : Fin k → Fin n) (j : Fin n) :
    circuitMinor (D.map f) J j = f (circuitMinor D J j) := (f.map_det _).symm

/-- Existence of a nonnegative witness positive at `i` is invariant between `ℚ` and `ℝ`. -/
theorem rational_row_witness_iff_real (D : Matrix (Fin r) (Fin n) ℚ)
    (hD : LinearIndependent ℚ D.row) (i : Fin n) :
    (∃ x ∈ span ℚ (Set.range D.row), 0 ≤ x ∧ 0 < x i) ↔
    (∃ y ∈ span ℝ (Set.range (D.map (Rat.castHom ℝ)).row), 0 ≤ y ∧ 0 < y i) := by
  let f := Rat.castHom ℝ
  constructor
  · rintro ⟨x, hx, h0, hi⟩
    refine ⟨f ∘ x, ?_, fun j => ?_, ?_⟩
    · rw [← range_vecMulLinear] at hx ⊢
      obtain ⟨c, rfl⟩ := hx
      exact ⟨f ∘ c, funext fun j => (f.map_vecMul D c j).symm⟩
    · change (0 : ℝ) ≤ (x j : ℝ); exact_mod_cast (show (0 : ℚ) ≤ x j from h0 j)
    · change (0 : ℝ) < (x i : ℝ); exact_mod_cast hi
  · cases r with
    | zero => simp
    | succ k =>
      rintro ⟨x, hx, hx0, hxi⟩
      obtain ⟨J, _, _, hor⟩ :=
        exists_nonnegative_circuitMinor (D.map f) (independent_rows_map f D hD) i hx hx0 hxi
      have hm := circuitMinor_mem_rowSpan D J
      rcases hor with ⟨hpos, hp⟩ | ⟨hneg, hn⟩
      · refine ⟨circuitMinor D J, hm, fun j => ?_, ?_⟩
        · have h := hpos j
          change (0 : ℝ) ≤ circuitMinor (D.map f) J j at h
          rw [circuitMinor_map] at h
          change (0 : ℚ) ≤ circuitMinor D J j
          change (0 : ℝ) ≤ ((circuitMinor D J j : ℚ) : ℝ) at h
          exact_mod_cast h
        · rw [circuitMinor_map] at hp
          change (0 : ℝ) < ((circuitMinor D J i : ℚ) : ℝ) at hp
          exact_mod_cast hp
      · refine ⟨-circuitMinor D J, Submodule.neg_mem _ hm, fun j => ?_, ?_⟩
        · have h := hneg j
          change (0 : ℝ) ≤ -circuitMinor (D.map f) J j at h
          rw [circuitMinor_map] at h
          change (0 : ℚ) ≤ -circuitMinor D J j
          change (0 : ℝ) ≤ -((circuitMinor D J j : ℚ) : ℝ) at h
          exact_mod_cast h
        · rw [circuitMinor_map] at hn
          change (0 : ℚ) < -circuitMinor D J i
          change (0 : ℝ) < -((circuitMinor D J i : ℚ) : ℝ) at hn
          exact_mod_cast hn

/-- Magnitude bound on `f` transfers to both `prefixAssignment` and `dualPrefixAssignment`. -/
theorem prefixAssignment_bounds (D : Matrix (Fin r) (Fin N) ℚ) (E : Matrix (Fin s) (Fin N) ℚ)
    (f : NonzeroPairMinor D E → ℚ) {F : ℝ} (hF : 0 ≤ F) (hb : ∀ u, |(f u : ℝ)| ≤ F)
    (key : PivotKey N) :
    |(prefixAssignment D E f key : ℝ)| ≤ F ∧ |(dualPrefixAssignment D E f key : ℝ)| ≤ F := by
  classical
  constructor
  · unfold prefixAssignment
    split
    · simpa using hF
    · split
      · exact hb _
      · simpa using hF
  · unfold dualPrefixAssignment
    split
    · simpa using hF
    · split
      · exact hb _
      · simpa using hF

/-- Bounded minor-log assignment implies `circuitCost ∈ [0, 2 * F]` on every active coordinate. -/
theorem minorCircuitFamily_costBound (A : Matrix (Fin r) (Fin N) ℚ) (g : PivotKey N → ℚ)
    {F : ℝ} (hb : ∀ key, |(g key : ℝ)| ≤ F) (i : Fin N)
    (hi : 0 < circuitEnvelope (minorCircuitFamily A g) i) :
    circuitCost (minorCircuitFamily A g) i ∈ Set.Icc 0 (2 * F) := by
  cases r with
  | zero => simp [minorCircuitFamily, fullCircuitFamily, circuitEnvelope] at hi
  | succ k =>
    exact circuitCost_mem_Icc (A.map (Rat.castHom ℝ)) _ (fun J j _ => hb (pivotKey J j)) i hi

/-- The active set of `minorCircuitFamily A g` is independent of `g` and equals the rational
row-space nonnegative support. -/
theorem minorCircuitFamily_active_iff (A : Matrix (Fin r) (Fin N) ℚ)
    (hA : LinearIndependent ℚ A.row) (g : PivotKey N → ℚ) (i : Fin N) :
    0 < circuitEnvelope (minorCircuitFamily A g) i ↔
      ∃ x ∈ span ℚ (Set.range A.row), 0 ≤ x ∧ 0 < x i :=
  (fullCircuitEnvelope_pos_iff (A.map (Rat.castHom ℝ)) (independent_rows_map _ A hA) _ i).trans
    (rational_row_witness_iff_real A hA i).symm

/-- The winning side of the extremal-price game depends solely on the complementary rational
subspaces `(D, E)` and holds simultaneously for every minor-log assignment `(f, g)`. -/
theorem exists_winning_circuit_side (D : Matrix (Fin r) (Fin N) ℚ) (E : Matrix (Fin s) (Fin N) ℚ)
    (hD : LinearIndependent ℚ D.row) (hE : LinearIndependent ℚ E.row)
    (hDE : D * Eᵀ = 0) (hsize : r + s = N) (anchor : Fin N) :
    ∃ flag : Bool,
      (flag = true ↔ ∃ x ∈ span ℚ (Set.range D.row), 0 ≤ x ∧ 0 < x anchor) ∧
      ∀ f g, 0 < circuitEnvelope
        (if flag then minorCircuitFamily D f else minorCircuitFamily E g) anchor := by
  classical
  have horth := complementary_rowSpan D E hD hE hDE hsize
  have halt := subspace_coordinate_alternative (span ℚ (Set.range D.row)) anchor
  rw [← horth] at halt
  by_cases h : ∃ x ∈ span ℚ (Set.range D.row), 0 ≤ x ∧ 0 < x anchor
  · exact ⟨true, iff_of_true rfl h, fun f _ => (minorCircuitFamily_active_iff D hD f anchor).2 h⟩
  · have hy := Classical.not_not.mp (halt.not.mp h)
    exact ⟨false, iff_of_false (by decide) h,
      fun _ g => (minorCircuitFamily_active_iff E hE g anchor).2 hy⟩

/-- `geoDelta n` written as `(1 / 2) ^ geoCutoff n`. -/
theorem geoDelta_eq (n : ℕ) : geoDelta n = (1 / 2 : ℝ) ^ geoCutoff n := by
  simp [geoDelta, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_pow]

private theorem neg_rat_prices (t : Fin n → ℚ) :
    (fun j => (((-t) j : ℚ) : ℝ)) = -(fun j => (t j : ℝ)) := by
  ext j; simp

/-- **Conditional label-correctness step (adapted from §3.2, assignment form)**: assuming a global
`FourLogAccuracy` minor assignment `f`, `geometricLabel` certifies the winning sign on one marked
near-extremal coordinate over complementary rational subspaces `(D, E)`. Full calibration
(Theorem 3, p. 10 — online rational basis answers for arbitrary real paired-slot row bases and
precision, with common epoch demands, reciprocal scaling, a restart bound, and a time guarantee)
remains tracked in #18393. -/
theorem geometricLabel_correct_assignment
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (hD : LinearIndependent ℚ D.row) (hE : LinearIndependent ℚ E.row)
    (hrank : r + s = n) (hDE : D * Eᵀ = 0) (f : NonzeroPairMinor D E → ℚ)
    (hclip : FourLogAccuracy (geoCutoff n : ℝ) (pairMinorLog D E) (fun u => (f u : ℝ)))
    (q : PriceGame.Query n) :
    let answer := MinorQuery.eval f (geometricLabel D E q.prices q.index)
    ValidNearLabel (minorCircuitFamily D (prefixAssignment D E f)) true q answer ∧
      ValidNearLabel (minorCircuitFamily E (dualPrefixAssignment D E f)) false q answer := by
  classical
  let ft := prefixAssignment D E f
  let gt := dualPrefixAssignment D E f
  let t : Fin n → ℝ := fun j => q.prices j
  let C := minorCircuitFamily D ft
  let C' := minorCircuitFamily E gt
  obtain ⟨rows, hrows, hlabel⟩ := geometricMinorLabel_eval D hD ft q.prices q.index
  obtain ⟨dualRows, _, hdual⟩ := pivotPrefix_eval E (-q.prices) gt s le_rfl hE
  let d := roundedPivotMatrix rows q.prices (geoCutoff n)
  let e := roundedPivotMatrix dualRows (-q.prices) (geoCutoff n)
  let W := span ℝ (Set.range (D.map (Rat.castHom ℝ)).row)
  let V := span ℝ (Set.range (E.map (Rat.castHom ℝ)).row)
  have horth : D.map (Rat.castHom ℝ) * (E.map (Rat.castHom ℝ))ᵀ = 0 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, hDE]; simp
  have hr₁ : ∀ j, RoundedRegistered W (pairMinorLog D E) (fun u => (f u : ℝ))
      t (geoDelta n) ((d.map (Rat.castHom ℝ)).row j) := fun j =>
    ⟨exactPivotFrameRow rows q.prices ft j, hrows.exactPivotFrameRow_registered j, fun l => by
      change |((d j l : ℚ) : ℝ) - exactPivotFrameRow rows q.prices ft j l| ≤ geoDelta n
      rw [geoDelta_eq]; exact hrows.rounded_approximates_extension (geoCutoff n) j l⟩
  have hr₂ : ∀ j, RoundedRegistered V (pairMinorLog D E) (fun u => (f u : ℝ))
      (-t) (geoDelta n) ((e.map (Rat.castHom ℝ)).row j) := fun j =>
    ⟨exactPivotFrameRow dualRows (-q.prices) gt j,
      by simpa only [neg_rat_prices, t] using hdual.exactPivotFrameRow_dualRegistered j,
      fun l => by
        change |((e j l : ℚ) : ℝ) - exactPivotFrameRow dualRows (-q.prices) gt j l| ≤ geoDelta n
        rw [geoDelta_eq]; exact hdual.rounded_approximates_extension (geoCutoff n) j l⟩
  have H := label_of_registered_frames (pairMinorLog D E) (fun u => (f u : ℝ)) hclip
    (fun a ha b hb => rowSpan_dot_eq_zero _ _ horth ha hb) d e _ _
    (hrows.isPivotFrame (geoCutoff n)) (hdual.isPivotFrame (geoCutoff n)) hrank t hr₁ hr₂ C C'
    (fun c hc j => (minorCircuitFamily_unitCube D ft hc j).1)
    (fun c hc j => (minorCircuitFamily_unitCube E gt hc j).1)
    (fun _ hc => registered_primal_circuit D E f t hc)
    (fun _ hc => registered_dual_circuit D E f (-t) hc) q.index
  dsimp only
  rw [geometricLabel_eval, hlabel]
  exact ⟨fun hi hnear => H.1 ⟨hi, hnear⟩,
    fun hi hnear => H.2 ⟨hi, by simpa [t, sub_eq_add_neg] using hnear⟩⟩

/-- **Conditional label-correctness step (adapted from §3.2, completed-run form)**: assuming a
global `FourLogAccuracy` assignment `f` compatible with the completed minor-query transcript `log`,
`geometricLabel` certifies one marked coordinate over complementary rational subspaces `(D, E)`
(`ValidNearLabel` on both sides). Full calibration (Theorem 3, p. 10) remains tracked in #18393. -/
theorem geometricLabel_correct
    (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (hD : LinearIndependent ℚ D.row) (hE : LinearIndependent ℚ E.row)
    (hrank : r + s = n) (hDE : D * Eᵀ = 0) (q : PriceGame.Query n)
    {log b} (hrun : MinorQuery.Run (geometricLabel D E q.prices q.index) log (.inr b))
    (f : NonzeroPairMinor D E → ℚ) (hread : ∀ a ∈ log, f a.1 = a.2)
    (hclip : FourLogAccuracy (geoCutoff n : ℝ) (pairMinorLog D E) (fun u => (f u : ℝ))) :
    ValidNearLabel (minorCircuitFamily D (prefixAssignment D E f)) true q b ∧
      ValidNearLabel (minorCircuitFamily E (dualPrefixAssignment D E f)) false q b := by
  rw [← hrun.eval_of_extends f hread]
  exact geometricLabel_correct_assignment D E hD hE hrank hDE f hclip q

end HiddenCostsAndLabelTheorem

section RestartableSubspaceDecision

variable {N n r s : ℕ} {κ Q σ α : Type*}

/-- Compile a `PriceGame.Tree N` into a `MinorQuery` tree by substituting each price query with
its geometric label procedure. -/
@[expose] def priceToMinor (label : PriceGame.Query N → MinorQuery κ Bool) :
    PriceGame.Tree N → MinorQuery κ Bool
  | .result v => .done v
  | .ask q next => (label q).bind fun b => priceToMinor label (next b)

/-- Evaluating `priceToMinor` under `f` equals running the decision tree against `eval f`. -/
theorem priceToMinor_eval (label : PriceGame.Query N → MinorQuery κ Bool) (f : κ → ℚ)
    (p : PriceGame.Tree N) (history : List (PriceGame.Query N × Bool)) :
    (priceToMinor label p).eval f = p.run (fun _ q => (label q).eval f) history := by
  induction p generalizing history with
  | result v => rfl
  | ask q next ih =>
    simpa only [priceToMinor, MinorQuery.eval_bind, PriceGame.Tree.run] using ih _ _

/-- Query-count bound `n * p.height` for `priceToMinor`. -/
theorem priceToMinor_bounded (label : PriceGame.Query N → MinorQuery κ Bool) {b : ℕ}
    (hlabel : ∀ q, (label q).Bounded b) (p : PriceGame.Tree N) :
    (priceToMinor label p).Bounded (b * p.height) := by
  induction p with
  | result _ => exact True.intro
  | ask q next ih =>
    change ((label q).bind _).Bounded (b * (max (next false).height (next true).height + 1))
    rw [Nat.mul_succ, Nat.add_comm (b * _) b]
    refine MinorQuery.bounded_bind _ _ (hlabel q) fun v => MinorQuery.bounded_mono (ih v) ?_
    apply Nat.mul_le_mul_left
    cases v
    · exact Nat.le_max_left ..
    · exact Nat.le_max_right ..

/-- A single consistent minor assignment extending the transcript recovers `flag` on any completed
adaptive `priceToMinor` run. -/
theorem completed_minor_run_sign {R : ℕ} (hR : 1 ≤ R) (anchor : Fin N) (p : PriceGame.Tree N)
    (correct : ∀ H : PriceGame.Hidden N R anchor, PriceGame.Tree.Correct H p)
    (label : PriceGame.Query N → MinorQuery κ Bool) {log : List (κ × ℚ)} {v flag : Bool}
    (run : MinorQuery.Run (priceToMinor label p) log (.inr v))
    (ext : ∃ (f : κ → ℚ) (C : Finset (Fin N → ℝ)),
      (∀ e ∈ log, f e.1 = e.2) ∧ 0 < circuitEnvelope C anchor ∧
      (∀ i, 0 < circuitEnvelope C i → circuitCost C i ∈ Set.Icc 0 (R : ℝ)) ∧
      ∀ q, ValidNearLabel C flag q ((label q).eval f)) : v = flag := by
  obtain ⟨f, C, hlog, ha, hb, hv⟩ := ext
  let d := circuitInstance C flag anchor ha hb
  have hrange : d.range = R := circuitInstance_range _ _ _ _ _ hR
  have hs : PriceGame.Tree.Correct d.rounded p := by
    have hcorrect : ∀ H : PriceGame.Hidden N d.range anchor, PriceGame.Tree.Correct H p :=
      hrange.symm ▸ correct
    exact hcorrect d.rounded
  have hh : ∀ history q, d.rounded.Forced q →
      (fun (_ : List (PriceGame.Query N × Bool)) q => (label q).eval f) history q =
        d.rounded.positive := fun _ q hq =>
    validNearLabel_on_instance C flag anchor ha hb q (hv q)
      (PriceGame.forced_geometric d rfl q hq)
  rw [← run.eval_of_extends f hlog, priceToMinor_eval label f p []]
  exact PriceGame.Tree.run_eq_of_correct d.rounded p hs _ hh

/-- Specialize `PriceGame.recover_sign_with_clock` to per-epoch bounded circuit families. -/
theorem priceLearner_retry_correct {W : Type*} {R : ℕ} (hR : 1 ≤ R) (anchor : Fin N)
    (p : PriceGame.Tree N) (maxQueries : ℕ) (hClock : p.height ≤ maxQueries)
    (correct : ∀ H : PriceGame.Hidden N R anchor, PriceGame.Tree.Correct H p)
    (serve : σ → PriceGame.Query N → Restart.Reply σ) (init : σ) (flag : Bool) (restarts : ℕ)
    (C : W → Finset (Fin N → ℝ)) (ha : ∀ w, 0 < circuitEnvelope (C w) anchor)
    (hb : ∀ w i, 0 < circuitEnvelope (C w) i → circuitCost (C w) i ∈ Set.Icc 0 (R : ℝ))
    (common : ∀ {s t} (past log : List (Restart.Event (PriceGame.Query N))),
      Restart.ServicePath serve init past s → Restart.ServicePath serve s log t →
      Restart.restartCount log = 0 →
      ∃ w, ∀ q b, (q, some b) ∈ log → ValidNearLabel (C w) flag q b)
    (cap : ∀ {s} log, Restart.ServicePath serve init log s →
      Restart.restartCount log ≤ restarts) :
    let result := Restart.run PriceGame.restartStep serve (maxQueries + 1) p (restarts + 1) init
    result.value = some flag ∧ result.log.length ≤ (restarts + 1) * (maxQueries + 1) := by
  apply PriceGame.recover_sign_with_clock serve init flag R restarts p maxQueries hClock correct _
    cap
  intro s t past log reach path zero
  obtain ⟨w, hw⟩ := common past log reach path zero
  refine ⟨circuitInstance (C w) flag anchor (ha w) (hb w), circuitInstance_range _ _ _ _ _ hR,
    rfl, rfl, ?_⟩
  exact fun q b h => validNearLabel_on_instance _ _ _ _ _ q (hw q b h)

/-- Execute a `MinorQuery` against a fixed generator set `J`, immediately returning `.inl u` upon
a restart request `request J u = none`. -/
@[expose] def atGenerators (request : MinorRequest κ) (J : Finset κ) :
    MinorQuery κ α → Sum κ α
  | .done x => .inr x
  | .query key next =>
    match request J key with
    | none => .inl key
    | some v => atGenerators request J (next v)

/-- A `.inl key` rejection from `atGenerators` certifies `request J key = none`. -/
theorem atGenerators_reject (request : MinorRequest κ) (J : Finset κ) (p : MinorQuery κ α)
    {key : κ} (h : atGenerators request J p = .inl key) : request J key = none := by
  induction p with
  | done => cases h
  | query u next ih =>
    cases hu : request J u with
    | none =>
      have hkey : u = key := by simpa only [atGenerators, hu, Sum.inl.injEq] using h
      simpa only [← hkey] using hu
    | some v => exact ih v (by simpa only [atGenerators, hu] using h)

/-- A `.inr b` completion from `atGenerators` matches `p.eval f` for any extending `f`. -/
theorem atGenerators_eval (request : MinorRequest κ) (J : Finset κ) (p : MinorQuery κ α)
    (f : κ → ℚ) (hf : ∀ u v, request J u = some v → f u = v) {b : α}
    (h : atGenerators request J p = .inr b) : p.eval f = b := by
  induction p with
  | done => simpa only [atGenerators, MinorQuery.eval, Sum.inr.injEq] using h
  | query u next ih =>
    cases hu : request J u with
    | none => simp only [atGenerators, hu, reduceCtorEq] at h
    | some v =>
      simpa only [MinorQuery.eval, hf u v hu] using ih v (by simpa only [atGenerators, hu] using h)

/-- Restartable label service maintaining only the active dissociated generator set `J`. -/
@[expose] def generatorService [DecidableEq κ] (request : MinorRequest κ)
    (label : Q → MinorQuery κ Bool) (J : Finset κ) (q : Q) : Restart.Reply (Finset κ) :=
  match atGenerators request J (label q) with
  | .inl u => .restart (insert u J)
  | .inr b => .answer b J

private theorem generatorService_answer [DecidableEq κ] (request : MinorRequest κ)
    (label : Q → MinorQuery κ Bool) {J J' : Finset κ} {q : Q} {b : Bool}
    (h : generatorService request label J q = .answer b J') :
    atGenerators request J (label q) = .inr b ∧ J' = J := by
  cases he : atGenerators request J (label q) with
  | inl => simp [generatorService, he] at h
  | inr v =>
    have h' : v = b ∧ J = J' := by simpa [generatorService, he] using h
    exact ⟨congrArg Sum.inr h'.1, h'.2.symm⟩

private theorem generatorService_restart [DecidableEq κ] (request : MinorRequest κ)
    (label : Q → MinorQuery κ Bool) {J J' : Finset κ} {q : Q}
    (h : generatorService request label J q = .restart J') :
    ∃ u, request J u = none ∧ J' = insert u J := by
  cases he : atGenerators request J (label q) with
  | inl u =>
    refine ⟨u, atGenerators_reject _ _ _ he, ?_⟩
    simpa [generatorService, he, eq_comm] using h
  | inr => simp [generatorService, he] at h

/-- Every restart along `generatorService` strictly grows the dissociated generator set by one. -/
theorem generatorService_path_card [DecidableEq κ] (request : MinorRequest κ)
    (label : Q → MinorQuery κ Bool) (l : κ → ℝ) (test : RestartTest l request)
    {J J' : Finset κ} {log : List (Restart.Event Q)}
    (path : Restart.ServicePath (generatorService request label) J log J')
    (hJ : IsDissociated l J) :
    IsDissociated l J' ∧ J'.card = J.card + Restart.restartCount log := by
  induction path with
  | nil => simpa using hJ
  | @answer s s' t q b log ans p ih =>
    obtain ⟨_, rfl⟩ := generatorService_answer _ _ ans
    simpa only [Restart.restartCount_answer] using ih hJ
  | @restart s s' t q log rej p ih =>
    obtain ⟨u, hu, rfl⟩ := generatorService_restart _ _ rej
    have hnew := test.fresh _ _ hJ hu
    obtain ⟨hind, hcard⟩ := ih (test.independent _ _ hJ hu)
    refine ⟨hind, ?_⟩
    rw [hcard, Finset.card_insert_of_notMem hnew, Restart.restartCount_restart]
    omega

/-- Along any restart-free epoch, every label matches `(label q).eval f` for one assignment `f`. -/
theorem generatorService_path_eval [DecidableEq κ] (request : MinorRequest κ)
    (label : Q → MinorQuery κ Bool) {J J' : Finset κ} {log : List (Restart.Event Q)}
    (path : Restart.ServicePath (generatorService request label) J log J')
    (noRestart : Restart.restartCount log = 0) (f : κ → ℚ)
    (hf : ∀ u v, request J u = some v → f u = v) :
    ∀ q b, (q, some b) ∈ log → (label q).eval f = b := by
  induction path with
  | nil => simp
  | @answer s s' t q b log ans p ih =>
    obtain ⟨hans, rfl⟩ := generatorService_answer _ _ ans
    simp only [Restart.restartCount_answer] at noRestart
    intro q' b' hmem
    rcases List.mem_cons.mp hmem with he | ht
    · cases he; exact atGenerators_eval request _ (label _) f hf hans
    · exact ih noRestart hf _ _ ht
  | restart => simp only [Restart.restartCount_restart, Nat.add_one_ne_zero] at noRestart

/-- End-to-end sign recovery and query-count bound for `generatorService`. -/
theorem generatorService_recovers [DecidableEq κ] {R : ℕ} (hR : 1 ≤ R) (anchor : Fin N)
    (p : PriceGame.Tree N) (maxQueries : ℕ) (hClock : p.height ≤ maxQueries)
    (correct : ∀ H : PriceGame.Hidden N R anchor, PriceGame.Tree.Correct H p)
    (request : MinorRequest κ) (label : PriceGame.Query N → MinorQuery κ Bool)
    (l : κ → ℝ) (test : RestartTest l request) (K : ℕ)
    (cap : ∀ J : Finset κ, IsDissociated l J → J.card ≤ K) (valid : (κ → ℚ) → Prop)
    (extend : ∀ J : Finset κ, IsDissociated l J →
      ∃ f : κ → ℚ, valid f ∧ ∀ u v, request J u = some v → f u = v)
    (flag : Bool) (C : (κ → ℚ) → Finset (Fin N → ℝ))
    (ha : ∀ f, valid f → 0 < circuitEnvelope (C f) anchor)
    (hb : ∀ f, valid f → ∀ i, 0 < circuitEnvelope (C f) i →
      circuitCost (C f) i ∈ Set.Icc 0 (R : ℝ))
    (hv : ∀ f, valid f → ∀ q, ValidNearLabel (C f) flag q ((label q).eval f)) :
    let result := Restart.run PriceGame.restartStep (generatorService request label)
      (maxQueries + 1) p (K + 1) ∅
    result.value = some flag ∧ result.log.length ≤ (K + 1) * (maxQueries + 1) := by
  have hstart : IsDissociated l (∅ : Finset κ) := fun A hA B hB hAB =>
    (hAB ((Finset.subset_empty.mp hA).trans (Finset.subset_empty.mp hB).symm)).elim
  apply priceLearner_retry_correct hR anchor p maxQueries hClock correct
    (generatorService request label) _ flag K (fun f : {f // valid f} => C f.val)
    (fun f => ha f.val f.property) (fun f => hb f.val f.property)
  · intro s t past log prior epoch he
    have hds := (generatorService_path_card request label l test prior hstart).1
    obtain ⟨f, hf, ha⟩ := extend s hds
    refine ⟨⟨f, hf⟩, fun q b hqb => ?_⟩
    rw [← generatorService_path_eval request label epoch he f ha q b hqb]
    exact hv f hf q
  · intro s log path
    obtain ⟨hd, hc⟩ := generatorService_path_card request label l test path hstart
    have hcard : s.card = Restart.restartCount log := by simpa using hc
    rw [← hcard]
    exact cap s hd

/-- Integer ceiling restart cap derived from Lemma 3.1 (`dissociated_nonzeroPairMinor_card_le`). -/
theorem generatorCap_of_minor_proxy (D : Matrix (Fin r) (Fin N) ℚ) (E : Matrix (Fin s) (Fin N) ℚ)
    (hN : 1 ≤ N) (hrows : r + s = N) (l : NonzeroPairMinor D E → ℝ)
    (ha : ∀ i, |l i - Real.logb 2 (|((pairMinorValue D E i.val : ℚ) : ℝ)|)| ≤
      1 / 2 ^ (100 * (N + 1) ^ 3 + 7 : ℕ))
    (J : Finset (NonzeroPairMinor D E)) (hd : IsDissociated l J) :
    J.card ≤ ⌈(7 * (N : ℝ) ^ 2 + 8) * Real.logb 2 (N + 1)⌉₊ := by
  have h := dissociated_nonzeroPairMinor_card_le D E hN hrows (Rat.castHom ℝ)
    Rat.cast_injective J l (fun i _ => ha i) hd
  exact_mod_cast h.trans (Nat.le_ceil _)

/-- Chronological log of accepted minor reads during one `atGenerators` call. -/
@[expose] def atGeneratorsLog (request : MinorRequest κ) (J : Finset κ) :
    MinorQuery κ α → List (κ × ℚ)
  | .done _ => []
  | .query u next =>
    match request J u with
    | none => []
    | some v => (u, v) :: atGeneratorsLog request J (next v)

/-- `atGeneratorsLog` witnesses a `MinorQuery.Run` producing `atGenerators`. -/
theorem atGenerators_is_run (request : MinorRequest κ) (J : Finset κ) (p : MinorQuery κ α) :
    MinorQuery.Run p (atGeneratorsLog request J p) (atGenerators request J p) := by
  induction p with
  | done v => exact .done v
  | query u next ih =>
    cases h : request J u with
    | none => simpa only [atGenerators, atGeneratorsLog, h] using MinorQuery.Run.restart u next
    | some v =>
      simpa only [atGenerators, atGeneratorsLog, h] using MinorQuery.Run.answer u next v (ih v)

/-- Total physical minor calls across a price-query transcript, counting each rejecting call. -/
@[expose] def priceLogMinorCalls [DecidableEq κ] (request : MinorRequest κ)
    (label : Q → MinorQuery κ Bool) : Finset κ → List (Restart.Event Q) → ℕ
  | _, [] => 0
  | J, e :: rest =>
    let out := atGenerators request J (label e.1)
    let next := match out with | .inl u => insert u J | .inr _ => J
    (atGeneratorsLog request J (label e.1)).length + MinorQuery.restartCost out +
      priceLogMinorCalls request label next rest

/-- Every price-query transcript issues at most `log.length * b` physical minor requests. -/
theorem priceLogMinorCalls_le [DecidableEq κ] (request : MinorRequest κ)
    (label : Q → MinorQuery κ Bool) {b : ℕ} (bound : ∀ q, (label q).Bounded b)
    (J : Finset κ) (log : List (Restart.Event Q)) :
    priceLogMinorCalls request label J log ≤ log.length * b := by
  induction log generalizing J with
  | nil => simp [priceLogMinorCalls]
  | cons e log ih =>
    simp only [priceLogMinorCalls, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add ((atGenerators_is_run request J (label e.1)).call_bound (bound e.1))
      (ih _)).trans_eq (Nat.add_comm _ _)

/-- Integer-only restart budget `(7 n² + 8) * (log₂ (n + 1) + 1)`. -/
@[expose] def minorRestartBudget (n : ℕ) : ℕ := (7 * n ^ 2 + 8) * ((n + 1).log2 + 1)

/-- `minorRestartBudget n` dominates the real ceiling bound from Lemma 3.1. -/
theorem ceil_minorCap_le_budget (n : ℕ) :
    ⌈(7 * (n : ℝ) ^ 2 + 8) * Real.logb 2 (n + 1)⌉₊ ≤ minorRestartBudget n := by
  have hp : (n + 1 : ℝ) ≤ (2 : ℝ) ^ ((n + 1).log2 + 1 : ℕ) := by
    exact_mod_cast (n + 1).lt_log2_self.le
  have hlog : Real.logb 2 ((n : ℝ) + 1) ≤ (((n + 1).log2 + 1 : ℕ) : ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr
    simpa only [Real.rpow_natCast] using hp
  apply Nat.ceil_le.mpr
  simpa only [minorRestartBudget, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] using mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 7 * (n : ℝ) ^ 2 + 8)

/-- Polynomial envelope `minorRestartBudget n ≤ 15 * (n + 2) ^ 3`. -/
theorem minorRestartBudget_le (n : ℕ) : minorRestartBudget n ≤ 15 * (n + 2) ^ 3 := by
  have h := Nat.succ_le_succ (Nat.log2_le_self (n + 1))
  calc
    minorRestartBudget n ≤ (7 * n ^ 2 + 8) * (n + 2) := Nat.mul_le_mul_left _ h
    _ ≤ 15 * (n + 2) ^ 3 := by nlinarith

/-- Explicit dimension-only magnitude range `2 ^ onlineMinorBitFormula n` for compressed costs. -/
@[expose] def minorCostMagnitude (n : ℕ) : ℕ := 2 ^ onlineMinorBitFormula n

/-- `minorCostMagnitude n` equals `2 ^ onlineMinorBitPolynomial.eval n`. -/
theorem minorCostMagnitude_eq (n : ℕ) :
    minorCostMagnitude n = 2 ^ onlineMinorBitPolynomial.eval n := by
  rw [onlineMinorBitPolynomial_eval, minorCostMagnitude]

/-- Dimension-only price-query clock `(n + onlineMinorBitFormula n + 3) ^ 1510`. -/
@[expose] def subspaceQueryClock (n : ℕ) : ℕ := (n + onlineMinorBitFormula n + 3) ^ 1510

/-- Binary bit-length of `2 * minorCostMagnitude n`. -/
theorem twice_minorCostMagnitude_size (n : ℕ) :
    (2 * minorCostMagnitude n).size = onlineMinorBitFormula n + 2 := by
  rw [minorCostMagnitude, ← pow_succ', Nat.size_pow]

/-- Parameterized dimension-only query-cost polynomial helper. -/
@[expose] noncomputable def queryCostPolynomial (p : Polynomial ℕ) (exponent : ℕ) : Polynomial ℕ :=
  (15 * (Polynomial.X + 2) ^ 3 + 1) * ((Polynomial.X + p + 3) ^ exponent + 1) * Polynomial.X ^ 2

/-- Evaluation formula for `queryCostPolynomial`. -/
theorem queryCostPolynomial_eval (p : Polynomial ℕ) (exponent n : ℕ) :
    (queryCostPolynomial p exponent).eval n =
      (15 * (n + 2) ^ 3 + 1) * ((n + p.eval n + 3) ^ exponent + 1) * n ^ 2 := by
  simp only [queryCostPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]

/-- Fixed dimension-only polynomial bounding total minor requests of `subspaceDecisionRun`. -/
@[expose] noncomputable def subspaceMinorCallsPolynomial : Polynomial ℕ :=
  queryCostPolynomial onlineMinorBitPolynomial 1510

/-- Dimension-only polynomial bound on `(minorRestartBudget n + 1) * (subspaceQueryClock n + 1) *
(r * n)`. -/
theorem subspaceMinorCalls_bound (r n : ℕ) (hr : r ≤ n) :
    (minorRestartBudget n + 1) * (subspaceQueryClock n + 1) * (r * n) ≤
      subspaceMinorCallsPolynomial.eval n := by
  have hrn : r * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hr
  rw [subspaceMinorCallsPolynomial, queryCostPolynomial_eval, onlineMinorBitPolynomial_eval,
    subspaceQueryClock]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.add_le_add_right (minorRestartBudget_le n) 1))
    hrn

/-- Admissibility contract for a global rational minor assignment in `subspaceDecision`. -/
@[expose] def AdmissibleMinorAssignment (D : Matrix (Fin r) (Fin n) ℚ)
    (E : Matrix (Fin s) (Fin n) ℚ) (F : ℕ) (f : NonzeroPairMinor D E → ℚ) : Prop :=
  (∀ u, |(f u : ℝ)| ≤ F) ∧ FourLogAccuracy (geoCutoff n : ℝ) (pairMinorLog D E) (fun u => (f u : ℝ))

/-- Online minor-compression correctness contract consumed by `subspaceDecision`. -/
@[expose] def SubspaceRequestCorrect (D : Matrix (Fin r) (Fin n) ℚ)
    (E : Matrix (Fin s) (Fin n) ℚ) (request : MinorRequest (NonzeroPairMinor D E)) (F : ℕ) : Prop :=
  ∃ l : NonzeroPairMinor D E → ℝ,
    (∀ i, |l i - pairMinorLog D E i| ≤ 1 / 2 ^ (100 * (n + 1) ^ 3 + 7 : ℕ)) ∧
    RestartTest l request ∧
    ∀ J : Finset (NonzeroPairMinor D E), IsDissociated l J →
      ∃ f : NonzeroPairMinor D E → ℚ, AdmissibleMinorAssignment D E F f ∧
        ∀ u v, request J u = some v → f u = v

/-- Execute the restartable subspace decision loop on `(D, E)` with clock `maxQueries`. -/
@[expose] def subspaceDecisionRun (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (request : MinorRequest (NonzeroPairMinor D E)) (maxQueries : ℕ) (learner : PriceGame.Tree n) :=
  Restart.run PriceGame.restartStep
    (generatorService request fun q : PriceGame.Query n => geometricLabel D E q.prices q.index)
    (maxQueries + 1) learner (minorRestartBudget n + 1) ∅

/-- Boolean marked-coordinate subspace decision output extracted from `subspaceDecisionRun`. -/
@[expose] def subspaceDecision (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (request : MinorRequest (NonzeroPairMinor D E)) (maxQueries : ℕ)
    (learner : PriceGame.Tree n) : Bool :=
  (subspaceDecisionRun D E request maxQueries learner).value.getD false

/-- Soundness and price-query count bound for `subspaceDecisionRun`. -/
theorem subspaceDecisionRun_spec (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (hD : LinearIndependent ℚ D.row) (hE : LinearIndependent ℚ E.row) (hDE : D * Eᵀ = 0)
    (hsize : r + s = n) (anchor : Fin n) (F : ℕ) (hF : 1 ≤ F)
    (request : MinorRequest (NonzeroPairMinor D E)) (hreq : SubspaceRequestCorrect D E request F)
    (maxQueries : ℕ) (learner : PriceGame.Tree n) (hClock : learner.height ≤ maxQueries)
    (sound : ∀ h : PriceGame.Hidden n (2 * F) anchor, PriceGame.Tree.Correct h learner) :
    ∃ b : Bool, (subspaceDecisionRun D E request maxQueries learner).value = some b ∧
      (b = true ↔ ∃ x ∈ span ℚ (Set.range D.row), 0 ≤ x ∧ 0 < x anchor) ∧
      (subspaceDecisionRun D E request maxQueries learner).log.length ≤
        (minorRestartBudget n + 1) * (maxQueries + 1) := by
  obtain ⟨l, herr, test, extend⟩ := hreq
  obtain ⟨flag, hflag, hanchor⟩ := exists_winning_circuit_side D E hD hE hDE hsize anchor
  let C (f : NonzeroPairMinor D E → ℚ) :=
    if flag then minorCircuitFamily D (prefixAssignment D E f)
    else minorCircuitFamily E (dualPrefixAssignment D E f)
  have cap (J : Finset (NonzeroPairMinor D E)) (hJ : IsDissociated l J) :
      J.card ≤ minorRestartBudget n :=
    (generatorCap_of_minor_proxy D E anchor.pos hsize l herr J hJ).trans (ceil_minorCap_le_budget n)
  have hbound (f) (hf : AdmissibleMinorAssignment D E F f) (i)
      (hi : 0 < circuitEnvelope (C f) i) :
      circuitCost (C f) i ∈ Set.Icc 0 ((2 * F : ℕ) : ℝ) := by
    have hb := prefixAssignment_bounds D E f (Nat.cast_nonneg F) hf.1
    by_cases hside : flag = true
    · rw [show C f = minorCircuitFamily D (prefixAssignment D E f) from ite_eq_left hside] at hi ⊢
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        minorCircuitFamily_costBound D _ (fun k => (hb k).1) i hi
    · rw [show C f = minorCircuitFamily E (dualPrefixAssignment D E f) from
        ite_eq_right hside] at hi ⊢
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        minorCircuitFamily_costBound E _ (fun k => (hb k).2) i hi
  have hv (f) (hf : AdmissibleMinorAssignment D E F f) (q : PriceGame.Query n) :
      ValidNearLabel (C f) flag q ((geometricLabel D E q.prices q.index).eval f) := by
    have hg := geometricLabel_correct_assignment D E hD hE hsize hDE f hf.2 q
    dsimp only [C]
    cases flag
    · exact hg.2
    · exact hg.1
  have hout := generatorService_recovers (by omega : 1 ≤ 2 * F) anchor learner maxQueries hClock
    sound request (fun q : PriceGame.Query n => geometricLabel D E q.prices q.index) l test
    (minorRestartBudget n) cap (AdmissibleMinorAssignment D E F) extend flag C
    (fun f _ => hanchor (prefixAssignment D E f) (dualPrefixAssignment D E f)) hbound hv
  exact ⟨flag, hout.1, hflag, hout.2⟩

/-- Marked-coordinate correctness of `subspaceDecision`. -/
theorem subspaceDecision_correct (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (hD : LinearIndependent ℚ D.row) (hE : LinearIndependent ℚ E.row) (hDE : D * Eᵀ = 0)
    (hsize : r + s = n) (anchor : Fin n) (F : ℕ) (hF : 1 ≤ F)
    (request : MinorRequest (NonzeroPairMinor D E)) (hreq : SubspaceRequestCorrect D E request F)
    (maxQueries : ℕ) (learner : PriceGame.Tree n) (hClock : learner.height ≤ maxQueries)
    (sound : ∀ h : PriceGame.Hidden n (2 * F) anchor, PriceGame.Tree.Correct h learner) :
    subspaceDecision D E request maxQueries learner = true ↔
      ∃ x ∈ span ℚ (Set.range D.row), 0 ≤ x ∧ 0 < x anchor := by
  obtain ⟨b, hrun, hwin, _⟩ :=
    subspaceDecisionRun_spec D E hD hE hDE hsize anchor F hF request hreq maxQueries learner hClock
      sound
  simpa only [subspaceDecision, hrun, Option.getD_some] using hwin

/-- Total physical minor-request bound for `subspaceDecisionRun`. -/
theorem subspaceDecisionRun_minorCalls (D : Matrix (Fin r) (Fin n) ℚ)
    (E : Matrix (Fin s) (Fin n) ℚ) (hD : LinearIndependent ℚ D.row) (hE : LinearIndependent ℚ E.row)
    (hDE : D * Eᵀ = 0) (hsize : r + s = n) (anchor : Fin n) (F : ℕ) (hF : 1 ≤ F)
    (request : MinorRequest (NonzeroPairMinor D E)) (hreq : SubspaceRequestCorrect D E request F)
    (maxQueries : ℕ) (learner : PriceGame.Tree n) (hClock : learner.height ≤ maxQueries)
    (sound : ∀ h : PriceGame.Hidden n (2 * F) anchor, PriceGame.Tree.Correct h learner) :
    priceLogMinorCalls request (fun q : PriceGame.Query n => geometricLabel D E q.prices q.index) ∅
      (subspaceDecisionRun D E request maxQueries learner).log ≤
        (minorRestartBudget n + 1) * (maxQueries + 1) * (r * n) := by
  obtain ⟨_, _, _, hlen⟩ :=
    subspaceDecisionRun_spec D E hD hE hDE hsize anchor F hF request hreq maxQueries learner hClock
      sound
  exact (priceLogMinorCalls_le request _
    (fun q : PriceGame.Query n => geometricLabel_bounded D E q.prices q.index) _ _).trans
    (Nat.mul_le_mul_right _ hlen)

end RestartableSubspaceDecision

section PresentationKernelBridge

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m n k : ℕ}

/-- Over an ordered field, `range (A * Aᵀ).mulVecLin = range A.mulVecLin`. -/
theorem gram_range (A : Matrix (Fin m) (Fin n) K) :
    LinearMap.range (A * Aᵀ).mulVecLin = LinearMap.range A.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro x ⟨v, rfl⟩
    refine ⟨Aᵀ *ᵥ v, ?_⟩
    change A *ᵥ (Aᵀ *ᵥ v) = (A * Aᵀ) *ᵥ v
    exact Matrix.mulVec_mulVec v A Aᵀ
  · rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col,
      Matrix.range_mulVecLin, Matrix.finrank_span_range_col]
    exact (Matrix.rank_self_mul_transpose A).ge

/-- Solve `(A * Aᵀ) * U = A` column-by-column via exact elimination. -/
@[expose] def gramSolutions (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n) K :=
  let G := Elimination.tabulate (A * Aᵀ)
  let v := Vector.ofFn fun j : Fin n => (Elimination.solve G (A.col j)).getD 0
  Matrix.of fun i j => v[j] i

/-- Exactness of `gramSolutions`: `(A * Aᵀ) * gramSolutions A = A`. -/
theorem gramSolutions_spec (A : Matrix (Fin m) (Fin n) K) : (A * Aᵀ) * gramSolutions A = A := by
  ext i j
  have hcol : A.col j ∈ LinearMap.range (A * Aᵀ).mulVecLin := by
    rw [gram_range, Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨z, hz⟩ := Elimination.solve_complete (A * Aᵀ) (A.col j) hcol
  have hv := congrFun (Elimination.solve_sound _ _ _ hz) i
  simpa [gramSolutions, Elimination.tabulate_eq, hz, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.col_apply] using hv

/-- Exact kernel projector matrix `1 - Aᵀ * gramSolutions A` spanning `ker A.mulVecLin`. -/
@[expose] def kernelMatrix (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Elimination.tabulate (1 - Aᵀ * gramSolutions A)

/-- The column space of `kernelMatrix A` equals `ker A.mulVecLin`. -/
theorem kernelMatrix_range (A : Matrix (Fin m) (Fin n) K) :
    LinearMap.range (kernelMatrix A).mulVecLin = LinearMap.ker A.mulVecLin := by
  let P := kernelMatrix A
  have hp : P = 1 - Aᵀ * gramSolutions A := Elimination.tabulate_eq _
  have left : A * P = 0 := by
    rw [hp, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, gramSolutions_spec, sub_self]
  have right : LinearMap.ker A.mulVecLin ≤ LinearMap.range Pᵀ.mulVecLin := by
    intro x hx
    change A *ᵥ x = 0 at hx
    refine ⟨x, ?_⟩
    change Pᵀ *ᵥ x = x
    rw [hp, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hx, Matrix.mulVec_zero, sub_zero]
  apply Submodule.eq_of_le_of_finrank_le
  · rintro x ⟨v, rfl⟩
    change A *ᵥ (P *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, left, Matrix.zero_mulVec]
  · have h := Submodule.finrank_mono right
    rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col, Matrix.rank_transpose,
      ← Matrix.finrank_span_range_col, ← Matrix.range_mulVecLin] at h
    exact h

namespace Presentation

/-- Explicit matrix whose column space equals `u.denote`. -/
@[expose] def generatorMatrix (u : Presentation K n) : Matrix (Fin n) (Fin u.nVars) K :=
  u.output * kernelMatrix u.equations

/-- `range u.generatorMatrix.mulVecLin = u.denote`. -/
theorem generatorMatrix_range (u : Presentation K n) :
    LinearMap.range u.generatorMatrix.mulVecLin = u.denote := by
  rw [generatorMatrix, Matrix.mulVecLin_mul, LinearMap.range_comp, kernelMatrix_range, denote]

/-- Row matrix formed by the linearly independent column basis from `Elimination.columnBasis`. -/
@[expose] def basisRows (G : Matrix (Fin n) (Fin k) K) :
    Matrix (Fin (Elimination.columnBasis G).length) (Fin n) K :=
  (Elimination.columns G (Elimination.columnBasis G))ᵀ

/-- Rows of `basisRows G` are linearly independent. -/
theorem basisRows_independent (G : Matrix (Fin n) (Fin k) K) :
    LinearIndependent K (basisRows G).row :=
  (Elimination.columnBasis_spec G).1

/-- Row span of `basisRows G` equals `range G.mulVecLin`. -/
theorem basisRows_span (G : Matrix (Fin n) (Fin k) K) :
    Submodule.span K (Set.range (basisRows G).row) = LinearMap.range G.mulVecLin := by
  rw [Matrix.range_mulVecLin]
  exact (Elimination.columnBasis_spec G).2

/-- Explicit dual generator matrix spanning `dotOrthogonal u.denote`. -/
@[expose] def dualGeneratorMatrix (u : Presentation K n) : Matrix (Fin n) (Fin n) K :=
  kernelMatrix u.generatorMatrixᵀ

/-- Every `Presentation K n` computes orthogonal full-row-rank complementary bases `(D, E)`
with `r + s = n` and `span K (Set.range D.row) = u.denote`. -/
theorem complementary_basis_spec (u : Presentation K n) :
    let G := u.generatorMatrix
    let H := u.dualGeneratorMatrix
    LinearIndependent K (basisRows G).row ∧ LinearIndependent K (basisRows H).row ∧
    basisRows G * (basisRows H)ᵀ = 0 ∧
    (Elimination.columnBasis G).length + (Elimination.columnBasis H).length = n ∧
    Submodule.span K (Set.range (basisRows G).row) = u.denote := by
  let G := u.generatorMatrix
  let H := u.dualGeneratorMatrix
  have hH : LinearMap.range H.mulVecLin = LinearMap.ker Gᵀ.mulVecLin := kernelMatrix_range _
  refine ⟨basisRows_independent _, basisRows_independent _, ?_, ?_,
    (basisRows_span G).trans u.generatorMatrix_range⟩
  · ext i j
    change (basisRows G i) ⬝ᵥ (basisRows H j) = 0
    have hi : basisRows G i ∈ LinearMap.range G.mulVecLin := by
      rw [← basisRows_span]; exact Submodule.subset_span ⟨i, rfl⟩
    have hj : basisRows H j ∈ LinearMap.ker Gᵀ.mulVecLin := by
      rw [← hH, ← basisRows_span]; exact Submodule.subset_span ⟨j, rfl⟩
    rw [← denote_kernel, transpose_kernel, denote_columns] at hj
    rw [dotProduct_comm]
    exact hj _ hi
  · rw [Elimination.columnBasis_length, Elimination.columnBasis_length]
    have rank_nullity := Gᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← hH, Matrix.range_mulVecLin, Matrix.finrank_span_range_col,
      Matrix.range_mulVecLin, Matrix.finrank_span_range_col] at rank_nullity
    simpa only [Matrix.rank_transpose, Module.finrank_pi, Fintype.card_fin] using rank_nullity

end Presentation

/-- Presentation-level calibrated subspace decision oracle obtained by extracting complementary
row bases `(D, E)` and running `subspaceDecision`. -/
@[expose] def presentationSubspaceDecision {n : ℕ}
    (makeRequest : ∀ {r s : ℕ} (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ),
      MinorRequest (NonzeroPairMinor D E))
    (maxQueries : ℕ) (learner : PriceGame.Tree n) (u : Presentation ℚ n) : Bool :=
  let D := Presentation.basisRows u.generatorMatrix
  let E := Presentation.basisRows u.dualGeneratorMatrix
  subspaceDecision D E (makeRequest D E) maxQueries learner

/-- `presentationSubspaceDecision` satisfies the exact oracle contract required by `solveLP`. -/
theorem presentationSubspaceDecision_correct {n : ℕ} (anchor : Fin n) (F : ℕ) (hF : 1 ≤ F)
    (makeRequest : ∀ {r s : ℕ} (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ),
      MinorRequest (NonzeroPairMinor D E))
    (hreq : ∀ {r s : ℕ} (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ),
      r + s = n → SubspaceRequestCorrect D E (makeRequest D E) F)
    (maxQueries : ℕ) (learner : PriceGame.Tree n) (hClock : learner.height ≤ maxQueries)
    (sound : ∀ h : PriceGame.Hidden n (2 * F) anchor, PriceGame.Tree.Correct h learner)
    (u : Presentation ℚ n) :
    presentationSubspaceDecision makeRequest maxQueries learner u = true ↔
      ∃ x ∈ u.denote, 0 ≤ x ∧ 0 < x anchor := by
  obtain ⟨hD, hE, hDE, hsum, hspan⟩ := u.complementary_basis_spec
  rw [← hspan]
  exact subspaceDecision_correct _ _ hD hE hDE hsum anchor F hF _ (hreq _ _ hsum) maxQueries
    learner hClock sound

end PresentationKernelBridge

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
