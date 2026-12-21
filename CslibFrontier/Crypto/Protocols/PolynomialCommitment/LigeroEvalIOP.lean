/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.Interactive
public import CslibFrontier.Crypto.Protocols.BCS.ROM
public import CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroBatchIOP
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.SumRing

/-!
# Prover-committed column-oracle Ligero evaluation IOP and BCS knowledge soundness

`CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroProximity` and
`CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroBatchIOP` formalize matrix-code
interleaved proximity and combined evaluation checks where the encoded matrix `M` is passed in
full as the public input statement, and compile only proximity (with a dummy zero round-`0` oracle)
to a `PublicCoinIOP`. This module closes the remaining prover-committed column-oracle, straight-line
witness extraction, and univariate polynomial-evaluation gaps toward `#643` and `#5293` (for
interleaved-column and constraint-check motivation see
[AmesHazayIshaiVenkitasubramaniam2017], CCS 2017, Sections 4.1–4.2, pp. 2092–2094; also
[BenSassonCarmonIshaiKoppartySaraf2020], [BenSassonChiesaSpooner2016], and [ChiesaYogev2024]):

1. **Prover-committed column-oracle Ligero bilinear evaluation IOP** (`LigeroEvalQuery`,
   `LigeroOracleSym`, `rsLigeroEvalIOP`, `rsAffineLigeroEvalIOP`, `rsCurveLigeroEvalIOP`):
   the statement `LigeroEvalQuery F m k` contains only the bilinear query `(rowWeights, colWeights,
   value)` — **not** the encoded matrix `M`.
   * **Round `0`:** the prover commits all `2 ^ d` *columns* of `M = U * reedSolomonGenerator α k`
     into the round-`0` Merkle oracle `OracleTable d (LigeroOracleSym F m)`; the verifier returns
     the batching challenge `(chals 0).batchChal` (supporting both full-vector `Fin m → F` affine
     batching and single-scalar `z : F` curve batching).
   * **Round `1`:** the prover commits the `k` coordinate pairs `(v_prox t, v_eval t)` in the first
     `k` positions of the round-`1` Merkle oracle; the verifier samples `q` uniform column indices
     `(chals 1).queryIdxs : Fin q → Fin (2 ^ d)` (whereas CCS 2017 Sections 4.1–4.2 sample a set
     of distinct columns, this API samples a uniform `q`-tuple of column indices with replacement;
     the prover-committed bilinear query, straight-line decoded witness, and two-channel BCS
     compilation remain the scoped Lean construction).
   * **Queries & verification:** the verifier opens exactly `q` columns from round `0` and `k`
     message pairs from round `1` (`length_rsLigeroEvalIOP_queries : ... = q + k`), yielding
     verifier Merkle hash budget `(q + k) * (L_path + 1)`
     (`isCostBounded_bcsMTCost_rsLigeroEvalVerifyROM`), perfect IOP and two-channel BCS ROM
     completeness (`rsLigeroEvalIOP_complete`, `rsLigeroEvalBCS_honestROMGame_eq_pure_true`), and
     pointwise agreement with `ligeroBatchEvalVerify` (`iopVerify_rsLigeroEvalIOP_eq_true_iff`).
2. **Zero-rewinding straight-line witness extraction and two-channel BCS ROM knowledge soundness**
   (`rsLigeroEvalExtract`, `rsLigeroEvalIOP_rbrKnowledgeSound`,
   `rsLigeroEvalBCS_romKnowledgeSoundness_bound`, `rsAffineLigeroEvalBCS_romKnowledgeSoundness`,
   `rsCurveLigeroEvalBCS_romKnowledgeSoundness`):
   across the full Reed–Solomon unique-decoding radius (`2 * e + k ≤ 2 ^ d`), the straight-line
   extractor `rsLigeroEvalExtract` decodes the round-`0` committed column oracle via
   `Cslib.Code.berlekampWelchInterleaved` with zero rewinding, establishing
   `IOPDeterministicRoundByRoundKnowledgeSoundness` and adaptive two-channel BCS ROM straight-line
   knowledge soundness against arbitrary query-bounded provers. (Because `LigeroEvalQuery` carries
   only `(rowWeights, colWeights, value)` and omits the matrix `M`, any query with nonzero
   `rowWeights` and `colWeights` admits a matrix witness `U`, so straight-line knowledge
   soundness—rather than plain language non-membership—is the substantive security theorem.)
3. **Reshaped univariate polynomial evaluation IOP and same-root trace consistency**
   (`polyToMatrix`, `matrixToPoly`, `ligeroPolyRowWeights`, `ligeroPolyColWeights`,
   `rsLigeroPolyEvalIOP`, `rsAffineLigeroPolyEvalIOP`, `rsCurveLigeroPolyEvalIOP`,
   `rsLigeroPolyExtract`):
   establishes the exact bijection between polynomials `p : F[X]` of degree `< m * k` and `m × k`
   matrices (`degree_matrixToPoly_lt`, `polyToMatrix_matrixToPoly`, `matrixToPoly_polyToMatrix`,
   `eval_matrixToPoly`, `ligeroEval_polyToMatrix`), lifts the prover-committed column-oracle IOP
   and its straight-line BCS ROM knowledge soundness to univariate evaluation statements
   `(z, y) : F × F` with relation `p.degree < (m * k : ℕ) ∧ p.eval z = y`
   (`rsAffineLigeroPolyEvalBCS_romKnowledgeSoundness`,
   `rsCurveLigeroPolyEvalBCS_romKnowledgeSoundness`), and proves commitment-only extraction
   invariance (`rsLigeroPolyExtract_eq_of_oracle0_eq`) and the deterministic trace-level
   same-root consistency step (`rsLigeroPolyEval_eq_of_same_root_of_doomed`).

Full `PolyCommitScheme` instantiation with an adversarial ROM binding game, quadratic constraint
checks, and zero-knowledge row masking remain outside scope here.

## Main definitions

* `Cslib.Crypto.Protocols.LigeroEvalQuery`, `Cslib.Crypto.Protocols.ligeroEvalRel`,
  `Cslib.Crypto.Protocols.LigeroOracleSym`, `Cslib.Crypto.Protocols.ligeroColOfSym`,
  `Cslib.Crypto.Protocols.ligeroPairOfSym`, `Cslib.Crypto.Protocols.ligeroMatrixOfOracle`,
  `Cslib.Crypto.Protocols.ligeroReplyOfOracle`: matrix-free bilinear evaluation statement, witness
  relation, two-round oracle alphabet, and committed-oracle decoders.
* `Cslib.Crypto.Protocols.rsLigeroEvalDecide`, `Cslib.Crypto.Protocols.rsLigeroEvalIOP`,
  `Cslib.Crypto.Protocols.rsAffineLigeroEvalIOP`, `Cslib.Crypto.Protocols.rsCurveLigeroEvalIOP`,
  `Cslib.Crypto.Protocols.rsLigeroEvalExtract`, `Cslib.Crypto.Protocols.rsLigeroEvalDoomed`,
  `Cslib.Crypto.Protocols.rsLigeroEvalGoodStep`: prover-committed column-oracle Ligero bilinear
  evaluation `PublicCoinIOP`, straight-line Berlekamp–Welch witness extractor, and round-by-round
  predicates.
* `Cslib.Crypto.Protocols.polyToMatrix`, `Cslib.Crypto.Protocols.matrixToPoly`,
  `Cslib.Crypto.Protocols.ligeroPolyRowWeights`, `Cslib.Crypto.Protocols.ligeroPolyColWeights`,
  `Cslib.Crypto.Protocols.ligeroPolyEvalQuery`, `Cslib.Crypto.Protocols.ligeroPolyEvalRel`:
  univariate-polynomial-to-matrix reshaping and tensor evaluation weights.
* `Cslib.Crypto.Protocols.rsLigeroPolyEvalIOP`,
  `Cslib.Crypto.Protocols.rsAffineLigeroPolyEvalIOP`,
  `Cslib.Crypto.Protocols.rsCurveLigeroPolyEvalIOP`,
  `Cslib.Crypto.Protocols.rsLigeroPolyExtract`: prover-committed Ligero univariate polynomial
  evaluation `PublicCoinIOP` and straight-line polynomial extractor.

## Main results

* `Cslib.Crypto.Protocols.length_rsLigeroEvalIOP_queries`,
  `Cslib.Crypto.Protocols.iopVerify_rsLigeroEvalIOP_eq_true_iff`,
  `Cslib.Crypto.Protocols.rsLigeroEvalIOP_complete`,
  `Cslib.Crypto.Protocols.rsLigeroEvalBCS_honestROMGame_eq_pure_true`,
  `Cslib.Crypto.Protocols.isCostBounded_bcsMTCost_rsLigeroEvalVerifyROM`: exact `q + k` query
  count, `ligeroBatchEvalVerify` characterization, perfect IOP and BCS ROM completeness, and
  `(q + k) * (L_path + 1)` Merkle query budget.
* `Cslib.Crypto.Protocols.rsLigeroEvalIOP_rbrKnowledgeSound`,
  `Cslib.Crypto.Protocols.rsLigeroEvalBCS_romKnowledgeSoundness_bound`,
  `Cslib.Crypto.Protocols.rsAffineLigeroEvalBCS_romKnowledgeSoundness`,
  `Cslib.Crypto.Protocols.rsCurveLigeroEvalBCS_romKnowledgeSoundness`: straight-line
  round-by-round and adaptive two-channel BCS ROM knowledge soundness for affine and single-scalar
  curve batching.
* `Cslib.Crypto.Protocols.degree_matrixToPoly_lt`,
  `Cslib.Crypto.Protocols.polyToMatrix_matrixToPoly`,
  `Cslib.Crypto.Protocols.matrixToPoly_polyToMatrix`,
  `Cslib.Crypto.Protocols.eval_matrixToPoly`,
  `Cslib.Crypto.Protocols.ligeroEval_polyToMatrix`: exact polynomial-matrix tensor evaluation
  equivalence.
* `Cslib.Crypto.Protocols.rsLigeroPolyEvalIOP_complete`,
  `Cslib.Crypto.Protocols.rsLigeroPolyEvalBCS_honestROMGame_eq_pure_true`,
  `Cslib.Crypto.Protocols.isCostBounded_bcsMTCost_rsLigeroPolyEvalVerifyROM`,
  `Cslib.Crypto.Protocols.rsLigeroPolyEvalIOP_rbrKnowledgeSound`,
  `Cslib.Crypto.Protocols.rsAffineLigeroPolyEvalBCS_romKnowledgeSoundness`,
  `Cslib.Crypto.Protocols.rsCurveLigeroPolyEvalBCS_romKnowledgeSoundness`,
  `Cslib.Crypto.Protocols.rsLigeroPolyExtract_eq_of_oracle0_eq`,
  `Cslib.Crypto.Protocols.rsLigeroPolyEval_eq_of_same_root_of_doomed`: univariate polynomial
  evaluation completeness, straight-line BCS ROM knowledge soundness, and deterministic trace-level
  same-root consistency.

## References

* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], CCS 2017, Sections 4.1–4.2,
  pp. 2092–2094 (sampling a set of distinct columns, whereas `LigeroIOPChal` samples a uniform
  index tuple)
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020],
  Theorems 1.5, 1.6, and 6.1
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Chapter 18 (Construction 18.5.3, Lemma 18.5.7), Chapter 25 (Construction 25.1.1,
  Theorem 25.2.1), Chapter 26 (Theorem 26.1.1, Construction 26.1.3), and Chapter 31
-/

public section

namespace Cslib.Crypto.Protocols

open Cslib.Code Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.OracleComp Cslib.Probability
open Cslib.ForMathlib.Matrix (vecMul_eq_sum_smul_swap)
open scoped BigOperators ENNReal Matrix Polynomial

/-! ### Part 1: Prover-committed column-oracle Ligero bilinear evaluation IOP -/

section CommittedEvalIOP

/-- Public bilinear evaluation statement `(b, c, w)` for the prover-committed column-oracle Ligero
IOP: unlike `LigeroEvalClaim`, the encoded matrix `M` is committed by the prover in round `0`
rather than given in the statement. -/
@[ext] structure LigeroEvalQuery (F : Type) (m k : ℕ) where
  /-- Row-combination evaluation weights `b : Fin m → F`. -/
  rowWeights : Fin m → F
  /-- Column-combination evaluation weights `c : Fin k → F`. -/
  colWeights : Fin k → F
  /-- Claimed scalar evaluation `w : F`. -/
  value : F

instance {F : Type} [DecidableEq F] {m k : ℕ} : DecidableEq (LigeroEvalQuery F m k) :=
  Equiv.decidableEq
    { toFun := fun x => (x.rowWeights, x.colWeights, x.value)
      invFun := fun (b, c, w) => ⟨b, c, w⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Bilinear evaluation witness relation: `U : Matrix (Fin m) (Fin k) F` satisfies
`ligeroEval U x.rowWeights x.colWeights = x.value`. -/
@[expose] def ligeroEvalRel {F : Type} [Semiring F] {m k : ℕ}
    (x : LigeroEvalQuery F m k) (U : Matrix (Fin m) (Fin k) F) : Prop :=
  ligeroEval U x.rowWeights x.colWeights = x.value

/-- Oracle leaf alphabet for the 2-round prover-committed column-oracle Ligero IOP:
round `0` leaves store columns `Fin m → F` (`Sum.inl`), and round `1` leaves store pre-encoded
coordinate pairs `(v_prox t, v_eval t) : F × F` (`Sum.inr`). -/
abbrev LigeroOracleSym (F : Type) (m : ℕ) : Type :=
  (Fin m → F) ⊕ (F × F)

/-- Extract a column vector `Fin m → F` from a round-`0` oracle symbol (defaulting to `0` on
`Sum.inr`). -/
@[expose] def ligeroColOfSym {F : Type} [Zero F] {m : ℕ} :
    LigeroOracleSym F m → (Fin m → F)
  | Sum.inl col => col
  | Sum.inr _ => 0

/-- Extract a pre-encoded coordinate pair `F × F` from a round-`1` oracle symbol (defaulting to
`(0, 0)` on `Sum.inl`). -/
@[expose] def ligeroPairOfSym {F : Type} [Zero F] {m : ℕ} :
    LigeroOracleSym F m → F × F
  | Sum.inl _ => (0, 0)
  | Sum.inr p => p

/-- Decode the `m × 2 ^ d` committed codeword matrix from the prover's round-`0` column oracle. -/
@[expose] def ligeroMatrixOfOracle {F : Type} [Zero F] {m d : ℕ}
    (π₀ : OracleTable d (LigeroOracleSym F m)) : Matrix (Fin m) (Fin (2 ^ d)) F :=
  Matrix.of fun i j => ligeroColOfSym (π₀ j) i

/-- Decode the prover's `LigeroEvalReply` `(v_prox, v_eval)` from the first `k` entries of the
round-`1` oracle table. -/
@[expose] def ligeroReplyOfOracle {F : Type} [Zero F] {m d k : ℕ} (hk : k ≤ 2 ^ d)
    (π₁ : OracleTable d (LigeroOracleSym F m)) : LigeroEvalReply F k where
  proxComb t := (ligeroPairOfSym (π₁ ⟨t.val, lt_of_lt_of_le t.isLt hk⟩)).1
  evalComb t := (ligeroPairOfSym (π₁ ⟨t.val, lt_of_lt_of_le t.isLt hk⟩)).2

/-- Assemble the `LigeroEvalClaim` determined by query `x` and round-`0` committed oracle `π₀`. -/
@[expose] def LigeroEvalQuery.toClaim {F : Type} [Zero F] {m d k : ℕ}
    (x : LigeroEvalQuery F m k) (π₀ : OracleTable d (LigeroOracleSym F m)) :
    LigeroEvalClaim F m k (2 ^ d) :=
  ⟨ligeroMatrixOfOracle π₀, x.rowWeights, x.colWeights, x.value⟩

/-- Verifier decision predicate for `rsLigeroEvalIOP`: reads only the `q` opened round-`0` columns
and `k` opened round-`1` coordinate pairs from `answers`, checking the linear evaluation dot
product together with both proximity and evaluation column checks at all `q` queried columns. -/
@[expose] def rsLigeroEvalDecide {F BatchChal : Type} [Semiring F] [DecidableEq F]
    {m d k : ℕ} (α : Fin (2 ^ d) → F) (q : ℕ) (weights : BatchChal → (Fin m → F))
    (x : LigeroEvalQuery F m k) (chals : Fin 2 → LigeroIOPChal BatchChal d q)
    (answers : List (LigeroOracleSym F m)) : Bool :=
  let vProx : Fin k → F :=
    fun t => (ligeroPairOfSym (answers.getD (q + t.val) (Sum.inr (0, 0)))).1
  let vEval : Fin k → F :=
    fun t => (ligeroPairOfSym (answers.getD (q + t.val) (Sum.inr (0, 0)))).2
  decide (answers.length = q + k) &&
    decide (vEval ⬝ᵥ x.colWeights = x.value) &&
    (List.finRange q).all fun s =>
      let col := ligeroColOfSym (answers.getD s.val (Sum.inr (0, 0)))
      let j := (chals 1).queryIdxs s
      decide ((vProx ᵥ* reedSolomonGenerator α k) j = weights (chals 0).batchChal ⬝ᵥ col) &&
      decide ((vEval ᵥ* reedSolomonGenerator α k) j = x.rowWeights ⬝ᵥ col)

/-- **2-round prover-committed column-oracle Ligero bilinear evaluation `PublicCoinIOP`**
(`k ≤ 2 ^ d` over evaluation domain `α : Fin (2 ^ d) → F`):
* **Round `0`:** honest prover commits all `2 ^ d` columns of `U * reedSolomonGenerator α k` into
  the round-`0` Merkle oracle table; verifier samples batching challenge `(chals 0).batchChal`.
* **Round `1`:** honest prover commits the `k` coordinate pairs
  `(ligeroRowComb r U t, ligeroRowComb x.rowWeights U t)` in the first `k` positions of the
  round-`1` oracle table; verifier samples `q` uniform column indices `(chals 1).queryIdxs`.
* **Queries:** opens `q` columns from round `0` and `k` pairs from round `1` (`q + k` openings). -/
@[expose] def rsLigeroEvalIOP {F BatchChal : Type} [Semiring F] [DecidableEq F]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q : ℕ)
    (weights : BatchChal → (Fin m → F)) :
    PublicCoinIOP 2 d (LigeroEvalQuery F m k) (Matrix (Fin m) (Fin k) F)
      (LigeroOracleSym F m) (LigeroIOPChal BatchChal d q) where
  proveRound j x U prev :=
    match j with
    | ⟨0, _⟩ => fun colIdx => Sum.inl fun i => (U * reedSolomonGenerator α k) i colIdx
    | ⟨1, _⟩ =>
      let r := weights (prev ⟨0, Nat.zero_lt_one⟩).batchChal
      fun idx =>
        if h : idx.val < k then
          Sum.inr (ligeroRowComb r U ⟨idx.val, h⟩, ligeroRowComb x.rowWeights U ⟨idx.val, h⟩)
        else Sum.inr (0, 0)
  queries _ chals :=
    (List.ofFn fun s : Fin q => ((0 : Fin 2), (chals 1).queryIdxs s)) ++
    (List.ofFn fun t : Fin k => ((1 : Fin 2), ⟨t.val, lt_of_lt_of_le t.isLt hk⟩))
  decide x chals answers :=
    rsLigeroEvalDecide α q weights x chals answers

/-- Full-vector (`Fin m → F`) affine-batched specialization of `rsLigeroEvalIOP`. -/
abbrev rsAffineLigeroEvalIOP {F : Type} [Semiring F] [DecidableEq F]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q : ℕ) :
    PublicCoinIOP 2 d (LigeroEvalQuery F m k) (Matrix (Fin m) (Fin k) F)
      (LigeroOracleSym F m) (LigeroIOPChal (Fin m → F) d q) :=
  rsLigeroEvalIOP m hk α q id

/-- Single-scalar power (`z : F`) curve-batched specialization of `rsLigeroEvalIOP`. -/
abbrev rsCurveLigeroEvalIOP {F : Type} [Semiring F] [DecidableEq F]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q : ℕ) :
    PublicCoinIOP 2 d (LigeroEvalQuery F m k) (Matrix (Fin m) (Fin k) F)
      (LigeroOracleSym F m) (LigeroIOPChal F d q) :=
  rsLigeroEvalIOP m hk α q (ligeroPowWeights m)

@[simp]
theorem length_rsLigeroEvalIOP_queries {F BatchChal : Type} [Semiring F] [DecidableEq F]
    {m d k q : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F)
    (weights : BatchChal → (Fin m → F)) (x : LigeroEvalQuery F m k)
    (chals : Fin 2 → LigeroIOPChal BatchChal d q) :
    ((rsLigeroEvalIOP m hk α q weights).queries x chals).length = q + k := by
  simp [rsLigeroEvalIOP]

/-- Pointwise equivalence between `iopVerify (rsLigeroEvalIOP ...)` and `ligeroBatchEvalVerify` on
the round-`0` committed column matrix and round-`1` reply. -/
theorem iopVerify_rsLigeroEvalIOP_eq_true_iff {F BatchChal : Type} [Semiring F] [DecidableEq F]
    {m d k q : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F)
    (weights : BatchChal → (Fin m → F)) (x : LigeroEvalQuery F m k)
    (chals : Fin 2 → LigeroIOPChal BatchChal d q)
    (oracles : Fin 2 → OracleTable d (LigeroOracleSym F m)) :
    iopVerify (rsLigeroEvalIOP m hk α q weights) x chals oracles = true ↔
      ligeroBatchEvalVerify (reedSolomonGenerator α k)
        ⟨ligeroMatrixOfOracle (oracles 0), x.rowWeights, x.colWeights, x.value⟩
        (weights (chals 0).batchChal) (ligeroReplyOfOracle hk (oracles 1))
        (chals 1).queryIdxs = true := by
  let ans := iopAnswers (rsLigeroEvalIOP m hk α q weights) x chals oracles
  have hlen : ans.length = q + k := by
    simp only [ans, length_iopAnswers, length_rsLigeroEvalIOP_queries]
  have hgetCol (s : Fin q) :
      ans.getD s.val (Sum.inr (0, 0)) = oracles 0 ((chals 1).queryIdxs s) := by
    have hlt : s.val < ans.length := by omega
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [ans, iopAnswers, rsLigeroEvalIOP, List.map_append, List.map_ofFn]
    rw [List.getElem_append_left (by simp [s.isLt])]
    simp
  have hgetPair (t : Fin k) :
      ans.getD (q + t.val) (Sum.inr (0, 0)) = oracles 1 ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ := by
    have hlt : q + t.val < ans.length := by omega
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [ans, iopAnswers, rsLigeroEvalIOP, List.map_append, List.map_ofFn]
    rw [List.getElem_append_right (by simp)]
    simp
  have hvecMul (r : Fin m → F) (j : Fin (2 ^ d)) :
      (r ᵥ* ligeroMatrixOfOracle (oracles 0)) j = r ⬝ᵥ ligeroColOfSym (oracles 0 j) := by
    simp only [Matrix.vecMul, dotProduct, ligeroMatrixOfOracle, Matrix.of_apply]
  change rsLigeroEvalDecide α q weights x chals ans = true ↔ _
  simp only [rsLigeroEvalDecide, ligeroBatchEvalVerify, ligeroColumnCheck, ligeroEvalCheck,
    ligeroReplyOfOracle, hlen, decide_true, Bool.true_and, hgetCol, hgetPair,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_true_left,
    hvecMul]
  constructor
  · rintro ⟨hdot, hall⟩
    exact ⟨decide_eq_true hdot, fun s => ⟨(hall s).1, hdot, (hall s).2⟩⟩
  · rintro ⟨hdot, hall⟩
    exact ⟨of_decide_eq_true hdot, fun s => ⟨(hall s).1, (hall s).2.2⟩⟩

/-- **Perfect IOP completeness of `rsLigeroEvalIOP`**: any witness `U` satisfying `ligeroEvalRel`
makes the verifier accept for every challenge vector `chals`. -/
theorem rsLigeroEvalIOP_complete {F BatchChal : Type} [Semiring F] [DecidableEq F]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q : ℕ)
    (weights : BatchChal → (Fin m → F)) :
    IOPCompleteness (rsLigeroEvalIOP m hk α q weights) ligeroEvalRel := by
  intro x U hrel chals
  rw [iopVerify_rsLigeroEvalIOP_eq_true_iff]
  have hM : ligeroMatrixOfOracle (iopProverOracles (rsLigeroEvalIOP m hk α q weights) x U chals 0) =
      U * reedSolomonGenerator α k := by
    ext i j
    simp [ligeroMatrixOfOracle, iopProverOracles, rsLigeroEvalIOP, ligeroColOfSym]
  have hRep :
      ligeroReplyOfOracle hk (iopProverOracles (rsLigeroEvalIOP m hk α q weights) x U chals 1) =
        ⟨ligeroRowComb (weights (chals 0).batchChal) U, ligeroRowComb x.rowWeights U⟩ := by
    ext t <;>
      simp [ligeroReplyOfOracle, iopProverOracles, rsLigeroEvalIOP, prefixChallenges,
        ligeroPairOfSym]
  rw [hM, hRep]
  simp only [ligeroBatchEvalVerify, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hrel, fun s => ⟨ligeroColumnCheck_honest _ U _ _, ?_⟩⟩
  have hev : ligeroEval U x.rowWeights x.colWeights = x.value := hrel
  rw [← hev]
  exact ligeroEvalCheck_honest (reedSolomonGenerator α k) U
    x.rowWeights x.colWeights ((chals 1).queryIdxs s)

/-- **Two-channel BCS random-oracle completeness of `rsLigeroEvalIOP`**. -/
theorem rsLigeroEvalBCS_honestROMGame_eq_pure_true {F BatchChal : Type}
    [Semiring F] [DecidableEq F] [DecidableEq BatchChal] [Fintype BatchChal] [Nonempty BatchChal]
    {m d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q : ℕ)
    (weights : BatchChal → (Fin m → F)) (encSym : LigeroOracleSym F m → List Bool)
    {x : LigeroEvalQuery F m k} {U : Matrix (Fin m) (Fin k) F}
    (hrel : ligeroEvalRel x U) (σ : ℕ) :
    bcsHonestROMGame (rsLigeroEvalIOP m hk α q weights) encSym x U σ = PMF.pure true :=
  bcsHonestROMGame_eq_pure_true (rsLigeroEvalIOP_complete m hk α q weights) encSym hrel σ

/-- **BCS random-oracle verifier Merkle hash query budget for `rsLigeroEvalIOP`**: when all opened
authentication paths have length at most `L_path`, `bcsVerifyROM` makes at most
`(q + k) * (L_path + 1)` Merkle hash queries. -/
theorem isCostBounded_bcsMTCost_rsLigeroEvalVerifyROM {F BatchChal : Type}
    [Semiring F] [DecidableEq F]
    {m d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q : ℕ)
    (weights : BatchChal → (Fin m → F)) (encSym : LigeroOracleSym F m → List Bool)
    (x : LigeroEvalQuery F m k) (prf : BCSProof 2 (LigeroOracleSym F m)) {L_path : ℕ}
    (hops : ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    IsCostBounded bcsMTCost
      (bcsVerifyROM (rsLigeroEvalIOP m hk α q weights) encSym x prf)
      ((q + k) * (L_path + 1)) :=
  isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le _ encSym x prf
    (fun chals => (length_rsLigeroEvalIOP_queries hk α weights x chals).le) hops

/-! ### Part 2: Straight-line witness extraction and BCS ROM knowledge soundness -/

/-- **Straight-line Berlekamp–Welch witness extractor for `rsLigeroEvalIOP`** (zero rewinding):
decodes the prover's committed round-`0` column oracle `oracles 0` via
`Cslib.Code.berlekampWelchInterleaved` and returns the decoded `m × k` coefficient matrix (or `0`
if decoding fails). Notice that extraction depends *only* on `oracles 0`. -/
@[expose] noncomputable def rsLigeroEvalExtract {F : Type} [Field F] [DecidableEq F]
    {m d : ℕ} (α : Fin (2 ^ d) → F) (e k : ℕ) (_ : LigeroEvalQuery F m k)
    (oracles : Fin 2 → OracleTable d (LigeroOracleSym F m)) : Matrix (Fin m) (Fin k) F :=
  match berlekampWelchInterleaved α e k (Function.swap (ligeroMatrixOfOracle (oracles 0))) with
  | some P => Matrix.of fun i t => (P i).coeff t.val
  | none => 0

/-- Doomed-prefix predicate for straight-line knowledge soundness of `rsLigeroEvalIOP`. -/
@[expose] def rsLigeroEvalDoomed {F BatchChal : Type} [Field F] [DecidableEq F]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q e : ℕ)
    (weights : BatchChal → (Fin m → F)) (x : LigeroEvalQuery F m k) :
    List (OracleTable d (LigeroOracleSym F m) × LigeroIOPChal BatchChal d q) → Prop
  | [] => True
  | [(π₀, chal₀)] =>
      ligeroMatrixOfOracle π₀ ∈ ligeroProximityLang m (reedSolomonGenerator α k) e ∨
        ligeroRowFar α k e (weights chal₀.batchChal) (ligeroMatrixOfOracle π₀)
  | [(π₀, chal₀), (π₁, chal₁)] =>
      x.toClaim π₀ ∈ ligeroEvalProximityLang (reedSolomonGenerator α k) e ∨
        ligeroBatchEvalVerify (reedSolomonGenerator α k) (x.toClaim π₀)
          (weights chal₀.batchChal) (ligeroReplyOfOracle hk π₁) chal₁.queryIdxs = false
  | _ :: _ :: _ :: _ => True

/-- Non-escaping challenge step predicate for straight-line knowledge soundness of
`rsLigeroEvalIOP`. -/
@[expose] def rsLigeroEvalGoodStep {F BatchChal : Type} [Field F] [DecidableEq F]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q e : ℕ)
    (weights : BatchChal → (Fin m → F)) (x : LigeroEvalQuery F m k)
    (pref : List (OracleTable d (LigeroOracleSym F m) × LigeroIOPChal BatchChal d q))
    (π : OracleTable d (LigeroOracleSym F m)) (chal : LigeroIOPChal BatchChal d q) : Prop :=
  rsLigeroEvalDoomed m hk α q e weights x (pref ++ [(π, chal)])

@[simp]
theorem rsLigeroEvalGoodStep_nil {F BatchChal : Type} [Field F] [DecidableEq F]
    {m d k q : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (e : ℕ)
    (weights : BatchChal → (Fin m → F)) (x : LigeroEvalQuery F m k)
    (π : OracleTable d (LigeroOracleSym F m)) (chal : LigeroIOPChal BatchChal d q) :
    rsLigeroEvalGoodStep m hk α q e weights x [] π chal =
      (ligeroMatrixOfOracle π ∈ ligeroProximityLang m (reedSolomonGenerator α k) e ∨
        ligeroRowFar α k e (weights chal.batchChal) (ligeroMatrixOfOracle π)) :=
  rfl

@[simp]
theorem rsLigeroEvalGoodStep_singleton {F BatchChal : Type} [Field F] [DecidableEq F]
    {m d k q : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (e : ℕ)
    (weights : BatchChal → (Fin m → F)) (x : LigeroEvalQuery F m k)
    (π₀ : OracleTable d (LigeroOracleSym F m)) (chal₀ : LigeroIOPChal BatchChal d q)
    (π : OracleTable d (LigeroOracleSym F m)) (chal : LigeroIOPChal BatchChal d q) :
    rsLigeroEvalGoodStep m hk α q e weights x [(π₀, chal₀)] π chal =
      (x.toClaim π₀ ∈ ligeroEvalProximityLang (reedSolomonGenerator α k) e ∨
        ligeroBatchEvalVerify (reedSolomonGenerator α k) (x.toClaim π₀)
          (weights chal₀.batchChal) (ligeroReplyOfOracle hk π) chal.queryIdxs = false) :=
  rfl

@[simp]
theorem rsLigeroEvalGoodStep_cons_cons {F BatchChal : Type} [Field F] [DecidableEq F]
    {m d k q : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (e : ℕ)
    (weights : BatchChal → (Fin m → F)) (x : LigeroEvalQuery F m k)
    (e₀ e₁ : OracleTable d (LigeroOracleSym F m) × LigeroIOPChal BatchChal d q)
    (rest : List (OracleTable d (LigeroOracleSym F m) × LigeroIOPChal BatchChal d q))
    (π : OracleTable d (LigeroOracleSym F m)) (chal : LigeroIOPChal BatchChal d q) :
    rsLigeroEvalGoodStep m hk α q e weights x (e₀ :: e₁ :: rest) π chal = True := by
  simp only [rsLigeroEvalGoodStep, List.cons_append]
  cases rest <;> rfl

/-- **Straight-line `IOPDeterministicRoundByRoundKnowledgeSoundness` of `rsLigeroEvalIOP`** across
the full Reed–Solomon unique-decoding radius (`2 * e + k ≤ 2 ^ d`). -/
theorem rsLigeroEvalIOP_rbrKnowledgeSound {F BatchChal : Type} [Field F] [DecidableEq F]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) {α : Fin (2 ^ d) → F} (hα : Function.Injective α)
    (q e : ℕ) (hunique : 2 * e + k ≤ 2 ^ d) (weights : BatchChal → (Fin m → F)) :
    IOPDeterministicRoundByRoundKnowledgeSoundness (rsLigeroEvalIOP m hk α q weights) ligeroEvalRel
      (rsLigeroEvalExtract α e k)
      (rsLigeroEvalDoomed m hk α q e weights)
      (rsLigeroEvalGoodStep m hk α q e weights) where
  init_doomed _ := trivial
  step_doomed _ _ _ _ _ hgood := hgood
  extract_of_doomed x oracles chals hd hiop := by
    have hofFn : (List.ofFn fun j : Fin 2 => (oracles j, chals j)) =
        [(oracles 0, chals 0), (oracles 1, chals 1)] := rfl
    rw [hofFn] at hd
    have hver := (iopVerify_rsLigeroEvalIOP_eq_true_iff hk α weights x chals oracles).1 hiop
    change ligeroBatchEvalVerify (reedSolomonGenerator α k) (x.toClaim (oracles 0))
      (weights (chals 0).batchChal) (ligeroReplyOfOracle hk (oracles 1))
      (chals 1).queryIdxs = true at hver
    have hmem : x.toClaim (oracles 0) ∈
        ligeroEvalProximityLang (reedSolomonGenerator α k) e :=
      hd.resolve_right (by simp [hver])
    obtain ⟨P, hbw, heval⟩ :=
      (mem_ligeroEvalProximityLang_reedSolomon_iff hα hunique).1 hmem
    dsimp only [LigeroEvalQuery.toClaim] at hbw heval
    unfold ligeroEvalRel rsLigeroEvalExtract
    rw [hbw]
    exact heval

private lemma rsLigeroEvalIOP_round0_escape_le {F BatchChal : Type}
    [Field F] [DecidableEq F] [Fintype BatchChal] [Nonempty BatchChal]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q e : ℕ)
    (weights : BatchChal → (Fin m → F)) {ε_row : ℝ≥0∞}
    (hrow : ∀ M : Matrix (Fin m) (Fin (2 ^ d)) F,
      M ∉ ligeroProximityLang m (reedSolomonGenerator α k) e →
      (PMF.uniformOfFintype BatchChal).toOuterMeasure
        {b | ∃ cw ∈ reedSolomon α k, hammingDist (weights b ᵥ* M) cw ≤ e} ≤ ε_row)
    (x : LigeroEvalQuery F m k) (π₀ : OracleTable d (LigeroOracleSym F m)) :
    (PMF.uniformOfFintype (LigeroIOPChal BatchChal d q)).toOuterMeasure
      {chal | ¬ rsLigeroEvalGoodStep m hk α q e weights x [] π₀ chal} ≤ ε_row := by
  by_cases hprox : ligeroMatrixOfOracle π₀ ∈ ligeroProximityLang m (reedSolomonGenerator α k) e
  · have hemp : {chal : LigeroIOPChal BatchChal d q |
        ¬ rsLigeroEvalGoodStep m hk α q e weights x [] π₀ chal} = ∅ := by
      ext chal
      simp [rsLigeroEvalGoodStep_nil, hprox]
    simp only [hemp, MeasureTheory.measure_empty, zero_le]
  · simp only [rsLigeroEvalGoodStep_nil, hprox, false_or]
    exact toOuterMeasure_not_ligeroRowFar_le weights (hrow (ligeroMatrixOfOracle π₀) hprox)

private lemma rsLigeroEvalIOP_round1_escape_of_prox {F : Type} [Field F] [DecidableEq F]
    {m d k q e : ℕ} (hk : k ≤ 2 ^ d) {α : Fin (2 ^ d) → F} (hα : Function.Injective α)
    (hunique : 2 * e + k ≤ 2 ^ d) (x : LigeroEvalQuery F m k)
    (π₀ π₁ : OracleTable d (LigeroOracleSym F m)) (r : Fin m → F)
    (hclaim : x.toClaim π₀ ∉ ligeroEvalProximityLang (reedSolomonGenerator α k) e)
    (hprox : ligeroMatrixOfOracle π₀ ∈ ligeroProximityLang m (reedSolomonGenerator α k) e) :
    (PMF.uniformOfFintype (Fin q → Fin (2 ^ d))).toOuterMeasure
      {Q | ligeroBatchEvalVerify (reedSolomonGenerator α k) (x.toClaim π₀)
        r (ligeroReplyOfOracle hk π₁) Q = true} ≤
      (((2 ^ d - (e + 1) : ℕ) : ℝ≥0∞) / (2 ^ d : ℝ≥0∞)) ^ q := by
  have : NeZero (2 ^ d) := ⟨Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos d)⟩
  obtain ⟨V, hV, hdist⟩ := hprox
  have hexU : ∀ i : Fin m, ∃ u : Fin k → F, u ᵥ* reedSolomonGenerator α k = fun j => V j i :=
    fun i => mem_codeOfGenerator.1 (mem_interleavedLinear.1 hV i)
  let U : Matrix (Fin m) (Fin k) F := Matrix.of fun i t => (hexU i).choose t
  have hUG : Function.swap (U * reedSolomonGenerator α k) = V := by
    funext j i
    have hi := congrFun (hexU i).choose_spec j
    simpa only [Function.swap, Matrix.mul_apply, Matrix.vecMul, dotProduct, U,
      Matrix.of_apply] using hi
  have hclose : hammingDist (Function.swap (ligeroMatrixOfOracle π₀))
      (Function.swap (U * reedSolomonGenerator α k)) ≤ e := by rwa [hUG]
  have hfalse : ligeroEval U x.rowWeights x.colWeights ≠ x.value :=
    fun hev => hclaim ⟨U, hclose, hev⟩
  have hmin : 2 * (e : ℕ∞) <
      minDist (codeOfGenerator (reedSolomonGenerator α k) : Set (Fin (2 ^ d) → F)) := by
    rw [codeOfGenerator_reedSolomonGenerator]
    refine lt_of_lt_of_le ?_ (le_minDist_reedSolomon hα k)
    rw [Fintype.card_fin]
    exact_mod_cast (by omega : 2 * e < 2 ^ d - k + 1)
  have hbound := toOuterMeasure_ligeroEvalCheck_false_le (q := q) hmin
    (vecMul_reedSolomonGenerator_injective hα hk) hclose
    hfalse (ligeroReplyOfOracle hk π₁).evalComb
  have hmono :
      (PMF.uniformOfFintype (Fin q → Fin (2 ^ d))).toOuterMeasure
        {Q | ligeroBatchEvalVerify (reedSolomonGenerator α k) (x.toClaim π₀)
          r (ligeroReplyOfOracle hk π₁) Q = true} ≤
      (PMF.uniformOfFintype (Fin q → Fin (2 ^ d))).toOuterMeasure
        {Q | ∀ s : Fin q, ligeroEvalCheck (reedSolomonGenerator α k) (ligeroMatrixOfOracle π₀)
          x.rowWeights x.colWeights x.value (ligeroReplyOfOracle hk π₁).evalComb (Q s) = true} :=
    (PMF.uniformOfFintype (Fin q → Fin (2 ^ d))).toOuterMeasure.mono fun Q hQ => by
      simp only [Set.mem_ofPred_eq, ligeroBatchEvalVerify, Bool.and_eq_true,
        LigeroEvalQuery.toClaim] at hQ ⊢
      exact fun s => ((of_decide_eq_true hQ.2) s).2
  exact hmono.trans (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbound)

private lemma rsLigeroEvalIOP_round1_escape_le {F BatchChal : Type}
    [Field F] [DecidableEq F] [Fintype BatchChal] [Nonempty BatchChal]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) {α : Fin (2 ^ d) → F} (hα : Function.Injective α)
    (q e : ℕ) (hunique : 2 * e + k ≤ 2 ^ d) (weights : BatchChal → (Fin m → F))
    (x : LigeroEvalQuery F m k) (π₀ : OracleTable d (LigeroOracleSym F m))
    (chal₀ : LigeroIOPChal BatchChal d q) (π₁ : OracleTable d (LigeroOracleSym F m))
    (hd : rsLigeroEvalDoomed m hk α q e weights x [(π₀, chal₀)]) :
    (PMF.uniformOfFintype (LigeroIOPChal BatchChal d q)).toOuterMeasure
      {chal | ¬ rsLigeroEvalGoodStep m hk α q e weights x [(π₀, chal₀)] π₁ chal} ≤
      (((2 ^ d - (e + 1) : ℕ) : ℝ≥0∞) / (2 ^ d : ℝ≥0∞)) ^ q := by
  have : NeZero (2 ^ d) := ⟨Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos d)⟩
  by_cases hclaim : x.toClaim π₀ ∈ ligeroEvalProximityLang (reedSolomonGenerator α k) e
  · have hemp : {chal : LigeroIOPChal BatchChal d q |
        ¬ rsLigeroEvalGoodStep m hk α q e weights x [(π₀, chal₀)] π₁ chal} = ∅ := by
      ext chal
      simp [rsLigeroEvalGoodStep_singleton, hclaim]
    simp only [hemp, MeasureTheory.measure_empty, zero_le]
  · let eSwap := (LigeroIOPChal.equivProd BatchChal d q).trans (Equiv.prodComm _ _)
    let P_col : (Fin q → Fin (2 ^ d)) → Prop := fun Q =>
      ligeroBatchEvalVerify (reedSolomonGenerator α k) (x.toClaim π₀)
        (weights chal₀.batchChal) (ligeroReplyOfOracle hk π₁) Q = true
    have hset : {chal : LigeroIOPChal BatchChal d q |
          ¬ rsLigeroEvalGoodStep m hk α q e weights x [(π₀, chal₀)] π₁ chal} =
        {chal | P_col (eSwap chal).1} := by
      ext chal
      simp only [Set.mem_ofPred_eq, rsLigeroEvalGoodStep_singleton, hclaim, false_or,
        Bool.not_eq_false, P_col, eSwap, Equiv.trans_apply, LigeroIOPChal.equivProd,
        Equiv.coe_fn_mk, Equiv.prodComm_apply, Prod.fst_swap]
    rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst eSwap P_col]
    rcases hd with hprox | hfar
    · exact rsLigeroEvalIOP_round1_escape_of_prox hk hα hunique x π₀ π₁
        (weights chal₀.batchChal) hclaim hprox
    · have hcw : (ligeroReplyOfOracle hk π₁).proxComb ᵥ* reedSolomonGenerator α k ∈
          reedSolomon α k := by
        rw [← codeOfGenerator_reedSolomonGenerator]
        exact vecMul_mem_codeOfGenerator _ _
      have hbound := toOuterMeasure_ligeroColumnCheck_all_le (q := q) (hfar _ hcw)
      have hmono :
          (PMF.uniformOfFintype (Fin q → Fin (2 ^ d))).toOuterMeasure {Q | P_col Q} ≤
          (PMF.uniformOfFintype (Fin q → Fin (2 ^ d))).toOuterMeasure
            {Q | ∀ s : Fin q, ligeroColumnCheck (reedSolomonGenerator α k)
              (ligeroMatrixOfOracle π₀) (weights chal₀.batchChal)
              (ligeroReplyOfOracle hk π₁).proxComb (Q s) = true} :=
        (PMF.uniformOfFintype (Fin q → Fin (2 ^ d))).toOuterMeasure.mono fun Q hQ => by
          simp only [Set.mem_ofPred_eq, P_col, ligeroBatchEvalVerify, Bool.and_eq_true,
            LigeroEvalQuery.toClaim] at hQ ⊢
          exact fun s => ((of_decide_eq_true hQ.2) s).1
      exact hmono.trans (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbound)

private lemma rsLigeroEvalIOP_escape_le {F BatchChal : Type}
    [Field F] [DecidableEq F] [Fintype BatchChal] [Nonempty BatchChal]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) {α : Fin (2 ^ d) → F} (hα : Function.Injective α)
    (q e : ℕ) (hunique : 2 * e + k ≤ 2 ^ d) (weights : BatchChal → (Fin m → F)) {ε_row : ℝ≥0∞}
    (hrow : ∀ M : Matrix (Fin m) (Fin (2 ^ d)) F,
      M ∉ ligeroProximityLang m (reedSolomonGenerator α k) e →
      (PMF.uniformOfFintype BatchChal).toOuterMeasure
        {b | ∃ cw ∈ reedSolomon α k, hammingDist (weights b ᵥ* M) cw ≤ e} ≤ ε_row) :
    ∀ x pref π, rsLigeroEvalDoomed m hk α q e weights x pref →
      (PMF.uniformOfFintype (LigeroIOPChal BatchChal d q)).toOuterMeasure
        {chal | ¬ rsLigeroEvalGoodStep m hk α q e weights x pref π chal} ≤
      max ε_row ((((2 ^ d - (e + 1) : ℕ) : ℝ≥0∞) / (2 ^ d : ℝ≥0∞)) ^ q) := by
  intro x pref π hd
  rcases pref with _ | ⟨⟨π₀, chal₀⟩, _ | ⟨e₁, rest⟩⟩
  · exact (rsLigeroEvalIOP_round0_escape_le m hk α q e weights hrow x π).trans (le_max_left _ _)
  · exact (rsLigeroEvalIOP_round1_escape_le m hk hα q e hunique weights x π₀ chal₀ π hd).trans
      (le_max_right _ _)
  · have hemp : {chal : LigeroIOPChal BatchChal d q |
        ¬ rsLigeroEvalGoodStep m hk α q e weights x ((π₀, chal₀) :: e₁ :: rest) π chal} = ∅ := by
      ext chal
      simp [rsLigeroEvalGoodStep_cons_cons]
    simp only [hemp, MeasureTheory.measure_empty, zero_le]

/-- **General adaptive straight-line two-channel BCS ROM knowledge soundness of `rsLigeroEvalIOP`**
given any row-batching escape bound `ε_row`: for every query-bounded prover `P`, the probability
that `bcsVerifyROM` accepts `(x, prf)` while the straight-line Berlekamp–Welch witness extracted
from `P`'s pre-verifier Merkle trace fails `ligeroEvalRel x` is bounded explicitly. -/
theorem rsLigeroEvalBCS_romKnowledgeSoundness_bound {F BatchChal : Type}
    [Field F] [DecidableEq F]
    [DecidableEq BatchChal] [Fintype BatchChal] [Nonempty BatchChal]
    {m d k q e : ℕ} (hk : k ≤ 2 ^ d) {α : Fin (2 ^ d) → F} (hα : Function.Injective α)
    (hunique : 2 * e + k ≤ 2 ^ d) (weights : BatchChal → (Fin m → F)) {ε_row : ℝ≥0∞}
    (hrow : ∀ M : Matrix (Fin m) (Fin (2 ^ d)) F,
      M ∉ ligeroProximityLang m (reedSolomonGenerator α k) e →
      (PMF.uniformOfFintype BatchChal).toOuterMeasure
        {b | ∃ cw ∈ reedSolomon α k, hammingDist (weights b ᵥ* M) cw ≤ e} ≤ ε_row)
    {encSym : LigeroOracleSym F m → List Bool} {decSym : List Bool → LigeroOracleSym F m}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : LigeroOracleSym F m) (σ : ℕ)
    {P : OracleComp
      (BCSROMSpec (LigeroEvalQuery F m k) (LigeroIOPChal BatchChal d q))
      (LigeroEvalQuery F m k × BCSProof 2 (LigeroOracleSym F m))}
    {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost
        (bcsVerifyROM (rsLigeroEvalIOP m hk α q weights) encSym x prf) q_V) :
    bcsKnowledgeSoundnessGame (rsLigeroEvalIOP m hk α q weights) ligeroEvalRel
        (rsLigeroEvalExtract α e k) encSym decSym defaultSym P σ true ≤
      ((t_FS + 2 : ℕ) : ℝ≥0∞) *
          (max ε_row ((((2 ^ d - (e + 1) : ℕ) : ℝ≥0∞) / (2 ^ d : ℝ≥0∞)) ^ q) +
            ((t_FS + 2 : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / (Fintype.card BatchChal * (2 ^ d) ^ q : ℕ))) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + 2 * (t_FS + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  simpa only [card_ligeroIOPChal] using
    bcsROMKnowledgeSoundness_bound_of_prover_verifier
      (rsLigeroEvalIOP_rbrKnowledgeSound m hk hα q e hunique weights)
      (rsLigeroEvalIOP_escape_le m hk hα q e hunique weights hrow)
      hdec defaultSym σ hMT hFS hV

private lemma far_interleavedLinear_of_not_mem_ligeroProximityLang {F : Type}
    [Field F] [DecidableEq F] {m d k e : ℕ} {α : Fin (2 ^ d) → F}
    {M : Matrix (Fin m) (Fin (2 ^ d)) F}
    (hM : M ∉ ligeroProximityLang m (reedSolomonGenerator α k) e) :
    ∀ V ∈ interleavedLinear (Fin m) (reedSolomon α k),
      e < hammingDist (Function.swap M) V := fun V hV => by
  by_contra hle
  exact hM ⟨V, by rwa [codeOfGenerator_reedSolomonGenerator], Nat.le_of_not_lt hle⟩

private lemma rowBound_affine_reedSolomon {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m d k e : ℕ} {α : Fin (2 ^ d) → F} (hα : Function.Injective α) (hunique : 2 * e + k ≤ 2 ^ d) :
    ∀ M : Matrix (Fin m) (Fin (2 ^ d)) F,
      M ∉ ligeroProximityLang m (reedSolomonGenerator α k) e →
      (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {b | ∃ cw ∈ reedSolomon α k, hammingDist (b ᵥ* M) cw ≤ e} ≤
        (2 ^ d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  intro M hM
  have hb := toOuterMeasure_sum_smul_reedSolomon_close_le hα
    (by simpa only [Fintype.card_fin] using hunique)
    (far_interleavedLinear_of_not_mem_ligeroProximityLang hM)
  simpa only [vecMul_eq_sum_smul_swap, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    using hb

private lemma rowBound_curve_reedSolomon {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m d k e : ℕ} {α : Fin (2 ^ d) → F} (hα : Function.Injective α) (hunique : 2 * e + k ≤ 2 ^ d) :
    ∀ M : Matrix (Fin m) (Fin (2 ^ d)) F,
      M ∉ ligeroProximityLang m (reedSolomonGenerator α k) e →
      (PMF.uniformOfFintype F).toOuterMeasure
        {z | ∃ cw ∈ reedSolomon α k, hammingDist (ligeroPowWeights m z ᵥ* M) cw ≤ e} ≤
        ((((m - 1) * 2 ^ d : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
  intro M hM
  have hb := toOuterMeasure_sum_pow_smul_reedSolomon_close_le hα
    (by simpa only [Fintype.card_fin] using hunique)
    (far_interleavedLinear_of_not_mem_ligeroProximityLang hM)
  simpa only [vecMul_eq_sum_smul_swap, ligeroPowWeights_apply, Fintype.card_fin] using hb

/-- **Two-channel BCS ROM straight-line knowledge soundness of affine-batched
`rsAffineLigeroEvalIOP`** across the Reed–Solomon unique-decoding radius (`2 * e + k ≤ 2 ^ d`). -/
theorem rsAffineLigeroEvalBCS_romKnowledgeSoundness {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) {d k q e : ℕ} (hk : k ≤ 2 ^ d) {α : Fin (2 ^ d) → F}
    (hα : Function.Injective α) (hunique : 2 * e + k ≤ 2 ^ d)
    {encSym : LigeroOracleSym F m → List Bool} {decSym : List Bool → LigeroOracleSym F m}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : LigeroOracleSym F m) (σ : ℕ)
    {P : OracleComp
      (BCSROMSpec (LigeroEvalQuery F m k) (LigeroIOPChal (Fin m → F) d q))
      (LigeroEvalQuery F m k × BCSProof 2 (LigeroOracleSym F m))}
    {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost
        (bcsVerifyROM (rsAffineLigeroEvalIOP m hk α q) encSym x prf) q_V) :
    bcsKnowledgeSoundnessGame (rsAffineLigeroEvalIOP m hk α q) ligeroEvalRel
        (rsLigeroEvalExtract α e k) encSym decSym defaultSym P σ true ≤
      ((t_FS + 2 : ℕ) : ℝ≥0∞) *
          (max ((2 ^ d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
              ((((2 ^ d - (e + 1) : ℕ) : ℝ≥0∞) / (2 ^ d : ℝ≥0∞)) ^ q) +
            ((t_FS + 2 : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / (Fintype.card F ^ m * (2 ^ d) ^ q : ℕ))) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + 2 * (t_FS + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have hb := rsLigeroEvalBCS_romKnowledgeSoundness_bound hk hα hunique id
    (rowBound_affine_reedSolomon hα hunique) hdec defaultSym σ hMT hFS hV
  simpa only [Fintype.card_fun, Fintype.card_fin] using hb

/-- **Two-channel BCS ROM straight-line knowledge soundness of single-scalar curve-batched
`rsCurveLigeroEvalIOP`** across the Reed–Solomon unique-decoding radius (`2 * e + k ≤ 2 ^ d`). -/
theorem rsCurveLigeroEvalBCS_romKnowledgeSoundness {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) {d k q e : ℕ} (hk : k ≤ 2 ^ d) {α : Fin (2 ^ d) → F}
    (hα : Function.Injective α) (hunique : 2 * e + k ≤ 2 ^ d)
    {encSym : LigeroOracleSym F m → List Bool} {decSym : List Bool → LigeroOracleSym F m}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : LigeroOracleSym F m) (σ : ℕ)
    {P : OracleComp
      (BCSROMSpec (LigeroEvalQuery F m k) (LigeroIOPChal F d q))
      (LigeroEvalQuery F m k × BCSProof 2 (LigeroOracleSym F m))}
    {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost
        (bcsVerifyROM (rsCurveLigeroEvalIOP m hk α q) encSym x prf) q_V) :
    bcsKnowledgeSoundnessGame (rsCurveLigeroEvalIOP m hk α q) ligeroEvalRel
        (rsLigeroEvalExtract α e k) encSym decSym defaultSym P σ true ≤
      ((t_FS + 2 : ℕ) : ℝ≥0∞) *
          (max ((((m - 1) * 2 ^ d : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
              ((((2 ^ d - (e + 1) : ℕ) : ℝ≥0∞) / (2 ^ d : ℝ≥0∞)) ^ q) +
            ((t_FS + 2 : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / (Fintype.card F * (2 ^ d) ^ q : ℕ))) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + 2 * (t_FS + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  rsLigeroEvalBCS_romKnowledgeSoundness_bound hk hα hunique (ligeroPowWeights m)
    (rowBound_curve_reedSolomon hα hunique) hdec defaultSym σ hMT hFS hV

end CommittedEvalIOP

/-! ### Part 3: Reshaped univariate polynomial evaluation IOP and same-root consistency -/

section PolynomialEvalIOP

/-- Reshape the first `m * k` coefficients of a univariate polynomial `p : F[X]` into an `m × k`
witness matrix `U` with `U i t = p.coeff (i * k + t)`. -/
@[expose] def polyToMatrix {F : Type*} [Semiring F] (m k : ℕ) (p : F[X]) :
    Matrix (Fin m) (Fin k) F :=
  Matrix.of fun i t => p.coeff (i.val * k + t.val)

/-- Reassemble an `m × k` coefficient matrix `U` into a univariate polynomial of degree `< m * k`.
-/
@[expose] noncomputable def matrixToPoly {F : Type*} [Semiring F] {m k : ℕ}
    (U : Matrix (Fin m) (Fin k) F) : F[X] :=
  ∑ i : Fin m, ∑ t : Fin k, Polynomial.C (U i t) * Polynomial.X ^ (i.val * k + t.val)

/-- Outer row weights `i ↦ (z ^ k) ^ i` for tensor evaluation of a reshaped degree-`< m * k`
polynomial at `z : F`. -/
@[expose] def ligeroPolyRowWeights {F : Type*} [Semiring F] (m k : ℕ) (z : F) : Fin m → F :=
  fun i => (z ^ k) ^ i.val

/-- Inner column weights `t ↦ z ^ t` for tensor evaluation of a reshaped degree-`< m * k`
polynomial at `z : F`. -/
@[expose] def ligeroPolyColWeights {F : Type*} [Semiring F] (k : ℕ) (z : F) : Fin k → F :=
  fun t => z ^ t.val

/-- Map a univariate evaluation claim `(z, y) : F × F` to its tensor `LigeroEvalQuery`. -/
@[expose] def ligeroPolyEvalQuery {F : Type} [Semiring F] (m k : ℕ) (zy : F × F) :
    LigeroEvalQuery F m k :=
  ⟨ligeroPolyRowWeights m k zy.1, ligeroPolyColWeights k zy.1, zy.2⟩

/-- Univariate polynomial evaluation witness relation for degree-`< m * k` polynomials. -/
@[expose] def ligeroPolyEvalRel {F : Type} [Semiring F] (m k : ℕ) : (F × F) → F[X] → Prop :=
  fun zy p => p.degree < (m * k : ℕ) ∧ p.eval zy.1 = zy.2

private lemma coeff_matrixToPoly {F : Type*} [Semiring F] {m k : ℕ}
    (U : Matrix (Fin m) (Fin k) F) (r : ℕ) :
    (matrixToPoly U).coeff r =
      ∑ i : Fin m, ∑ t : Fin k, if i.val * k + t.val = r then U i t else 0 := by
  simp only [matrixToPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, eq_comm]

/-- Every reassembled polynomial `matrixToPoly U` has degree strictly less than `m * k`. -/
theorem degree_matrixToPoly_lt {F : Type*} [Semiring F] {m k : ℕ}
    (U : Matrix (Fin m) (Fin k) F) : (matrixToPoly U).degree < (m * k : ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro r hr
  rw [coeff_matrixToPoly]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => ?_
  have hlt : i.val * k + t.val < m * k := by
    simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt i.isLt t.isLt
  exact ite_eq_right (fun h => absurd h (by omega))

/-- `polyToMatrix` is a left inverse to `matrixToPoly`. -/
theorem polyToMatrix_matrixToPoly {F : Type*} [Semiring F] {m k : ℕ}
    (U : Matrix (Fin m) (Fin k) F) : polyToMatrix m k (matrixToPoly U) = U := by
  ext i t
  simp only [polyToMatrix, Matrix.of_apply, coeff_matrixToPoly]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ ht'
      exact ite_eq_right fun h => absurd (List.fin_mul_add_inj.mp h).2 ht'
    · intro hnot
      exact absurd (Finset.mem_univ t) hnot
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun t' _ =>
      ite_eq_right fun h => absurd (List.fin_mul_add_inj.mp h).1 hi'
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

/-- `matrixToPoly` recovers every polynomial `p` of degree strictly less than `m * k`. -/
theorem matrixToPoly_polyToMatrix {F : Type*} [Semiring F] {m k : ℕ} {p : F[X]}
    (hp : p.degree < (m * k : ℕ)) : matrixToPoly (polyToMatrix m k p) = p := by
  ext r
  by_cases hr : r < m * k
  · have hk : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      simp [hk0] at hr
    let i₀ : Fin m := ⟨r / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let t₀ : Fin k := ⟨r % k, Nat.mod_lt r hk⟩
    have hit : i₀.val * k + t₀.val = r := by
      simpa only [i₀, t₀, mul_comm] using Nat.div_add_mod r k
    rw [coeff_matrixToPoly, Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single t₀]
      · simp [polyToMatrix, hit]
      · intro t' _ ht'
        exact ite_eq_right fun h => absurd (List.fin_mul_add_inj.mp (h.trans hit.symm)).2 ht'
      · intro hnot
        exact absurd (Finset.mem_univ t₀) hnot
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun t' _ =>
        ite_eq_right fun h => absurd (List.fin_mul_add_inj.mp (h.trans hit.symm)).1 hi'
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot
  · have hge : m * k ≤ r := Nat.le_of_not_lt hr
    rw [(Polynomial.degree_lt_iff_coeff_zero _ _).1 (degree_matrixToPoly_lt _) r hge,
      (Polynomial.degree_lt_iff_coeff_zero _ _).1 hp r hge]

/-- **Tensor evaluation identity for `matrixToPoly`**: evaluating `matrixToPoly U` at `z` equals
the Ligero bilinear form `ligeroEval U (ligeroPolyRowWeights m k z) (ligeroPolyColWeights k z)`. -/
theorem eval_matrixToPoly {F : Type} [CommSemiring F] {m k : ℕ}
    (U : Matrix (Fin m) (Fin k) F) (z : F) :
    (matrixToPoly U).eval z =
      ligeroEval U (ligeroPolyRowWeights m k z) (ligeroPolyColWeights k z) := by
  sum_ring [matrixToPoly, ligeroEval, ligeroRowComb, Matrix.vecMul, dotProduct,
    ligeroPolyRowWeights, ligeroPolyColWeights, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, pow_add, pow_mul]

/-- **Tensor evaluation identity for `polyToMatrix`**: for every polynomial `p` of degree `< m * k`,
`ligeroEval (polyToMatrix m k p) (ligeroPolyRowWeights m k z) (ligeroPolyColWeights k z) =
p.eval z`. -/
theorem ligeroEval_polyToMatrix {F : Type} [CommSemiring F] {m k : ℕ} {p : F[X]}
    (hp : p.degree < (m * k : ℕ)) (z : F) :
    ligeroEval (polyToMatrix m k p) (ligeroPolyRowWeights m k z) (ligeroPolyColWeights k z) =
      p.eval z := by
  rw [← eval_matrixToPoly, matrixToPoly_polyToMatrix hp]

/-- **2-round prover-committed Ligero univariate polynomial evaluation `PublicCoinIOP`**:
commits a reshaped degree-`< m * k` polynomial `p : F[X]` column-by-column in round `0` and opens
its claimed evaluation `(z, y) : F × F` with `q + k` Merkle queries. -/
@[expose] def rsLigeroPolyEvalIOP {F BatchChal : Type} [Semiring F] [DecidableEq F]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q : ℕ)
    (weights : BatchChal → (Fin m → F)) :
    PublicCoinIOP 2 d (F × F) F[X] (LigeroOracleSym F m) (LigeroIOPChal BatchChal d q) where
  proveRound j zy p prev :=
    (rsLigeroEvalIOP m hk α q weights).proveRound j
      (ligeroPolyEvalQuery m k zy) (polyToMatrix m k p) prev
  queries zy chals :=
    (rsLigeroEvalIOP m hk α q weights).queries (ligeroPolyEvalQuery m k zy) chals
  decide zy chals answers :=
    (rsLigeroEvalIOP m hk α q weights).decide (ligeroPolyEvalQuery m k zy) chals answers

/-- Full-vector (`Fin m → F`) affine-batched specialization of `rsLigeroPolyEvalIOP`. -/
abbrev rsAffineLigeroPolyEvalIOP {F : Type} [Semiring F] [DecidableEq F]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q : ℕ) :
    PublicCoinIOP 2 d (F × F) F[X] (LigeroOracleSym F m) (LigeroIOPChal (Fin m → F) d q) :=
  rsLigeroPolyEvalIOP m hk α q id

/-- Single-scalar power (`z : F`) curve-batched specialization of `rsLigeroPolyEvalIOP`. -/
abbrev rsCurveLigeroPolyEvalIOP {F : Type} [Semiring F] [DecidableEq F]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q : ℕ) :
    PublicCoinIOP 2 d (F × F) F[X] (LigeroOracleSym F m) (LigeroIOPChal F d q) :=
  rsLigeroPolyEvalIOP m hk α q (ligeroPowWeights m)

/-- **Straight-line polynomial extractor for `rsLigeroPolyEvalIOP`**: decodes the round-`0`
committed column oracle via `rsLigeroEvalExtract` and reassembles a degree-`< m * k` polynomial. -/
@[expose] noncomputable def rsLigeroPolyExtract {F : Type} [Field F] [DecidableEq F]
    {m d : ℕ} (α : Fin (2 ^ d) → F) (e k : ℕ) (_ : F × F)
    (oracles : Fin 2 → OracleTable d (LigeroOracleSym F m)) : F[X] :=
  matrixToPoly (rsLigeroEvalExtract α e k ⟨0, 0, 0⟩ oracles)

/-- **Commitment-only extraction invariance**: `rsLigeroPolyExtract` depends solely on the round-`0`
committed column oracle `oracles 0` and is independent of both the evaluation query `(z, y)` and
the round-`1` response oracle. -/
theorem rsLigeroPolyExtract_eq_of_oracle0_eq {F : Type} [Field F] [DecidableEq F]
    {m d : ℕ} (α : Fin (2 ^ d) → F) (e k : ℕ) (zy₁ zy₂ : F × F)
    {oracles₁ oracles₂ : Fin 2 → OracleTable d (LigeroOracleSym F m)}
    (h0 : oracles₁ 0 = oracles₂ 0) :
    rsLigeroPolyExtract α e k zy₁ oracles₁ = rsLigeroPolyExtract α e k zy₂ oracles₂ := by
  simp only [rsLigeroPolyExtract, rsLigeroEvalExtract, h0]

@[simp]
theorem length_rsLigeroPolyEvalIOP_queries {F BatchChal : Type} [Semiring F] [DecidableEq F]
    (m : ℕ) {d k q : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F)
    (weights : BatchChal → (Fin m → F)) (zy : F × F)
    (chals : Fin 2 → LigeroIOPChal BatchChal d q) :
    ((rsLigeroPolyEvalIOP m hk α q weights).queries zy chals).length = q + k :=
  length_rsLigeroEvalIOP_queries hk α weights (ligeroPolyEvalQuery m k zy) chals

/-- **Perfect IOP completeness of `rsLigeroPolyEvalIOP`**. -/
theorem rsLigeroPolyEvalIOP_complete {F BatchChal : Type} [CommSemiring F] [DecidableEq F]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q : ℕ)
    (weights : BatchChal → (Fin m → F)) :
    IOPCompleteness (rsLigeroPolyEvalIOP m hk α q weights) (ligeroPolyEvalRel m k) := by
  intro zy p ⟨hdeg, heval⟩ chals
  exact rsLigeroEvalIOP_complete m hk α q weights (ligeroPolyEvalQuery m k zy)
    (polyToMatrix m k p)
    (by simp only [ligeroEvalRel, ligeroPolyEvalQuery, ligeroEval_polyToMatrix hdeg, heval])
    chals

/-- **Two-channel BCS random-oracle completeness of `rsLigeroPolyEvalIOP`**. -/
theorem rsLigeroPolyEvalBCS_honestROMGame_eq_pure_true {F BatchChal : Type}
    [CommSemiring F] [DecidableEq F] [DecidableEq BatchChal] [Fintype BatchChal]
    [Nonempty BatchChal]
    {m d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q : ℕ)
    (weights : BatchChal → (Fin m → F)) (encSym : LigeroOracleSym F m → List Bool)
    {zy : F × F} {p : F[X]} (hrel : ligeroPolyEvalRel m k zy p) (σ : ℕ) :
    bcsHonestROMGame (rsLigeroPolyEvalIOP m hk α q weights) encSym zy p σ = PMF.pure true :=
  bcsHonestROMGame_eq_pure_true (rsLigeroPolyEvalIOP_complete m hk α q weights) encSym hrel σ

/-- **BCS random-oracle verifier Merkle hash query budget for `rsLigeroPolyEvalIOP`**:
at most `(q + k) * (L_path + 1)` Merkle hash queries when all authentication paths have length
`≤ L_path`. -/
theorem isCostBounded_bcsMTCost_rsLigeroPolyEvalVerifyROM {F BatchChal : Type}
    [Semiring F] [DecidableEq F]
    {m d k : ℕ} (hk : k ≤ 2 ^ d) (α : Fin (2 ^ d) → F) (q : ℕ)
    (weights : BatchChal → (Fin m → F)) (encSym : LigeroOracleSym F m → List Bool)
    (zy : F × F) (prf : BCSProof 2 (LigeroOracleSym F m)) {L_path : ℕ}
    (hops : ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    IsCostBounded bcsMTCost
      (bcsVerifyROM (rsLigeroPolyEvalIOP m hk α q weights) encSym zy prf)
      ((q + k) * (L_path + 1)) :=
  isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le _ encSym zy prf
    (fun chals => (length_rsLigeroPolyEvalIOP_queries m hk α weights zy chals).le) hops

/-- **Straight-line `IOPDeterministicRoundByRoundKnowledgeSoundness` of `rsLigeroPolyEvalIOP`**
across the full Reed–Solomon unique-decoding radius (`2 * e + k ≤ 2 ^ d`). -/
theorem rsLigeroPolyEvalIOP_rbrKnowledgeSound {F BatchChal : Type} [Field F] [DecidableEq F]
    (m : ℕ) {d k : ℕ} (hk : k ≤ 2 ^ d) {α : Fin (2 ^ d) → F} (hα : Function.Injective α)
    (q e : ℕ) (hunique : 2 * e + k ≤ 2 ^ d) (weights : BatchChal → (Fin m → F)) :
    IOPDeterministicRoundByRoundKnowledgeSoundness (rsLigeroPolyEvalIOP m hk α q weights)
      (ligeroPolyEvalRel m k) (rsLigeroPolyExtract α e k)
      (fun zy => rsLigeroEvalDoomed m hk α q e weights (ligeroPolyEvalQuery m k zy))
      (fun zy => rsLigeroEvalGoodStep m hk α q e weights (ligeroPolyEvalQuery m k zy)) where
  init_doomed zy :=
    (rsLigeroEvalIOP_rbrKnowledgeSound m hk hα q e hunique weights).init_doomed _
  step_doomed zy pref π c hd hg :=
    (rsLigeroEvalIOP_rbrKnowledgeSound m hk hα q e hunique weights).step_doomed _ pref π c hd hg
  extract_of_doomed zy oracles chals hd hiop := by
    have hrelU := (rsLigeroEvalIOP_rbrKnowledgeSound m hk hα q e hunique weights).extract_of_doomed
      (ligeroPolyEvalQuery m k zy) oracles chals hd hiop
    refine ⟨degree_matrixToPoly_lt _, ?_⟩
    rw [rsLigeroPolyExtract, eval_matrixToPoly]
    exact hrelU

/-- **Two-channel BCS ROM straight-line knowledge soundness of affine-batched
`rsAffineLigeroPolyEvalIOP`** across the Reed–Solomon unique-decoding radius (`2 * e + k ≤ 2 ^ d`).
-/
theorem rsAffineLigeroPolyEvalBCS_romKnowledgeSoundness {F : Type}
    [Field F] [Fintype F] [DecidableEq F]
    {m d k q e : ℕ} (hk : k ≤ 2 ^ d) {α : Fin (2 ^ d) → F}
    (hα : Function.Injective α) (hunique : 2 * e + k ≤ 2 ^ d)
    {encSym : LigeroOracleSym F m → List Bool} {decSym : List Bool → LigeroOracleSym F m}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : LigeroOracleSym F m) (σ : ℕ)
    {P : OracleComp
      (BCSROMSpec (F × F) (LigeroIOPChal (Fin m → F) d q))
      ((F × F) × BCSProof 2 (LigeroOracleSym F m))}
    {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ zy prf, (zy, prf) ∈ P.support →
      IsCostBounded bcsMTCost
        (bcsVerifyROM (rsAffineLigeroPolyEvalIOP m hk α q) encSym zy prf) q_V) :
    bcsKnowledgeSoundnessGame (rsAffineLigeroPolyEvalIOP m hk α q) (ligeroPolyEvalRel m k)
        (rsLigeroPolyExtract α e k) encSym decSym defaultSym P σ true ≤
      ((t_FS + 2 : ℕ) : ℝ≥0∞) *
          (max ((2 ^ d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
              ((((2 ^ d - (e + 1) : ℕ) : ℝ≥0∞) / (2 ^ d : ℝ≥0∞)) ^ q) +
            ((t_FS + 2 : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / (Fintype.card F ^ m * (2 ^ d) ^ q : ℕ))) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + 2 * (t_FS + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have hb := bcsROMKnowledgeSoundness_bound_of_prover_verifier
    (rsLigeroPolyEvalIOP_rbrKnowledgeSound m hk hα q e hunique id)
    (fun zy pref π hd =>
      rsLigeroEvalIOP_escape_le m hk hα q e hunique id
        (rowBound_affine_reedSolomon hα hunique) (ligeroPolyEvalQuery m k zy) pref π hd)
    hdec defaultSym σ hMT hFS hV
  simpa only [card_ligeroIOPChal, Fintype.card_fun, Fintype.card_fin] using hb

/-- **Two-channel BCS ROM straight-line knowledge soundness of single-scalar curve-batched
`rsCurveLigeroPolyEvalIOP`** across the Reed–Solomon unique-decoding radius (`2 * e + k ≤ 2 ^ d`).
-/
theorem rsCurveLigeroPolyEvalBCS_romKnowledgeSoundness {F : Type}
    [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) {d k q e : ℕ} (hk : k ≤ 2 ^ d) {α : Fin (2 ^ d) → F}
    (hα : Function.Injective α) (hunique : 2 * e + k ≤ 2 ^ d)
    {encSym : LigeroOracleSym F m → List Bool} {decSym : List Bool → LigeroOracleSym F m}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : LigeroOracleSym F m) (σ : ℕ)
    {P : OracleComp
      (BCSROMSpec (F × F) (LigeroIOPChal F d q))
      ((F × F) × BCSProof 2 (LigeroOracleSym F m))}
    {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ zy prf, (zy, prf) ∈ P.support →
      IsCostBounded bcsMTCost
        (bcsVerifyROM (rsCurveLigeroPolyEvalIOP m hk α q) encSym zy prf) q_V) :
    bcsKnowledgeSoundnessGame (rsCurveLigeroPolyEvalIOP m hk α q) (ligeroPolyEvalRel m k)
        (rsLigeroPolyExtract α e k) encSym decSym defaultSym P σ true ≤
      ((t_FS + 2 : ℕ) : ℝ≥0∞) *
          (max ((((m - 1) * 2 ^ d : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
              ((((2 ^ d - (e + 1) : ℕ) : ℝ≥0∞) / (2 ^ d : ℝ≥0∞)) ^ q) +
            ((t_FS + 2 : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / (Fintype.card F * (2 ^ d) ^ q : ℕ))) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + 2 * (t_FS + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have hb := bcsROMKnowledgeSoundness_bound_of_prover_verifier
    (rsLigeroPolyEvalIOP_rbrKnowledgeSound m hk hα q e hunique (ligeroPowWeights m))
    (fun zy pref π hd =>
      rsLigeroEvalIOP_escape_le m hk hα q e hunique (ligeroPowWeights m)
        (rowBound_curve_reedSolomon hα hunique) (ligeroPolyEvalQuery m k zy) pref π hd)
    hdec defaultSym σ hMT hFS hV
  simpa only [card_ligeroIOPChal] using hb

/-- **Deterministic trace-level same-root consistency step**: this is a deterministic helper on
doomed collision-free traces, not an adversarial ROM binding theorem against an arbitrary
query-bounded prover (which would also bound non-doomed / collision traces). If two accepted BCS
proofs `prf₁` (for `(z, y₁)`) and `prf₂` (for `(z, y₂)`) share the same round-`0` commitment root
`prf₁.roots 0 = prf₂.roots 0`, both have all opened paths recorded in a collision-free Merkle
trace `tr_MT` (`TraceCollisionFree tr_MT`), and both extracted transcripts are already doomed under
`rsLigeroEvalDoomed`, then `y₁ = y₂`. -/
theorem rsLigeroPolyEval_eq_of_same_root_of_doomed {F BatchChal : Type} [Field F] [DecidableEq F]
    {m d k q e : ℕ} (hk : k ≤ 2 ^ d) {α : Fin (2 ^ d) → F} (hα : Function.Injective α)
    (hunique : 2 * e + k ≤ 2 ^ d) {weights : BatchChal → (Fin m → F)}
    {H : List Bool → List Bool → List Bool} {key : List Bool}
    {encSym : LigeroOracleSym F m → List Bool} {decSym : List Bool → LigeroOracleSym F m}
    (hdec : Function.LeftInverse decSym encSym) {defaultSym : LigeroOracleSym F m}
    {hFS : (F × F) → List (List Bool) → LigeroIOPChal BatchChal d q}
    {tr_MT : List (List Bool × List Bool)} (hfree : TraceCollisionFree tr_MT)
    {z y₁ y₂ : F} {prf₁ prf₂ : BCSProof 2 (LigeroOracleSym F m)}
    (hroot : prf₁.roots 0 = prf₂.roots 0)
    (hver₁ : bcsVerify (rsLigeroPolyEvalIOP m hk α q weights) H key encSym hFS (z, y₁) prf₁ = true)
    (hver₂ : bcsVerify (rsLigeroPolyEvalIOP m hk α q weights) H key encSym hFS (z, y₂) prf₂ = true)
    (hcov₁ : BCSOpeningsQueriedInTrace H key (rsLigeroPolyEvalIOP m hk α q weights) encSym tr_MT
      (z, y₁) (bcsChallenge hFS (z, y₁) prf₁.roots) prf₁)
    (hcov₂ : BCSOpeningsQueriedInTrace H key (rsLigeroPolyEvalIOP m hk α q weights) encSym tr_MT
      (z, y₂) (bcsChallenge hFS (z, y₂) prf₂.roots) prf₂)
    (hd₁ : rsLigeroEvalDoomed m hk α q e weights (ligeroPolyEvalQuery m k (z, y₁))
      (List.ofFn fun j : Fin 2 =>
        (bcsExtractOracles decSym defaultSym tr_MT d prf₁.roots j,
         bcsChallenge hFS (z, y₁) prf₁.roots j)))
    (hd₂ : rsLigeroEvalDoomed m hk α q e weights (ligeroPolyEvalQuery m k (z, y₂))
      (List.ofFn fun j : Fin 2 =>
        (bcsExtractOracles decSym defaultSym tr_MT d prf₂.roots j,
         bcsChallenge hFS (z, y₂) prf₂.roots j))) :
    y₁ = y₂ := by
  have hks := rsLigeroPolyEvalIOP_rbrKnowledgeSound m hk hα q e hunique weights
  have hiop₁ := iopVerify_bcsExtractOracles_of_bcsVerify hdec defaultSym hfree hcov₁ hver₁
  have hiop₂ := iopVerify_bcsExtractOracles_of_bcsVerify hdec defaultSym hfree hcov₂ hver₂
  have hrel₁ := hks.extract_of_doomed (z, y₁) _ _ hd₁ hiop₁
  have hrel₂ := hks.extract_of_doomed (z, y₂) _ _ hd₂ hiop₂
  have hor0 : bcsExtractOracles decSym defaultSym tr_MT d prf₁.roots 0 =
      bcsExtractOracles decSym defaultSym tr_MT d prf₂.roots 0 := by
    simp only [bcsExtractOracles, hroot]
  have hp_eq := rsLigeroPolyExtract_eq_of_oracle0_eq α e k (z, y₁) (z, y₂) hor0
  exact hrel₁.2.symm.trans (by rw [hp_eq]; exact hrel₂.2)

end PolynomialEvalIOP

end Cslib.Crypto.Protocols
