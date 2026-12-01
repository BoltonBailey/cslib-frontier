/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Crypto.Protocols.FAEST.Conversion
import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeSoundness
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import Mathlib.Algebra.CharP.Two

/-!
# Clients and boundary regressions for `VOLE.HigherDegreeSoundness`

Exercises `Cslib.Crypto.Protocols.VOLE.HigherDegreeSoundness` through ordinary `module` imports:
* discharges challenge-embedding injectivity `hinj` for `BinaryField 4` directly from
  `faestChallengeF_injective_of_linearIndependent` and `(BinaryField.basis ...).linearIndependent`;
* verifies honest completeness (`qsScalarBatchCheckRel_complete`) at degree `d_zk = 9` over
  `BinaryField 4`;
* instantiates `qsScalarBatchCheckRel_voleithSoundnessError` at `d_zk = 9` and composes it with
  `voleithMultiVerifyROM_sound_bound` to obtain a non-vacuous `< 1` multi-verify failure bound;
* tests boundary regressions (over `BinaryField 1`, degree `9` already yields a vacuous bound `≥ 1`;
  a constant-zero basis fails injectivity).

Note: `deg9Selector` and `twoBitConstraints` form a finite 2-bit truth-table selector witness
constructed solely to establish non-vacuity of the `hdeg`/`hEncode` hypotheses, not a full
cryptographic constraint system. Likewise, the `14 / 16 < 1` bound over `BinaryField 4` uses
toy single-repetition counts (`d = 4`, `m = 1`, `Q_leaf = 8`, `Q_FS = 0`, `t = 4`, `d_zk = 9`)
for numerical non-vacuity rather than cryptographic parameter sizing.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.VOLEHigherDegreeSoundness

open Cslib Cslib.Crypto.FAEST Cslib.Crypto.Protocols.VOLE
open Cslib.OracleComp (IsCostBounded)
open Cslib.Probability
open scoped ENNReal NNReal

private noncomputable def beta4 : Fin 4 → BinaryField 4 :=
  BinaryField.basis (w := 4) (by decide)

private theorem faestChallengeF_beta4_injective :
    Function.Injective (faestChallengeF beta4) :=
  faestChallengeF_injective_of_linearIndependent
    (BinaryField.basis (w := 4) (by decide)).linearIndependent

private noncomputable def betaW1 : Fin 1 → BinaryField 4 :=
  fun _ => 1

private def wirePos2 : Fin 2 → Fin 1 → Fin 4 :=
  fun i _ => ⟨i.val, by omega⟩

private theorem liftBitBlocks_betaW1_apply (bs : BitString 4) (i : Fin 2) :
    liftBitBlocks betaW1 wirePos2 bs i =
      BitString.bitVal (BinaryField 4) (bs ⟨i.val, by omega⟩) := by
  simp [liftBitBlocks, betaW1, wirePos2]

private theorem liftBitBlocks_betaW1_eq (bs : BitString 4) :
    liftBitBlocks betaW1 wirePos2 bs =
      fun i : Fin 2 =>
        BitString.bitVal (BinaryField 4)
          (if i = 0 then bs ⟨0, by decide⟩ else bs ⟨1, by decide⟩) := by
  funext i
  rw [liftBitBlocks_betaW1_apply]
  fin_cases i <;> rfl

private noncomputable def bitMatch (i : Fin 2) (b : Bool) : MvPolynomial (Fin 2) (BinaryField 4) :=
  if b then MvPolynomial.X i else 1 + MvPolynomial.X i

private theorem totalDegree_bitMatch_le (i : Fin 2) (b : Bool) :
    (bitMatch i b).totalDegree ≤ 1 := by
  cases b with
  | false =>
    simp only [bitMatch, Bool.false_eq_true, ↓reduceIte]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp) (MvPolynomial.totalDegree_X i).le)
  | true =>
    simp [bitMatch, MvPolynomial.totalDegree_X]

private noncomputable def deg9Selector (b0 b1 : Bool) : MvPolynomial (Fin 2) (BinaryField 4) :=
  bitMatch 0 b0 * bitMatch 1 b1 * (1 + MvPolynomial.X 0 + MvPolynomial.X 0 ^ 7)

private theorem totalDegree_deg9Selector_le (b0 b1 : Bool) :
    (deg9Selector b0 b1).totalDegree ≤ 9 := by
  have h1 : (bitMatch 0 b0 * bitMatch 1 b1).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_bitMatch_le 0 b0) (totalDegree_bitMatch_le 1 b1))
  have hpow : (MvPolynomial.X (R := BinaryField 4) (0 : Fin 2) ^ 7).totalDegree ≤ 7 := by
    have hp := MvPolynomial.totalDegree_pow (MvPolynomial.X (R := BinaryField 4) (0 : Fin 2)) 7
    exact hp.trans (by rw [MvPolynomial.totalDegree_X])
  have h2 : ((1 : MvPolynomial (Fin 2) (BinaryField 4)) +
      MvPolynomial.X 0 + MvPolynomial.X 0 ^ 7).totalDegree ≤ 7 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le
        ((MvPolynomial.totalDegree_add _ _).trans
          (max_le (by simp) ((MvPolynomial.totalDegree_X (0 : Fin 2)).le.trans (by decide))))
        hpow)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)

private theorem eval_deg9Selector (x0 x1 b0 b1 : Bool) :
    MvPolynomial.eval
        (fun i : Fin 2 => BitString.bitVal (BinaryField 4) (if i = 0 then x0 else x1))
        (deg9Selector b0 b1) =
      if x0 = b0 ∧ x1 = b1 then 1 else 0 := by
  have h2 : (1 : BinaryField 4) + 1 = 0 := one_add_one_eq_two.trans CharTwo.two_eq_zero
  have hx01 :
      1 + BitString.bitVal (BinaryField 4) x0 + BitString.bitVal (BinaryField 4) x0 ^ 7 = 1 := by
    cases x0 <;> simp [h2]
  have hm0 :
      MvPolynomial.eval
          (fun i : Fin 2 => BitString.bitVal (BinaryField 4) (if i = 0 then x0 else x1))
          (bitMatch 0 b0) = if x0 = b0 then 1 else 0 := by
    cases x0 <;> cases b0 <;> simp [bitMatch, h2]
  have hm1 :
      MvPolynomial.eval
          (fun i : Fin 2 => BitString.bitVal (BinaryField 4) (if i = 0 then x0 else x1))
          (bitMatch 1 b1) = if x1 = b1 then 1 else 0 := by
    cases x1 <;> cases b1 <;> simp [bitMatch, h2]
  simp only [deg9Selector, map_mul, map_add, map_pow, map_one, MvPolynomial.eval_X, Fin.isValue]
  rw [hm0, hm1]
  simp only [ite_true, hx01, mul_one]
  cases x0 <;> cases b0 <;> cases x1 <;> cases b1 <;> simp

private def bitPairOfIdx4 : Fin 4 → Bool × Bool
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, false)
  | 3 => (true, true)

private def idx4OfBitPair (b0 b1 : Bool) : Fin 4 :=
  match b0, b1 with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

private theorem bitPairOfIdx4_idx4OfBitPair (b0 b1 : Bool) :
    bitPairOfIdx4 (idx4OfBitPair b0 b1) = (b0, b1) := by
  cases b0 <;> cases b1 <;> rfl

-- Toy 2-bit relation and selector polynomial family (`deg9Selector`) used strictly as a finite
-- non-vacuity witness for `hdeg` and `hEncode`.
private def twoBitRel : Unit → Bool × Bool → Bool
  | (), p => p.1 && p.2

private def decTwoBit (bs : BitString 4) : Bool × Bool :=
  (bs ⟨0, by decide⟩, bs ⟨1, by decide⟩)

private noncomputable def twoBitConstraints (_ : Unit) (j : Fin 4) :
    MvPolynomial (Fin 2) (BinaryField 4) :=
  let p := bitPairOfIdx4 j
  if twoBitRel () p = false then deg9Selector p.1 p.2 else 0

private theorem twoBitConstraints_deg : ∀ stmt j, (twoBitConstraints stmt j).totalDegree ≤ 9 := by
  intro stmt j
  dsimp only [twoBitConstraints]
  split_ifs
  · exact totalDegree_deg9Selector_le _ _
  · simp

private theorem twoBitConstraints_encode :
    ∀ stmt raw, twoBitRel stmt (decTwoBit raw) = false →
      ∃ j : Fin 4,
        MvPolynomial.eval (liftBitBlocks betaW1 wirePos2 raw) (twoBitConstraints stmt j) ≠ 0 := by
  intro stmt raw hfalse
  let j := idx4OfBitPair (raw ⟨0, by decide⟩) (raw ⟨1, by decide⟩)
  refine ⟨j, ?_⟩
  have hrel : twoBitRel () (bitPairOfIdx4 j) = false := by
    simpa [j, bitPairOfIdx4_idx4OfBitPair, twoBitRel, decTwoBit] using hfalse
  simp only [twoBitConstraints, hrel, ↓reduceIte, liftBitBlocks_betaW1_eq, eval_deg9Selector]
  rw [bitPairOfIdx4_idx4OfBitPair]
  simp

-- Positive degree-`9` completeness witness on `BinaryField 4`: when `dCorr + u` opens to
-- `(true, true)`, `twoBitConstraints ()` vanishes and `qsScalarBatchCheckRel_complete` accepts
-- every challenge `delta : BinaryField 4 × BinaryField 4`.
example (rows : Fin (2 ^ 4) → BitString 4) (dCorr : BitString 4)
    (h11 :
      ((dCorr + (convertExpandedRows 4 rows).u) ⟨0, by decide⟩) = true ∧
      ((dCorr + (convertExpandedRows 4 rows).u) ⟨1, by decide⟩) = true)
    (delta : BinaryField 4 × BinaryField 4) :
    qsScalarBatchCheckRel 9 (BinaryField.equivFin (w := 4) (by decide)) beta4 betaW1 wirePos2
        twoBitConstraints ()
        (convertExpandedRows 4
          (verifierRows rows (BinaryField.equivFin (w := 4) (by decide) delta.1))).columns
        dCorr
        (honestQSPreMsg 9 beta4 betaW1 wirePos2 twoBitConstraints () rows dCorr)
        delta = true := by
  refine qsScalarBatchCheckRel_complete 9 (BinaryField.equivFin (w := 4) (by decide)) beta4 betaW1
    wirePos2 twoBitConstraints twoBitConstraints_deg () rows dCorr (fun j => ?_) delta
  dsimp only [twoBitConstraints]
  split_ifs with hfalse
  · rw [liftBitBlocks_betaW1_eq, eval_deg9Selector, h11.1, h11.2]
    rcases hp : bitPairOfIdx4 j with ⟨b0, b1⟩
    cases b0 <;> cases b1 <;> simp_all [twoBitRel]
  · simp

private theorem voleithKSBound_binary4_lt_one :
    (voleithKSBound 4 128 (8 + 1 * (2 ^ 4 - 1)) (0 + 1)
      ((4 : ℝ≥0) / (Fintype.card (BinaryField 4) : ℝ≥0) +
        (9 : ℝ≥0) / (Fintype.card (BinaryField 4) : ℝ≥0)) : ℝ≥0∞) < 1 := by
  rw [ENNReal.coe_lt_one_iff, BinaryField.card (w := 4) (by decide)]
  unfold voleithKSBound
  have hnum_le : ((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) *
      (((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) + (2 ^ 4 : ℝ≥0) * ((0 + 1 : ℕ) : ℝ≥0)) ≤ 2 ^ 10 := by
    norm_num
  have hdiv : (((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) *
      (((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) + (2 ^ 4 : ℝ≥0) * ((0 + 1 : ℕ) : ℝ≥0))) /
        (2 ^ 128 : ℝ≥0) ≤ 1 / 16 := by
    have hpow2 : (2 ^ 128 : ℝ≥0) = (2 ^ 10 : ℝ≥0) * 16 * (2 ^ 114 : ℝ≥0) := by
      have : (16 : ℝ≥0) = 2 ^ 4 := by norm_num
      rw [this, ← pow_add, ← pow_add]
    have hden_pos : (0 : ℝ≥0) < (2 ^ 128 : ℝ≥0) := pow_pos (by norm_num) 128
    rw [div_le_iff₀ hden_pos]
    calc
      ((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) *
          (((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) + (2 ^ 4 : ℝ≥0) * ((0 + 1 : ℕ) : ℝ≥0))
        ≤ (2 ^ 10 : ℝ≥0) := hnum_le
      _ ≤ (2 ^ 10 : ℝ≥0) * (2 ^ 114 : ℝ≥0) :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      _ = (1 / 16 : ℝ≥0) * ((2 ^ 10 : ℝ≥0) * 16 * (2 ^ 114 : ℝ≥0)) := by ring
      _ = (1 / 16 : ℝ≥0) * (2 ^ 128 : ℝ≥0) := by rw [← hpow2]
  calc
    (((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) *
        (((8 + 1 * (2 ^ 4 - 1) : ℕ) : ℝ≥0) + (2 ^ 4 : ℝ≥0) * ((0 + 1 : ℕ) : ℝ≥0))) /
          (2 ^ 128 : ℝ≥0) +
      ((0 + 1 : ℕ) : ℝ≥0) * ((4 : ℝ≥0) / ((2 ^ 4 : ℕ) : ℝ≥0) + (9 : ℝ≥0) / ((2 ^ 4 : ℕ) : ℝ≥0))
      ≤ 1 / 16 + 1 * (4 / 16 + 9 / 16) := by
          gcongr
          · norm_num
          · norm_num
          · norm_num
    _ = 14 / 16 := by norm_num
    _ < 1 := by norm_num

-- Instantiates `qsScalarBatchCheckRel_voleithSoundnessError` at `d_zk = 9` over `BinaryField 4`
-- and composes with `voleithMultiVerifyROM_sound_bound` to obtain a strict `< 1` failure bound
-- on toy counts (`d = 4`, `m = 1`, `Q_leaf = 8`, `Q_FS = 0`).
example {α : Type}
    (expand : BitString 4 → BitString 4)
    (A : ProbOracleComp
      (VOLEITHMultiVerifySpec 4 4 128 4 Unit ℕ ℕ (Fin 4 → Fin 9 → BinaryField 4)
        (BinaryField 4 × BinaryField 4)) α)
    (hm : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) A 1)
    (hleaf : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithLeafCost)) A 8)
    (hfs : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithFSCost)) A 0) :
    let idxOfC := BinaryField.equivFin (w := 4) (by decide)
    let checkRel := qsScalarBatchCheckRel 9 idxOfC beta4 betaW1 wirePos2 twoBitConstraints
    ((ProbOracleComp.runWith
        (voleithMultiVerifyHandler expand decTwoBit
          (fun delta : BinaryField 4 × BinaryField 4 => idxOfC delta.1) twoBitRel checkRel)
        A (([], []), false)).map fun (_, _, bad) => bad) true < 1 := by
  let idxOfC := BinaryField.equivFin (w := 4) (by decide)
  let checkRel := qsScalarBatchCheckRel 9 idxOfC beta4 betaW1 wirePos2 twoBitConstraints
  have hinj : Function.Injective (fun c : BinaryField 4 => faestChallengeF beta4 (idxOfC c)) :=
    faestChallengeF_beta4_injective.comp idxOfC.injective
  have hSound :
      VOLEITHSoundnessError decTwoBit (fun delta : BinaryField 4 × BinaryField 4 => idxOfC delta.1)
        twoBitRel checkRel
        ((4 : ℝ≥0) / (Fintype.card (BinaryField 4) : ℝ≥0) +
          (9 : ℝ≥0) / (Fintype.card (BinaryField 4) : ℝ≥0)) :=
    qsScalarBatchCheckRel_voleithSoundnessError 9 decTwoBit twoBitRel idxOfC beta4 hinj betaW1
      wirePos2 twoBitConstraints twoBitConstraints_deg twoBitConstraints_encode
  have hle := voleithMultiVerifyROM_sound_bound expand decTwoBit
    (fun delta : BinaryField 4 × BinaryField 4 => idxOfC delta.1) twoBitRel checkRel hSound A
    hm hleaf hfs
  exact lt_of_le_of_lt hle voleithKSBound_binary4_lt_one

-- Boundary regression: with `|F| = |C_qs| = 2`, the bound `t / |F| + 9 / |C_qs|` is at least `1`
-- for every `t`, so `qsScalarBatchCheckRel_voleithSoundnessError` gives a vacuous bound there.
example (t : ℕ) :
    1 ≤ (t : ℝ≥0) / (Fintype.card (BinaryField 1) : ℝ≥0) +
      (9 : ℝ≥0) / (Fintype.card (BinaryField 1) : ℝ≥0) := by
  rw [BinaryField.card (w := 1) (by decide)]
  have h9 : (1 : ℝ≥0) ≤ (9 : ℝ≥0) / ((2 ^ 1 : ℕ) : ℝ≥0) := by
    rw [le_div_iff₀ (by positivity)]
    norm_num
  exact le_add_of_nonneg_of_le (by positivity) h9

-- Boundary regression: a degenerate zero basis `beta = 0` collapses `faestChallengeF` and fails
-- injectivity (`LinearIndependent (ZMod 2) beta` in
-- `faestChallengeF_injective_of_linearIndependent` cannot be dropped).
example :
    ¬ Function.Injective (faestChallengeF (fun _ : Fin 4 => (0 : BinaryField 4))) := by
  intro hinj
  have h01 : (0 : Fin (2 ^ 4)) = (1 : Fin (2 ^ 4)) := hinj (by simp [faestChallengeF])
  exact absurd h01 (by decide)

end CslibFrontierTests.Crypto.VOLEHigherDegreeSoundness
