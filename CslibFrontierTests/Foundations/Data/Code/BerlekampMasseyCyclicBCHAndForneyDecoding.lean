/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding
meta import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ErasureDecoding
meta import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.FieldTheory.Finite.ConjugateRoots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `BerlekampMasseyCyclicBCHAndForneyDecoding`

Strict `module` client tests verifying:
* zero `Real` and zero `Complex` dependencies (`assert_not_exists Real`,
  `assert_not_exists Complex`);
* direct `rfl`/`decide +kernel` computable `berlekampMasseyLFSR` evaluations on `ZMod 2`,
  `ZMod 7`, and `ℚ`, plus symbolic witnesses over `ZMod 2` and `ℚ` (Fibonacci) exercising
  `massey_length_lower_bound`, `bmStep_len_eq`, `berlekampMasseyLFSR_generates_and_minimal`, both
  directions of `berlekampMasseyLFSR_unique_iff`, and `seqHankelMatrix_rank_eq_bmLen`;
* the shortened run for binary BCH codes: agreement with the full run, a sequence without the
  squaring relation on which they differ, and the locator of any set of at most `t` errors;
* fixed-width synthesis at capacity, with spare space, on overflow and at zero capacity;
* a selection with a repeated error location and an omitted error over `ZMod 7`;
* the coefficient order and zero padding of the length-three generator matrix over ℕ;
* public `polyToWordF_wordToPolyF` / `wordToPolyF_polyToWordF` round-trip identities, Prange's
  cyclic `[7, 4, 3]_2` Hamming code, reciprocal `[7, 3, 4]_2` simplex dual, separable generating
  idempotent existence at `n = 7` over `ZMod 2`, and failure at `n = 2` over `ZMod 2`;
* `[17, 9, 5]_2` Hartmann–Tzeng > coprime BCH and `[21, 7, 8]_2` Roos > coprime Hartmann–Tzeng
  strict separation witnesses (including direct `bch_cyclic_minWeight_bound` /
  `hartmann_tzeng_cyclic_minWeight_bound` alignment and concrete characteristic-`2` extension-field
  non-vacuity and sharpness witnesses) plus a direct `bch_cyclic_minWeight_bound` check over
  `ZMod 7`;
* direct `decide +kernel` computable `bmForneyDecode` evaluations on `ZMod 7` (`2`-error, `e = 0`,
  and `t = 0`), `ZMod 2` (`CharP 2`), and `ℚ`, plus concrete `2`-error decoding witnesses for
  `bch_key_equation_unique_up_to_unit`, `sugiyamaKeySolve_eq_locator_evaluator`, and
  `bmForneyDecode_eq_of_weight_le` over 𝔽₈ (`CharP E 2` / `2 = 0`), `ZMod 7`, and `ℚ`;
* direct recovery with a zero locator and an already correct erasure;
* a `2`-error instance of `bmForneyDecode_eq_of_mem_cyclicCodeOfGen` for the length-`6` code of
  multiples of the polynomial of `cwF7` over `ZMod 7`;
* executable mixed recovery at the bound, with a spare check and with only erasures;
* recovery of `cwF7` after shortening and puncturing, with an error and an erasure.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding

open Cslib.Code.BerlekampMasseyBCHForney

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Berlekamp–Massey LFSR synthesis, uniqueness `iff`, and Hankel rank -/

def seqBin7 : ℕ → ZMod 2
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | _ => 0

def seqFibQ : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 => seqFibQ n + seqFibQ (n + 1)

def seqFibF7 : ℕ → ZMod 7
  | 0 => 0
  | 1 => 1
  | n + 2 => seqFibF7 n + seqFibF7 (n + 1)

theorem bm_seqBin7_len1_rfl :
    (berlekampMasseyLFSR seqBin7 1).len = 1 :=
  rfl

theorem bm_seqBin7_direct_eval :
    (berlekampMasseyLFSR seqBin7 1).len = 1 ∧
      (berlekampMasseyLFSR seqBin7 5).len = 3 ∧
      (berlekampMasseyLFSR seqBin7 7).len = 3 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 0 = 1 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 1 = 0 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 2 = 1 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 3 = 1 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 4 = 0 := by
  decide +kernel

-- The first seven symbols need exactly three stages. A spare slot stays zero.
example :
    boundedBerlekampMassey 3 seqBin7 7 = some ⟨3, #v[1, 0, 1, 1]⟩ ∧
    boundedBerlekampMassey 4 seqBin7 7 = some ⟨3, #v[1, 0, 1, 1, 0]⟩ ∧
    boundedBerlekampMassey 0 (fun _ => (0 : ZMod 2)) 4 = some ⟨0, #v[1]⟩ := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [boundedBerlekampMassey_eq, ite_eq_left (by decide +kernel),
      Option.some.injEq, LFSRBuffer.mk.injEq]
    decide +kernel

/-- The sequence `1, 1, 0, 1, 1, 0, …`, for which `s (2 * j + 1) = s j ^ 2`. -/
def seqSquares : ℕ → ZMod 2 := fun j => if j % 3 = 2 then 0 else 1

example : binaryBerlekampMasseyRun seqSquares 3 = berlekampMasseyRun seqSquares 6 :=
  binaryBerlekampMasseyRun_eq (by decide)

/-- Three steps of the shortened run find the register `1 + X + X ^ 2` of length 2. -/
example :
    let R := (binaryBerlekampMasseyRun seqSquares 3).cur
    R.len = 2 ∧ R.conn 0 = 1 ∧ R.conn 1 = 1 ∧ R.conn 2 = 1 := by
  decide +kernel

/-- The relation is needed: on `0, 1` the skipped step has a nonzero discrepancy. -/
example :
    (binaryBerlekampMasseyRun (fun j => if j = 1 then (1 : ZMod 2) else 0) 1).cur.len = 0 ∧
      (berlekampMasseyRun (fun j => if j = 1 then (1 : ZMod 2) else 0) 2).cur.len = 2 := by
  decide +kernel

/-- Any set of at most `t` errors in the zero word is located. -/
example {F : Type} [Field F] [DecidableEq F] [CharP F 2] {n t : ℕ} (loc : Fin n → F)
    (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc) (S : Finset (Fin n))
    (hS : cyclicWordWeight (fun i => if i ∈ S then (1 : F) else 0) ≤ t) :
    (binaryBerlekampMasseyRun
        (fun j => ∑ i, (0 + fun i => if i ∈ S then (1 : F) else 0) i * loc i ^ (1 + j))
        t).cur.connectionPoly = bchErrorLocator loc (fun i => if i ∈ S then (1 : F) else 0) :=
  (binaryBerlekampMasseyRun_eq_locator loc hne hinj t (fun j => by simp) hS
    (fun i => by simp) fun _ _ => rfl).2

example : ¬ ∃ R : LFSRConfig (ZMod 2), R.len ≤ 2 ∧ GeneratesSeqPrefix R seqBin7 7 :=
  (boundedBerlekampMassey_eq_none_iff 2 seqBin7 7).mp
    (by rw [boundedBerlekampMassey_eq, ite_eq_right (by decide +kernel)])

theorem bm_seqFibF7_direct_eval :
    (berlekampMasseyLFSR seqFibF7 6).len = 2 ∧
      (berlekampMasseyLFSR seqFibF7 6).conn 0 = 1 ∧
      (berlekampMasseyLFSR seqFibF7 6).conn 1 = -1 ∧
      (berlekampMasseyLFSR seqFibF7 6).conn 2 = -1 ∧
      (berlekampMasseyLFSR seqFibF7 6).conn 3 = 0 := by
  decide +kernel

theorem bm_seqFibQ_direct_eval :
    (berlekampMasseyLFSR seqFibQ 6).len = 2 ∧
      (berlekampMasseyLFSR seqFibQ 6).conn 1 = -1 ∧
      (berlekampMasseyLFSR seqFibQ 6).conn 2 = -1 := by
  decide +kernel

theorem bm_seqBin7_eval :
    (berlekampMasseyLFSR seqBin7 5).len = 3 ∧
      (berlekampMasseyLFSR seqBin7 7).len = 3 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 1 = 0 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 2 = 1 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 3 = 1 ∧
      (berlekampMasseyLFSR seqBin7 1).len = 1 := by
  have hlen1 : (berlekampMasseyLFSR seqBin7 1).len = 1 := by
    have hstep := bmStep_len_eq seqBin7 0
    have hd0 : lfsrDiscrepancy (berlekampMasseyLFSR seqBin7 0) seqBin7 0 ≠ 0 := by
      simp only [berlekampMasseyLFSR, berlekampMasseyRun, bmInitState, lfsrDiscrepancy, seqBin7]
      decide
    rw [ite_eq_right hd0] at hstep
    exact hstep.trans (by decide)
  let R3 : LFSRConfig (ZMod 2) :=
    ⟨3, fun j => if j = 0 ∨ j = 2 ∨ j = 3 then 1 else 0, by decide, fun j hj => by
      rw [ite_eq_right (by omega)]⟩
  have hR3_gen : GeneratesSeqPrefix R3 seqBin7 7 := by
    intro m hm1 hm2
    change 3 ≤ m at hm1
    have hcases : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp only [R3, lfsrDiscrepancy, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, seqBin7] <;> decide
  have hlen5 : (berlekampMasseyLFSR seqBin7 5).len = 3 := by
    have hle5 : (berlekampMasseyLFSR seqBin7 5).len ≤ 3 :=
      (berlekampMasseyLFSR_generates_and_minimal seqBin7 5).right.right R3
        (fun m h1 h2 => hR3_gen m h1 (by omega))
    have hge5 : 3 ≤ (berlekampMasseyLFSR seqBin7 5).len := by
      let R2 : LFSRConfig (ZMod 2) :=
        ⟨2, fun j => if j ≤ 2 then 1 else 0, by decide, fun j hj => by
          rw [ite_eq_right (by omega)]⟩
      have hgen4 : GeneratesSeqPrefix R2 seqBin7 4 := by
        intro m hm1 hm2
        change 2 ≤ m at hm1
        have hcases : m = 2 ∨ m = 3 := by omega
        rcases hcases with rfl | rfl <;>
          simp only [R2, lfsrDiscrepancy, Finset.sum_range_succ, Finset.range_zero,
            Finset.sum_empty, seqBin7] <;> decide
      have hdisc4 : lfsrDiscrepancy R2 seqBin7 4 ≠ 0 := by
        simp only [R2, lfsrDiscrepancy, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, seqBin7]
        decide
      exact massey_length_lower_bound R2 (berlekampMasseyLFSR seqBin7 5) seqBin7 4 (by decide)
        hgen4 hdisc4 (berlekampMasseyLFSR_generates_and_minimal seqBin7 5).right.left
    exact le_antisymm hle5 hge5
  have hlen7 : (berlekampMasseyLFSR seqBin7 7).len = 3 := by
    have hle := (berlekampMasseyLFSR_generates_and_minimal seqBin7 7).right.right R3 hR3_gen
    have hge : (berlekampMasseyLFSR seqBin7 5).len ≤ (berlekampMasseyLFSR seqBin7 7).len :=
      (berlekampMasseyLFSR_generates_and_minimal seqBin7 5).right.right _
        (fun m h1 h2 => (berlekampMasseyLFSR_generates_and_minimal seqBin7 7).right.left m h1
          (by omega))
    change (berlekampMasseyLFSR seqBin7 7).len ≤ 3 at hle
    omega
  have huniq := (berlekampMasseyLFSR_unique_iff seqBin7 7).mpr (by omega) R3 hlen7.symm hR3_gen
  refine ⟨hlen5, hlen7, ?_, ?_, ?_, hlen1⟩
  · rw [← huniq 1]; decide
  · rw [← huniq 2]; decide
  · rw [← huniq 3]; decide

theorem bm_seqFibQ_eval :
    (berlekampMasseyLFSR seqFibQ 6).len = 2 ∧
      (berlekampMasseyLFSR seqFibQ 6).conn 1 = -1 ∧
      (berlekampMasseyLFSR seqFibQ 6).conn 2 = -1 := by
  let Rfib : LFSRConfig ℚ :=
    ⟨2, fun j => if j = 0 then 1 else if j ≤ 2 then -1 else 0, by decide, fun j hj => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  have hgen : GeneratesSeqPrefix Rfib seqFibQ 6 := by
    intro m hm1 hm2
    change 2 ≤ m at hm1
    have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp only [Rfib, lfsrDiscrepancy, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty] <;> norm_num [seqFibQ]
  have hle : (berlekampMasseyLFSR seqFibQ 6).len ≤ 2 :=
    (berlekampMasseyLFSR_generates_and_minimal seqFibQ 6).right.right Rfib hgen
  have hge : 2 ≤ (berlekampMasseyLFSR seqFibQ 6).len := by
    let R0 : LFSRConfig ℚ :=
      ⟨0, fun j => if j = 0 then 1 else 0, by decide, fun j hj => by rw [ite_eq_right (by omega)]⟩
    have hgen1 : GeneratesSeqPrefix R0 seqFibQ 1 := by
      intro m hm1 hm2
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [R0, lfsrDiscrepancy, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [seqFibQ]
    have hdisc1 : lfsrDiscrepancy R0 seqFibQ 1 ≠ 0 := by
      simp only [R0, lfsrDiscrepancy, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [seqFibQ]
    exact massey_length_lower_bound R0 (berlekampMasseyLFSR seqFibQ 6) seqFibQ 1 (by decide)
      hgen1 hdisc1 (fun m h1 h2 =>
        (berlekampMasseyLFSR_generates_and_minimal seqFibQ 6).right.left m h1 (by omega))
  have hlen : (berlekampMasseyLFSR seqFibQ 6).len = 2 := le_antisymm hle hge
  have huniq := (berlekampMasseyLFSR_unique_iff seqFibQ 6).mpr (by omega) Rfib hlen.symm hgen
  refine ⟨hlen, ?_, ?_⟩
  · rw [← huniq 1]; decide
  · rw [← huniq 2]; decide

theorem bm_witnesses_bin_and_fib :
    (seqHankelMatrix seqBin7 4 4).rank = 3 ∧
      (seqHankelMatrix seqFibQ 3 4).rank = 2 ∧
      (berlekampMasseyLFSR seqFibQ 6).len ≤ 6 := by
  have hbin := bm_seqBin7_eval
  have hfib := bm_seqFibQ_eval
  have hrank_bin : (seqHankelMatrix seqBin7 4 4).rank = 3 := by
    have hr := seqHankelMatrix_rank_eq_bmLen seqBin7 7 4 (by rw [hbin.right.left]; decide)
      (by rw [hbin.right.left]; decide)
    simpa only [hbin.right.left] using hr
  have hrank_fib : (seqHankelMatrix seqFibQ 3 4).rank = 2 := by
    have hr := seqHankelMatrix_rank_eq_bmLen seqFibQ 6 3 (by rw [hfib.left]; decide)
      (by rw [hfib.left]; decide)
    simpa only [hfib.left] using hr
  exact ⟨hrank_bin, hrank_fib, (berlekampMasseyLFSR_generates_and_minimal seqFibQ 6).left⟩

theorem bm_uniqueness_dichotomy_witness :
    (∀ R' : LFSRConfig (ZMod 2), R'.len = (berlekampMasseyLFSR seqBin7 7).len →
      GeneratesSeqPrefix R' seqBin7 7 →
      ∀ j : ℕ, R'.conn j = (berlekampMasseyLFSR seqBin7 7).conn j) ∧
      ¬ (∀ R' : LFSRConfig (ZMod 2), R'.len = (berlekampMasseyLFSR seqBin7 5).len →
        GeneratesSeqPrefix R' seqBin7 5 →
        ∀ j : ℕ, R'.conn j = (berlekampMasseyLFSR seqBin7 5).conn j) := by
  have h7 : (berlekampMasseyLFSR seqBin7 7).len = 3 := bm_seqBin7_eval.right.left
  have h5 : (berlekampMasseyLFSR seqBin7 5).len = 3 := bm_seqBin7_eval.left
  refine ⟨(berlekampMasseyLFSR_unique_iff seqBin7 7).mpr (by omega), ?_⟩
  rw [berlekampMasseyLFSR_unique_iff seqBin7 5]
  omega

/-! ### 2. Generator rows, `[7, 4, 3]_2` Hamming code, simplex dual and idempotents -/

-- Unequal coefficients check the order. The second row needs a leading zero
-- even though truncated subtraction gives 0 at its first column.
open Polynomial in
private example :
    let g : ℕ[X] := 1 + C 2 * X
    ∃ i j : Fin (3 - g.natDegree), i.val = 0 ∧ j.val = 1 ∧
      cyclicGeneratorMatrix 3 g i = ![1, 2, 0] ∧ cyclicGeneratorMatrix 3 g j = ![0, 1, 2] := by
  intro g
  have hd : g.natDegree = 1 := by simp [g]
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl, rfl, ?_⟩
  constructor <;> funext k <;> fin_cases k <;>
    simp [cyclicGeneratorMatrix, g, coeff_X, coeff_one]

noncomputable def ham7GenPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 3 + Polynomial.X + 1

/-- Public round-trip identities between words in `Fin 7 → ZMod 2` and polynomials mod `X^7 - 1`. -/
public theorem polyToWordF_roundtrip_witness (c : Fin 7 → ZMod 2)
    (p : Polynomial (ZMod 2)) :
    polyToWordF 7 (wordToPolyF c) = c ∧
      wordToPolyF (polyToWordF 7 p) = p %ₘ (Polynomial.X ^ 7 - 1) :=
  ⟨polyToWordF_wordToPolyF (by decide) c, wordToPolyF_polyToWordF (by decide) p⟩

theorem ham7_cyclic_dual_and_idempotents :
    ham7GenPoly.Monic ∧
      ham7GenPoly ∣ (Polynomial.X ^ 7 - 1) ∧
      IsCyclicSubmodule (cyclicCodeOfGen 7 ham7GenPoly) ∧
      Module.finrank (ZMod 2) (cyclicCodeOfGen 7 ham7GenPoly) = 4 ∧
      Module.finrank (ZMod 2) (cyclicDualSubmodule (cyclicCodeOfGen 7 ham7GenPoly)) = 3 ∧
      (∃! e : Polynomial (ZMod 2), IsCyclicGenIdempotent 7 ham7GenPoly e) ∧
      ¬ (∀ g : Polynomial (ZMod 2), g.Monic → g ∣ (Polynomial.X ^ 2 - 1) →
        ∃ e : Polynomial (ZMod 2), IsCyclicGenIdempotent 2 g e) := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [← Polynomial.C_ofNat, hz, map_zero]
  have hdeg : ham7GenPoly.natDegree = 3 := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      simp only [ham7GenPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_one, ite_eq_right (by omega : k ≠ 3), ite_eq_right (by omega : k ≠ 1),
        ite_eq_right (by omega : k ≠ 0), add_zero]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp only [ham7GenPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_one]
      decide
  have hmon : ham7GenPoly.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp only [ham7GenPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
    decide
  have hdvd : ham7GenPoly ∣ (Polynomial.X ^ 7 - 1) := by
    set X := (Polynomial.X : Polynomial (ZMod 2))
    refine ⟨X ^ 4 + X ^ 2 + X + 1, ?_⟩
    apply sub_eq_zero.mp
    calc X ^ 7 - 1 - ham7GenPoly * (X ^ 4 + X ^ 2 + X + 1)
        = (2 : Polynomial (ZMod 2)) * (-(X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) := by
            dsimp only [ham7GenPoly, X]; ring
      _ = 0 := by rw [h2, zero_mul]
  have hfin : Module.finrank (ZMod 2) (cyclicCodeOfGen 7 ham7GenPoly) = 4 := by
    rw [finrank_cyclicCodeOfGen 7 ham7GenPoly hmon.ne_zero, hdeg]
  have hcyc : IsCyclicSubmodule (cyclicCodeOfGen 7 ham7GenPoly) :=
    isCyclicSubmodule_cyclicCodeOfGen hdvd
  have hdual :
      Module.finrank (ZMod 2) (cyclicDualSubmodule (cyclicCodeOfGen 7 ham7GenPoly)) = 3 := by
    obtain ⟨hrm, _, hrdeg, hreq⟩ :=
      cyclicDualSubmodule_eq_reciprocal (by decide) ham7GenPoly hmon hdvd
    rw [hreq, finrank_cyclicCodeOfGen 7 _ hrm.ne_zero, hrdeg, hdeg]
  have hidem7 : ∃! e : Polynomial (ZMod 2), IsCyclicGenIdempotent 7 ham7GenPoly e :=
    existsUnique_cyclicGenIdempotent_of_ne_zero (by decide) (by decide) ham7GenPoly hmon hdvd
  have hfail2 : ¬ (∀ g : Polynomial (ZMod 2), g.Monic → g ∣ (Polynomial.X ^ 2 - 1) →
      ∃ e : Polynomial (ZMod 2), IsCyclicGenIdempotent 2 g e) := by
    rw [forall_exists_cyclicGenIdempotent_iff (by decide)]
    decide
  exact ⟨hmon, hdvd, hcyc, hfin, hdual, hidem7, hfail2⟩

/-! ### 3. `[17, 9, 5]_2`, `[21, 7, 8]_2`, and direct BCH bound witness -/

private theorem two_eq_zero_of_zmod2_hom_test {E : Type} [Ring E] (ι : ZMod 2 →+* E) :
    (2 : E) = 0 := by
  rw [← map_ofNat ι 2, show (2 : ZMod 2) = 0 by decide, map_zero]

private theorem isPrimitiveRootOfOrder_of_pow_ne_one_dvd {E : Type*} [Monoid E] {α : E} {n : ℕ}
    (hn : α ^ n = 1) (hd : ∀ d, d ∣ n → d < n → α ^ d ≠ 1) :
    IsPrimitiveRootOfOrder α n :=
  ⟨hn, fun k hk1 hkn hk =>
    hd (Nat.gcd k n) (Nat.gcd_dvd_right k n) (lt_of_le_of_lt (Nat.gcd_le_left n hk1) hkn)
      (orderOf_dvd_iff_pow_eq_one.mp
        (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk) (orderOf_dvd_of_pow_eq_one hn)))⟩

private theorem zmod2_eval₂_sq_eq_zero {E : Type} [CommRing E] (ι : ZMod 2 →+* E)
    {x : E} {p : Polynomial (ZMod 2)} (hx : Polynomial.eval₂ ι x p = 0) :
    Polynomial.eval₂ ι (x ^ 2) p = 0 := by
  simpa using Cslib.eval₂_pow_card_pow_eq_zero ι hx 1

private theorem exists_bin_quot_root {p : Polynomial (ZMod 2)} {n : ℕ}
    (hcoeff : ∃ d : ℕ, 1 ≤ d ∧ p.coeff d ≠ 0) (hdvd : p ∣ Polynomial.X ^ n - 1) :
    ∃ (E : Type) (_ : Field E) (ι : ZMod 2 →+* E) (α : E),
      Polynomial.eval₂ ι α p = 0 ∧ α ^ n = 1 := by
  have hne_top : Ideal.span ({p} : Set (Polynomial (ZMod 2))) ≠ ⊤ := by
    intro htop
    obtain ⟨d, hd1, hcd⟩ := hcoeff
    have hd1_dvd : p ∣ 1 := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top)
    have hle := Polynomial.natDegree_le_of_dvd hd1_dvd one_ne_zero
    have hge := Polynomial.le_natDegree_of_ne_zero hcd
    rw [Polynomial.natDegree_one] at hle
    omega
  obtain ⟨𝔪, h𝔪_max, hle_𝔪⟩ := Ideal.exists_le_maximal _ hne_top
  have : 𝔪.IsMaximal := h𝔪_max
  let E := Polynomial (ZMod 2) ⧸ 𝔪
  let : Field E := Ideal.Quotient.field 𝔪
  let ι : ZMod 2 →+* E := (Ideal.Quotient.mk 𝔪).comp Polynomial.C
  let α : E := Ideal.Quotient.mk 𝔪 Polynomial.X
  have hp_mem : p ∈ 𝔪 := hle_𝔪 (Ideal.subset_span (Set.mem_singleton _))
  have hroot : Polynomial.eval₂ ι α p = 0 := by
    rw [← Polynomial.hom_eval₂ p Polynomial.C (Ideal.Quotient.mk 𝔪) Polynomial.X,
      Polynomial.eval₂_C_X, Ideal.Quotient.eq_zero_iff_mem]
    exact hp_mem
  have hαn : α ^ n = 1 := by
    rcases hdvd with ⟨q, hq⟩
    have h0 : Ideal.Quotient.mk 𝔪 (Polynomial.X ^ n - 1 : Polynomial (ZMod 2)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hq ▸ 𝔪.mul_mem_right q hp_mem)
    rw [map_sub, map_pow, map_one] at h0
    exact sub_eq_zero.mp h0
  exact ⟨E, inferInstance, ι, α, hroot, hαn⟩

theorem gap_and_bch_witnesses :
    Module.finrank (ZMod 2) (cyclicCodeOfGen 17 qr17GenPoly) = 9 ∧
      Module.finrank (ZMod 2) (cyclicCodeOfGen 21 roos21GenPoly) = 7 ∧
      (∀ x ∈ cyclicCodeOfGen 6 ((Polynomial.X - Polynomial.C (3 : ZMod 7)) *
        (Polynomial.X - Polynomial.C (2 : ZMod 7))), x ≠ 0 → 3 ≤ cyclicWordWeight x) ∧
      (∀ {E : Type} [Field E] (ι : ZMod 2 →+* E) {α : E},
        IsPrimitiveRootOfOrder α 17 →
        ∀ b c : ℕ, Nat.Coprime c 17 →
          ¬ (∀ i : ℕ, i < 5 - 1 → Polynomial.eval₂ ι (α ^ (b + i * c)) qr17GenPoly = 0)) ∧
      (∀ {E : Type} [Field E] (ι : ZMod 2 →+* E) {α : E},
        IsPrimitiveRootOfOrder α 21 →
        ∀ b c₁ c₂ δ s : ℕ, 2 ≤ δ → 7 ≤ δ + s →
          Nat.Coprime c₁ 21 → Nat.Coprime c₂ 21 →
          ¬ (∀ i : ℕ, i < δ - 1 → ∀ j : ℕ, j ≤ s →
            Polynomial.eval₂ ι (α ^ (b + i * c₁ + j * c₂)) roos21GenPoly = 0)) := by
  have h17 := qr17CyclicCode_exact_params_and_bch_gap.{0}
  have h21 := roos21CyclicCode_exact_params_and_ht_gap.{0}
  refine ⟨h17.2.2.1, h21.2.2.1, fun x hx hxne => ?_,
    fun {_} _ ι {_} hα b c hcop hall => h17.2.2.2.2.2 ι hα b c hcop fun i hi =>
      hall i (Finset.mem_range.mp hi),
    fun {_} _ ι {_} hα b c₁ c₂ δ s hδ hge hc₁ hc₂ hall =>
      h21.2.2.2.2.2 ι hα b c₁ c₂ δ s hδ hge hc₁ hc₂ fun i hi j hj =>
        hall i (Finset.mem_range.mp hi) j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩
  have hprim : IsPrimitiveRootOfOrder (3 : ZMod 7) 6 := by
    refine ⟨by decide, fun k hk1 hk6 => ?_⟩
    have : ∀ k : Fin 6, 1 ≤ k.val → (3 : ZMod 7) ^ k.val ≠ 1 := by decide
    exact this ⟨k, hk6⟩ hk1
  refine bch_cyclic_minWeight_bound (RingHom.id (ZMod 7)) (by decide) hprim _ 1 1 3
    (by decide) (by decide) (fun i hi => ?_) hx hxne
  have hi2 : i = 0 ∨ i = 1 := by omega
  rcases hi2 with rfl | rfl
  · simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C, RingHom.id_apply, zero_mul, add_zero, pow_one, sub_self, zero_mul]
  · simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C, RingHom.id_apply]
    decide

/-- Non-vacuity and sharpness witness for `qr17CyclicCode_exact_params_and_bch_gap`: over a
concrete characteristic-`2` extension field with a primitive `17`-th root of unity, `qr17GenPoly`
achieves a length-`3` coprime BCH run (`b = 1, c = 7`, BCH bound `4`), while no coprime length-`4`
run exists. -/
theorem qr17_extension_nonvacuity_and_sharpness :
    ∃ (E : Type) (_ : Field E) (ι : ZMod 2 →+* E) (α : E),
      IsPrimitiveRootOfOrder α 17 ∧
      (∀ i : ℕ, i < 4 - 1 → Polynomial.eval₂ ι (α ^ (1 + i * 7)) qr17GenPoly = 0) ∧
      (∀ b c : ℕ, Nat.Coprime c 17 →
        ¬ (∀ i ∈ Finset.range 4, Polynomial.eval₂ ι (α ^ (b + i * c)) qr17GenPoly = 0)) := by
  have h17 := qr17CyclicCode_exact_params_and_bch_gap.{0}
  obtain ⟨E, _, ι, α, hroot, hα17⟩ := exists_bin_quot_root (p := qr17GenPoly)
    ⟨8, by decide, by simp [qr17GenPoly, Polynomial.coeff_one]⟩ h17.2.1
  have hα_ne1 : α ≠ 1 := fun h1 => one_ne_zero (by
    rw [h1] at hroot
    have hev : Polynomial.eval₂ ι (1 : E) qr17GenPoly = 1 := by
      rw [show Polynomial.eval₂ ι (1 : E) qr17GenPoly = (2 : E) * 2 + 1 by
        simp only [qr17GenPoly, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
        ring, two_eq_zero_of_zmod2_hom_test ι, zero_mul, zero_add]
    exact hev.symm.trans hroot)
  have hprim : IsPrimitiveRootOfOrder α 17 :=
    isPrimitiveRootOfOrder_of_pow_ne_one_dvd hα17 fun d hd hlt => by
      have hd1 : d = 1 := (by decide : ∀ d : Fin 17, d.val ∣ 17 → d.val = 1) ⟨d, hlt⟩ hd
      simpa [hd1] using hα_ne1
  have h8 : Polynomial.eval₂ ι (α ^ 8) qr17GenPoly = 0 := by
    simpa only [← pow_mul] using
      zmod2_eval₂_sq_eq_zero ι (zmod2_eval₂_sq_eq_zero ι (zmod2_eval₂_sq_eq_zero ι hroot))
  have h15 : Polynomial.eval₂ ι (α ^ 15) qr17GenPoly = 0 := by
    rw [show α ^ 15 = α ^ 32 by rw [hprim.pow_mod 15, hprim.pow_mod 32]]
    simpa only [← pow_mul] using zmod2_eval₂_sq_eq_zero ι (zmod2_eval₂_sq_eq_zero ι h8)
  refine ⟨E, inferInstance, ι, α, hprim, fun i hi => ?_, h17.2.2.2.2.2 ι hprim⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · simpa only [zero_mul, add_zero, pow_one] using hroot
  · simpa only [one_mul] using h8
  · exact h15

/-- Non-vacuity and sharpness witness for `roos21CyclicCode_exact_params_and_ht_gap`: over a
concrete characteristic-`2` extension field with a primitive `21`-st root of unity, `roos21GenPoly`
achieves a coprime Hartmann–Tzeng grid at `δ = 5, s = 1` (`δ + s = 6`), while no coprime grid
attains `7 ≤ δ + s`. -/
theorem roos21_extension_nonvacuity_and_sharpness :
    ∃ (E : Type) (_ : Field E) (ι : ZMod 2 →+* E) (α : E),
      IsPrimitiveRootOfOrder α 21 ∧
      (∀ i : ℕ, i < 5 - 1 → ∀ j : ℕ, j ≤ 1 →
        Polynomial.eval₂ ι (α ^ (1 + i * 1 + j * 5)) roos21GenPoly = 0) ∧
      (∀ b c₁ c₂ δ s : ℕ, 2 ≤ δ → 7 ≤ δ + s →
        Nat.Coprime c₁ 21 → Nat.Coprime c₂ 21 →
        ¬ (∀ i ∈ Finset.range (δ - 1), ∀ j ∈ Finset.range (s + 1),
          Polynomial.eval₂ ι (α ^ (b + i * c₁ + j * c₂)) roos21GenPoly = 0)) := by
  have h21 := roos21CyclicCode_exact_params_and_ht_gap.{0}
  set X := (Polynomial.X : Polynomial (ZMod 2))
  let M₁ : Polynomial (ZMod 2) := X ^ 6 + X ^ 4 + X ^ 2 + X + 1
  have hfac : roos21GenPoly =
      M₁ * (X ^ 3 + X ^ 2 + 1) * (X ^ 2 + X + 1) * (X ^ 3 + X + 1) := sub_eq_zero.mp (by
    rw [show roos21GenPoly - M₁ * (X ^ 3 + X ^ 2 + 1) * (X ^ 2 + X + 1) * (X ^ 3 + X + 1) =
        -(2 : Polynomial (ZMod 2)) * (X ^ 13 + 2 * X ^ 12 + 3 * X ^ 11 + 4 * X ^ 10 +
          6 * X ^ 9 + 7 * X ^ 8 + 8 * X ^ 7 + 8 * X ^ 6 + 8 * X ^ 5 + 7 * X ^ 4 +
          5 * X ^ 3 + 3 * X ^ 2 + X) by
      dsimp only [M₁, roos21GenPoly, X]
      ring, two_eq_zero_of_zmod2_hom_test Polynomial.C, neg_zero, zero_mul])
  obtain ⟨E, _, ι, α, hM₁_root, hα21⟩ := exists_bin_quot_root (p := M₁)
    ⟨6, by decide, by simp [M₁, X, Polynomial.coeff_X, Polynomial.coeff_one]⟩
    (dvd_trans ⟨(X ^ 3 + X ^ 2 + 1) * ((X ^ 2 + X + 1) * (X ^ 3 + X + 1)),
      by rw [hfac, mul_assoc, mul_assoc]⟩ h21.2.1)
  have h2E : (2 : E) = 0 := two_eq_zero_of_zmod2_hom_test ι
  have hM₁_ev : α ^ 6 + α ^ 4 + α ^ 2 + α + 1 = 0 := by simpa [M₁, X] using hM₁_root
  have h961 : α ^ 9 + α ^ 6 + 1 = 0 := by
    rw [show α ^ 9 + α ^ 6 + 1 = (α ^ 6 + α ^ 4 + α ^ 2 + α + 1) * (α ^ 3 + α + 1) -
        (2 : E) * (α ^ 7 + α ^ 5 + α ^ 4 + α ^ 3 + α ^ 2 + α) by ring,
      hM₁_ev, h2E, zero_mul, zero_mul, sub_self]
  have hα3_ne : α ^ 3 ≠ 1 := fun h3 => by
    have hα2 : α ^ 2 = 0 := by
      rw [show α ^ 2 = (α ^ 6 + α ^ 4 + α ^ 2 + α + 1) - (α ^ 3 - 1) * (α ^ 3 + α + 1) -
          (2 : E) * (α + 1) by ring,
        hM₁_ev, h3, h2E, sub_self, zero_mul, zero_mul, sub_zero, sub_zero]
    simp [eq_zero_of_pow_eq_zero hα2] at h3
  have hα7_ne : α ^ 7 ≠ 1 := fun h7 => by
    have h41 : α * (α ^ 3 - 1) = 0 := by
      rw [show α * (α ^ 3 - 1) = (α ^ 6 + α ^ 4 + α ^ 2 + α + 1) - (α ^ 9 + α ^ 6 + 1) +
          α ^ 2 * (α ^ 7 - 1) - (2 : E) * α by ring,
        hM₁_ev, h961, h7, h2E, sub_self, sub_self, mul_zero, zero_mul, add_zero, sub_zero]
    exact hα3_ne (sub_eq_zero.mp ((mul_eq_zero.mp h41).resolve_left fun h0 => by simp [h0] at h7))
  have hprim : IsPrimitiveRootOfOrder α 21 :=
    isPrimitiveRootOfOrder_of_pow_ne_one_dvd hα21 fun d hd hlt => by
      rcases (show d = 1 ∨ d = 3 ∨ d = 7 from
        (by decide : ∀ d : Fin 21, d.val ∣ 21 → d.val = 1 ∨ d.val = 3 ∨ d.val = 7) ⟨d, hlt⟩ hd)
        with rfl | rfl | rfl
      · exact fun h1 => hα3_ne ((congrArg (· ^ 3) (pow_one α ▸ h1)).trans (one_pow 3))
      · exact hα3_ne
      · exact hα7_ne
  have h1 : Polynomial.eval₂ ι α roos21GenPoly = 0 := by simp [hfac, hM₁_root]
  have h3 : Polynomial.eval₂ ι (α ^ 3) roos21GenPoly = 0 := by
    simp [hfac, X, ← pow_mul, h961]
  refine ⟨E, inferInstance, ι, α, hprim, fun i hi j hj => ?_, h21.2.2.2.2.2 ι hprim⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simpa only [zero_mul, add_zero, pow_one] using h1
  · simpa only [← pow_mul] using zmod2_eval₂_sq_eq_zero ι h3
  · simpa only [← pow_mul] using zmod2_eval₂_sq_eq_zero ι h1
  · have h14 : α ^ 14 + α ^ 7 + 1 = 0 :=
      (mul_eq_zero.mp (by rw [show (α ^ 7 - 1) * (α ^ 14 + α ^ 7 + 1) = α ^ 21 - 1 by ring,
        hα21, sub_self])).resolve_left (sub_ne_zero.mpr hα7_ne)
    simp [hfac, X, ← pow_mul, h14]
  · exact h3
  · simpa only [← pow_mul] using
      zmod2_eval₂_sq_eq_zero ι (zmod2_eval₂_sq_eq_zero ι (zmod2_eval₂_sq_eq_zero ι h1))
  · simpa only [← pow_mul] using zmod2_eval₂_sq_eq_zero ι (zmod2_eval₂_sq_eq_zero ι h1)
  · simp [hfac, X, ← pow_mul,
      show α ^ 27 = α ^ 6 by rw [hprim.pow_mod 27, hprim.pow_mod 6], add_comm (α ^ 6), h961]

/-! ### 4. Concrete `𝔽_8` (`CharP 2`), `ZMod 7`, and `ℚ` Sugiyama / BM–Forney decoding witnesses -/

/-- Concrete `𝔽₈` (`CharP 2`) 2-error decoding witness for `bmForneyDecode` and
`sugiyamaKeySolvePrefix`. -/
public theorem gf8_char2_two_error_decode_witness :
    ∃ (E : Type) (_ : Field E) (_ : DecidableEq E) (loc cw err : Fin 7 → E),
      (2 : E) = 0 ∧
      IsAlternantBCHWord loc 1 2 cw ∧
      cyclicWordWeight err = 2 ∧
      bmForneyDecode loc 1 2 (cw + err) = cw ∧
      sugiyamaKeySolvePrefix 4 (bchSyndromePoly loc 1 2 (cw + err)) =
        ⟨bchErrorLocator loc err, bchErrorEvaluator loc 1 err⟩ := by
  have hham := ham7_cyclic_dual_and_idempotents
  obtain ⟨E, _, ι, α, hroot, hα7⟩ := exists_bin_quot_root (p := ham7GenPoly)
    ⟨3, by decide, by simp [ham7GenPoly, Polynomial.coeff_X, Polynomial.coeff_one]⟩ hham.2.1
  let : DecidableEq E := Classical.decEq E
  have h2E : (2 : E) = 0 := two_eq_zero_of_zmod2_hom_test ι
  have hα3 : α ^ 3 + α + 1 = 0 := by simpa [ham7GenPoly] using hroot
  have hα_ne1 : α ≠ 1 := fun h1 => one_ne_zero (by
    rw [h1, one_pow] at hα3
    rw [show (1 : E) + 1 + 1 = (2 : E) + 1 by ring, h2E, zero_add] at hα3
    exact hα3)
  have hprim : IsPrimitiveRootOfOrder α 7 :=
    isPrimitiveRootOfOrder_of_pow_ne_one_dvd hα7 fun d hd hlt => by
      have hd1 : d = 1 := (by decide : ∀ d : Fin 7, d.val ∣ 7 → d.val = 1) ⟨d, hlt⟩ hd
      simpa [hd1] using hα_ne1
  have hα_ne0 : α ≠ 0 := hprim.ne_zero (by decide)
  let loc : Fin 7 → E := fun i => α ^ i.val
  let cw : Fin 7 → E := fun _ => 1
  let err : Fin 7 → E := fun i => if i = ⟨1, by decide⟩ then α else if i = ⟨5, by decide⟩ then
    α ^ 2 else 0
  have hloc_ne : ∀ i : Fin 7, loc i ≠ 0 := fun i => pow_ne_zero i.val hα_ne0
  have hloc_inj : Function.Injective loc := fun i j hij => by
    have hmod := (hprim.pow_eq_iff (by decide) i.val j.val).mp hij
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod)
  have hcw : IsAlternantBCHWord loc 1 2 cw := by
    intro j
    have hsum : (∑ i : Fin 7, cw i * loc i ^ (1 + j.val)) =
        ∑ i ∈ Finset.range 7, (α ^ (1 + j.val)) ^ i := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [cw, loc]
      rw [one_mul, ← pow_mul, mul_comm i.val, pow_mul]
    rw [hsum]
    have hne1 : α ^ (1 + j.val) ≠ 1 :=
      hprim.pow_ne_one (1 + j.val) (by omega) (lt_trans (Nat.add_lt_add_left j.isLt 1) (by decide))
    have hprod : (∑ i ∈ Finset.range 7, (α ^ (1 + j.val)) ^ i) * (α ^ (1 + j.val) - 1) = 0 := by
      rw [show (∑ i ∈ Finset.range 7, (α ^ (1 + j.val)) ^ i) * (α ^ (1 + j.val) - 1) =
            (α ^ (1 + j.val)) ^ 7 - 1 by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
          ring, ← pow_mul, mul_comm (1 + j.val) 7, pow_mul, hα7, one_pow, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne1)
  have hwt : cyclicWordWeight err = 2 := by
    unfold cyclicWordWeight
    have hfilt : (Finset.univ.filter fun i : Fin 7 => err i ≠ 0) =
        ({⟨1, by decide⟩, ⟨5, by decide⟩} : Finset (Fin 7)) := by
      ext i
      rw [Finset.mem_filter]
      fin_cases i <;>
        simp [err, hα_ne0, pow_ne_zero 2 hα_ne0]
    rw [hfilt]
    decide
  have hdec := bmForneyDecode_eq_of_weight_le loc hloc_ne hloc_inj 1 2 hcw (le_of_eq hwt)
  have hsug := sugiyamaKeySolve_eq_locator_evaluator loc hloc_ne hloc_inj 1 2 hcw (le_of_eq hwt)
  exact ⟨E, inferInstance, inferInstance, loc, cw, err, h2E, hcw, hwt, hdec, hsug⟩

def locF7 : Fin 6 → ZMod 7 := fun i => (3 : ZMod 7) ^ i.val
def cwF7 : Fin 6 → ZMod 7 := fun i => 1 + (3 : ZMod 7) ^ i.val
def errF7 : Fin 6 → ZMod 7 := ![4, 0, 0, 0, 5, 0]

theorem zmod7_two_error_decode_witness :
    IsAlternantBCHWord locF7 1 2 cwF7 ∧
      cyclicWordWeight errF7 = 2 ∧
      bmForneyDecode locF7 1 2 (cwF7 + errF7) = cwF7 ∧
      sugiyamaKeySolvePrefix 4 (bchSyndromePoly locF7 1 2 (cwF7 + errF7)) =
        ⟨bchErrorLocator locF7 errF7, bchErrorEvaluator locF7 1 errF7⟩ ∧
      ((Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).coeff 0 ≠ 0 ∧
        Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7 =
          Polynomial.C ((Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).coeff 0) *
            bchErrorLocator locF7 errF7 ∧
        Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7 =
          Polynomial.C ((Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).coeff 0) *
            bchErrorEvaluator locF7 1 errF7) := by
  have hloc_ne : ∀ i : Fin 6, locF7 i ≠ 0 := by decide
  have hloc_inj : Function.Injective locF7 := by decide
  have hcw : IsAlternantBCHWord locF7 1 2 cwF7 := by
    intro j
    fin_cases j <;>
      simp only [cwF7, locF7, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
        Finset.sum_empty] <;> decide
  have hwt : cyclicWordWeight errF7 = 2 := by decide
  have hdec := bmForneyDecode_eq_of_weight_le locF7 hloc_ne hloc_inj 1 2 hcw (le_of_eq hwt)
  have hsug := sugiyamaKeySolve_eq_locator_evaluator locF7 hloc_ne hloc_inj 1 2 hcw (le_of_eq hwt)
  have huniq :
      (Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).coeff 0 ≠ 0 ∧
        Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7 =
          Polynomial.C ((Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).coeff 0) *
            bchErrorLocator locF7 errF7 ∧
        Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7 =
          Polynomial.C ((Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).coeff 0) *
            bchErrorEvaluator locF7 1 errF7 := by
    obtain ⟨_, hΛdeg, hΩdeg, hcop, hkey, _, _⟩ :=
      bch_key_equation_and_forney_formula locF7 hloc_ne hloc_inj 1 4 (c := cwF7) (e := errF7)
        (fun j hj => hcw ⟨j, hj⟩)
    have h2ne : (2 : ZMod 7) ≠ 0 := by decide
    have hlam_deg : (Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).natDegree ≤ 2 := by
      rw [Polynomial.natDegree_C_mul h2ne, hΛdeg, hwt]
    have homg_deg :
        Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7 = 0 ∨
          (Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7).natDegree < 2 := by
      rcases hΩdeg with h0 | hlt
      · exact Or.inl (by rw [h0, mul_zero])
      · right
        rw [Polynomial.natDegree_C_mul h2ne]
        omega
    have hcop2 : IsCoprime (Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7)
        (Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7) := by
      exact (isCoprime_mul_unit_left ((isUnit_iff_ne_zero.mpr h2ne).map Polynomial.C) _ _).mpr hcop
    have hkey2 : Polynomial.X ^ (2 * 2) ∣
        (Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7 *
          bchSyndromePoly locF7 1 2 (cwF7 + errF7) -
          Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7) := by
      rw [mul_assoc, ← mul_sub]
      exact dvd_mul_of_dvd_right hkey _
    exact bch_key_equation_unique_up_to_unit locF7 hloc_ne hloc_inj 1 2 hcw (le_of_eq hwt) _ _
      hlam_deg homg_deg hcop2 hkey2
  exact ⟨hcw, hwt, hdec, hsug, huniq⟩

namespace MarkedRecovery

-- The first two locators are distinct. Outside them one repeats and one weight vanishes.
private def x : Fin 4 → ZMod 7 := ![0, 1, 1, 3]
private def v : Fin 4 → ZMod 7 := ![2, 3, 0, 1]
private def c : Fin 4 → ZMod 7 := ![1, 6, 4, 1]
private def w : Fin 4 → ZMod 7 := ![5, 6, 4, 1]

example : recoverOn x v {0, 1} w = c := by
  apply recoverOn_eq
  · decide +kernel
  · have h : ∀ i ∈ ({0, 1} : Finset (Fin 4)), ∀ j ∈ ({0, 1} : Finset (Fin 4)),
        x i = x j → i = j := by decide +kernel
    exact fun i hi j hj => h i hi j hj
  · decide +kernel
  · decide +kernel

example : recoverOn x v {0, 1} w = ![1, 6, 4, 1] := by decide +kernel

end MarkedRecovery

def locQ6 : Fin 6 → ℚ := ![1, 2, -1, 3, -2, 4]
def errQ6 : Fin 6 → ℚ := ![0, 5, 0, 0, -7, 0]

theorem bmForneyDecode_zmod7_direct_eval :
    (∀ i : Fin 6, bmForneyDecode locF7 1 2 (cwF7 + errF7) i = cwF7 i) ∧
      (∀ i : Fin 6, bmForneyDecode locF7 1 2 cwF7 i = cwF7 i) ∧
      (∀ i : Fin 6, bmForneyDecode locF7 1 0 cwF7 i = cwF7 i) := by
  decide +kernel

-- Position four is searched three times. Position zero still counts toward the weight.
example :
    let syn := fun j => ∑ i, (cwF7 + errF7) i * locF7 i ^ (1 + j)
    (boundedBerlekampMassey 2 syn 4).map
      (fun r => (r.len, chienSearch (fun i : Fin 5 => (locF7 (![4, 2, 4, 1, 4] i))⁻¹) r.conn)) =
      some (2, {0, 2, 4}) := by
  dsimp only
  rw [boundedBerlekampMassey_chienSearch (loc := locF7) (b := 1) (c := cwF7)
    (by decide +kernel) (by decide +kernel) ![4, 2, 4, 1, 4]
    zmod7_two_error_decode_witness.1
    (by decide +kernel) (fun _ _ => rfl)]
  decide +kernel

/-- Direct kernel evaluation of `bmForneyDecode` over `ZMod 2`. -/
public theorem bmForneyDecode_zmod2_direct_eval :
    bmForneyDecode (![1] : Fin 1 → ZMod 2) 1 1 (![1] : Fin 1 → ZMod 2) ⟨0, by decide⟩ = 0 ∧
      bmForneyDecode (![1] : Fin 1 → ZMod 2) 1 1 (![0] : Fin 1 → ZMod 2) ⟨0, by decide⟩ = 0 ∧
      (∀ i : Fin 3,
        bmForneyDecode (![1, 1, 1] : Fin 3 → ZMod 2) 1 0 (![1, 0, 1] : Fin 3 → ZMod 2) i =
          (![1, 0, 1] : Fin 3 → ZMod 2) i) := by
  decide +kernel

theorem bmForneyDecode_rat_direct_eval :
    ∀ i : Fin 6, bmForneyDecode locQ6 0 2 ((0 : Fin 6 → ℚ) + errQ6) i = 0 := by
  decide +kernel

theorem rat_two_error_decode_witness :
    bmForneyDecode locQ6 0 2 ((0 : Fin 6 → ℚ) + errQ6) = 0 := by
  have hloc_ne : ∀ i : Fin 6, locQ6 i ≠ 0 := by decide
  have hloc_inj : Function.Injective locQ6 := by decide
  have hcw : IsAlternantBCHWord locQ6 0 2 (0 : Fin 6 → ℚ) := fun j => by simp
  have hwt : cyclicWordWeight errQ6 ≤ 2 := by decide
  exact bmForneyDecode_eq_of_weight_le locQ6 hloc_ne hloc_inj 0 2 hcw hwt

/-- `bmForneyDecode_eq_of_mem_cyclicCodeOfGen` on the length-`6` code of multiples of the
polynomial of `cwF7` over `ZMod 7`, which vanishes at `3 ^ 1, …, 3 ^ 4`: two errors are
corrected. This is the non-vacuity instance and `module` client of that theorem, which has no
library client yet. -/
theorem zmod7_cyclic_two_error_decode_witness :
    bmForneyDecode locF7 1 2 (cwF7 + errF7) = cwF7 := by
  have hord : 6 ≤ orderOf (3 : ZMod 7) :=
    ((orderOf_eq_iff (by decide)).mpr ⟨by decide, by decide⟩).ge
  have hroots : ∀ j < 2 * 2, Polynomial.eval₂ (RingHom.id (ZMod 7)) ((3 : ZMod 7) ^ (1 + j))
      (wordToPolyF cwF7) = 0 := by
    intro j hj
    simp only [wordToPolyF, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
      RingHom.id_apply]
    rw [← zmod7_two_error_decode_witness.1 ⟨j, hj⟩]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = _ * ((3 : ZMod 7) ^ i.val) ^ (1 + j)
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  exact bmForneyDecode_eq_of_mem_cyclicCodeOfGen (RingHom.id _) (Equiv.refl _) hord hroots
    ((mem_cyclicCodeOfGen_iff _ _).mpr dvd_rfl) (by decide : cyclicWordWeight errF7 ≤ 2)

/-- The hypotheses of `erasureBMDecode_eq` are satisfiable with a clean erasure and an
unknown error at once: positions `0` and `1` are erased (`0` is wrong, `1` is not), position `4`
is an unknown error, and four checks are available. -/
theorem zmod7_erasure_decode_witness :
    erasureBMDecode locF7 1 4 {0, 1} (cwF7 + errF7) = cwF7 :=
  erasureBMDecode_eq (by decide) (by decide)
    (fun j hj => zmod7_two_error_decode_witness.1 ⟨j, hj⟩) (by decide)

-- Compute with the compiled decoder. At index 1 the erased symbol is already correct.
run_cmd do
  let w := cwF7 + errF7
  let c := Vector.ofFn cwF7
  unless mixedCandidate locF7 1 4 {0, 1} w = c do
    throwError "recovery failed at the mixed bound"
  unless mixedCandidate locF7 1 4 {0} w = c do
    throwError "recovery failed with one spare check"
  unless mixedCandidate locF7 1 2 {0, 4} w = c do
    throwError "recovery failed with only erased errors and no spare checks"
  unless mixedCandidate locF7 1 1 {0, 4} w = Vector.ofFn w do
    throwError "excess erasures should leave the input unchanged"

open Cslib.Code Finset in
/-- Puncture index 5 and shorten at the zero at index 3. The transmitted word is
`[2, 4, 3, 5]`. Erase the second symbol and corrupt the third, using all four checks. -/
example :
    let kept := Fin.castLEEmb (by decide : 5 ≤ 6)
    let sent := Fin.succAboveEmb (3 : Fin 5)
    let rx : Fin 4 → ZMod 7 := ![2, 0, 5, 5]
    erasureBMDecode locF7 1 4 ((univ.map kept)ᶜ ∪ ({1} : Finset (Fin 4)).map (sent.trans kept))
      (extend kept (extend sent rx)) = cwF7 := by
  intro kept sent rx
  let x := cwF7 ∘ kept ∘ sent
  have hr : extend sent x = cwF7 ∘ kept := by
    funext i
    refine Fin.succAboveCases (3 : Fin 5) ?_ (fun j => ?_) i
    · rw [extend_of_notMem sent x (by decide +kernel)]
      decide +kernel
    · exact extend_emb sent x j
  exact erasureBMDecode_eq_of_shorten (by decide +kernel) (by decide +kernel) kept sent
    (fun j hj => zmod7_two_error_decode_witness.1 ⟨j, hj⟩) hr (by decide +kernel)

end CslibFrontierTests.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding
