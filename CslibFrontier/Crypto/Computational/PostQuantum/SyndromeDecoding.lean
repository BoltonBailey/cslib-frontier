/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.HashFamily.Matrix
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.UniformRelabel

/-!
# Syndrome Decoding over finite fields

This module defines the canonical search and decision Syndrome Decoding (SD) games over an
arbitrary finite field `F` (specializing directly to `ZMod 2`), reusing `Cslib.Code.syndrome` and
Mathlib's `hammingNorm`.

Given parameters `p : SDParams` (`rows = r`, `cols = n`, `weight = w ≤ n`), a Syndrome Decoding
instance `inst : SDInstance F r n` carries a parity-check matrix `H : Matrix (Fin r) (Fin n) F`,
a target syndrome `s : Fin r → F`, and a Hamming weight bound `w`. A witness `e : Fin n → F`
solves `inst` (`inst.IsSolution e`) when `hammingNorm e ≤ inst.weight` and
`Cslib.Code.syndrome inst.parityCheck e = inst.syndrome`, and is an exact-weight solution
(`inst.IsExactSolution e`) when `hammingNorm e = inst.weight`.

The search game `sdSearchGame` samples a uniform parity-check matrix `H` and a uniform error
vector `e` of exact Hamming weight `w`, hands `⟨H, H *ᵥ e, w⟩` to the solver, and accepts iff the
returned vector is a valid solution. The decision games `sdRealGame` and `sdUniformGame` compare
`⟨H, H *ᵥ e, w⟩` against `⟨H, s, w⟩` for uniform `s : Fin r → F`, measured by `Game.advantage` and
`Game.succProbability` in `ℝ≥0`.

## Main definitions

* `Cslib.Crypto.PostQuantum.SyndromeDecoding.SDParams`: syndrome-decoding parameter record
  `(rows, cols, weight)` with `weight ≤ cols`.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.SDInstance`: concrete instance `(H, s, w)` with
  `IsSolution` and `IsExactSolution`.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.weightSphere`: exact-weight sphere
  `{e | hammingNorm e = w}` using Mathlib's `hammingNorm`.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdSearchExperiment`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdSearchGame`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdRealExperiment`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdRealGame`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdUniformExperiment`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdUniformGame`: canonical search and decision SD
  experiments and games.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.SDSearchHard`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.SDDecisionHard`: asymptotic hardness predicates
  (novel to this library).
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdZeroSolver`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdZeroDistinguisher`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdWeightOneFind`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdWeightOneSolver`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.sdDummyDistinguisher`: explicit attack and
  non-vacuity adversaries.

## Main results

* `Cslib.Crypto.PostQuantum.SyndromeDecoding.succProbability_sdSearchGame_zeroSolver_weight_zero`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.advantage_sdZeroDistinguisher_weight_zero`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.half_le_advantage_sdZeroDistinguisher_weight_zero`:
  exact `w = 0` search (`succProbability = 1`) and decision (`advantage = 1 - |F|^{-r} ≥ 1/2`)
  attacks.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.succProbability_sdSearchGame_weightOneSolver`:
  computable column-lookup attack achieving `succProbability = 1` at `w = 1`.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.succProbability_sdSearchGame_zeroSolver_pos`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.succProbability_sdSearchGame_zeroSolver_lt_one`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.advantage_sdDummyDistinguisher`: non-vacuity bounds
  (`< 1` and `= 0`) on non-degenerate parameters.
* `Cslib.Crypto.PostQuantum.SyndromeDecoding.not_sdSearchHard_weight_zero`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.not_sdDecisionHard_weight_zero`,
  `Cslib.Crypto.PostQuantum.SyndromeDecoding.not_sdSearchHard_weight_one`: refutations of the
  asymptotic hardness predicates on broken parameter schedules.

## References

* E. R. Berlekamp, R. J. McEliece, and H. C. A. van Tilborg, *On the Inherent Intractability of
  Certain Coding Problems*, IEEE Trans. Inform. Theory 24(3), 1978
  ([BerlekampMcElieceVanTilborg1978]).
-/

public section

namespace Cslib.Crypto.PostQuantum

open Cslib.Probability
open scoped NNReal

/-! ### Shared finite-field probability helpers -/

/-- For `1 ≤ r` and `2 ≤ q`, the inverse power `q⁻¹ ^ r` in `ℝ≥0` is at most `1 / 2`. -/
theorem inv_pow_le_half_nnreal {q r : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) :
    (q : ℝ≥0)⁻¹ ^ r ≤ (1 / 2 : ℝ≥0) := by
  have h2_le_pow : (2 : ℝ≥0) ≤ (q : ℝ≥0) ^ r := by
    calc (2 : ℝ≥0) ≤ (q : ℝ≥0) := by exact_mod_cast hq
      _ = (q : ℝ≥0) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℝ≥0) ^ r := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q by omega)) hr
  rw [one_div, inv_pow]
  exact inv_anti₀ (by norm_num) h2_le_pow

/-- For `1 ≤ r` and `2 ≤ q`, `1 / 2 ≤ 1 - q⁻¹ ^ r` in `ℝ≥0`. -/
theorem half_le_one_sub_inv_pow_nnreal {q r : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) :
    (1 / 2 : ℝ≥0) ≤ 1 - (q : ℝ≥0)⁻¹ ^ r := by
  have hle := inv_pow_le_half_nnreal hr hq
  rw [← NNReal.coe_le_coe] at hle ⊢
  have hle1 : (q : ℝ≥0)⁻¹ ^ r ≤ 1 := hle.trans (by norm_num)
  rw [NNReal.coe_sub hle1]
  push_cast at hle ⊢
  linarith

/-- For `1 ≤ r` and `2 ≤ q`, `q⁻¹ ^ r < 1` in `ℝ≥0`. -/
theorem inv_pow_lt_one_nnreal {q r : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) :
    (q : ℝ≥0)⁻¹ ^ r < 1 :=
  (inv_pow_le_half_nnreal hr hq).trans_lt (by norm_num)

/-- A uniform vector `s : Fin r → F` equals `0` with success probability `|F|^{-r}`. -/
theorem succProbability_uniform_decide_eq_zero (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (r : ℕ) :
    Game.succProbability
        ((PMF.uniformOfFintype (Fin r → F)).bind fun s => PMF.pure (decide (s = 0))) =
      (Fintype.card F : ℝ≥0)⁻¹ ^ r := by
  rw [Game.succProbability, Probability.PMF.bind_pure_decide_eq_apply_true',
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
  ennreal_to_nnreal
  rw [Nat.cast_pow, inv_pow]

/-- If `syn H e` is uniformly distributed on `Fin r → F` under uniform `H : κ` for every `e : ε`,
then sampling `(H, e)` uniformly and testing `syn H e = 0` succeeds with probability `|F|^{-r}`. -/
theorem succProbability_bind_uniform_syndrome_eq_zero {F κ ε : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype κ] [Nonempty κ] [Fintype ε] [Nonempty ε] {r : ℕ}
    (syn : κ → ε → (Fin r → F))
    (hunif : ∀ e : ε, (PMF.uniformOfFintype κ).map (fun H => syn H e) =
      PMF.uniformOfFintype (Fin r → F)) :
    Game.succProbability
        ((PMF.uniformOfFintype κ).bind fun H =>
          (PMF.uniformOfFintype ε).bind fun e => PMF.pure (decide (syn H e = 0))) =
      (Fintype.card F : ℝ≥0)⁻¹ ^ r := by
  have hlaw : ((PMF.uniformOfFintype κ).bind fun H =>
        (PMF.uniformOfFintype ε).bind fun e => PMF.pure (decide (syn H e = 0))) =
      (PMF.uniformOfFintype (Fin r → F)).bind fun s => PMF.pure (decide (s = 0)) := by
    rw [PMF.bind_comm]
    drop_uniform with e
    rw [← hunif e, PMF.bind_map]
    rfl
  rw [hlaw, succProbability_uniform_decide_eq_zero]

namespace SyndromeDecoding

open Matrix

/-! ### 1. Parameters, instances, Hamming weight helpers, and 4-tier `simp` / `grind` API -/

/-- A single-coordinate vector `Pi.single j c` with `c ≠ 0` has Hamming weight `1`. -/
private theorem hammingNorm_single_of_ne_zero {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Zero α] [DecidableEq α] (j : ι) {c : α} (hc : c ≠ 0) :
    hammingNorm (Pi.single j c : ι → α) = 1 := by
  rw [← hammingDist_zero_right, hammingDist_eq_one_iff]
  exact ⟨j, by simpa using hc, fun i hi => by simp [Pi.single_eq_of_ne hi]⟩

/-- Hamming weight is additive across `Fin.append`. -/
@[scoped grind =]
theorem hammingNorm_append {m n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin m → α) (y : Fin n → α) :
    hammingNorm (Fin.append x y) = hammingNorm x + hammingNorm y := by
  have h : hammingNorm (Fin.append x y) =
      hammingNorm (fun s : Fin m ⊕ Fin n => Fin.append x y (finSumFinEquiv s)) := by
    simp only [hammingNorm, Finset.card_filter]
    exact (finSumFinEquiv.sum_comp _).symm
  rw [h, hammingNorm_sum_type]
  simp [Fin.append_left, Fin.append_right]

/-- A vector has Hamming weight `1` iff it equals `Pi.single j c` for some `j` and `c ≠ 0`. -/
private theorem hammingNorm_eq_one_iff {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Zero α] [DecidableEq α] {v : ι → α} :
    hammingNorm v = 1 ↔ ∃ (j : ι) (c : α), c ≠ 0 ∧ v = Pi.single j c := by
  rw [← hammingDist_zero_right, hammingDist_eq_one_iff]
  refine ⟨fun ⟨j, hj, hall⟩ => ⟨j, v j, hj, funext fun i => ?_⟩, ?_⟩
  · by_cases hi : i = j
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi, hall i hi]
  · rintro ⟨j, c, hc, rfl⟩
    exact ⟨j, by simpa using hc, fun i hi => by simp [Pi.single_eq_of_ne hi]⟩

/-- Fixed-parameter specification for Syndrome Decoding: `rows` parity checks, block length
`cols`, and target error Hamming weight `weight ≤ cols`. -/
structure SDParams where
  /-- Number of parity-check rows `r`. -/
  rows : ℕ
  /-- Code block length `n`. -/
  cols : ℕ
  /-- Target error Hamming weight `w`. -/
  weight : ℕ
  /-- The target error weight fits within the block length (`w ≤ n`). -/
  weight_le_cols : weight ≤ cols

scoped grind_pattern SDParams.weight_le_cols => self.weight

/-- A concrete Syndrome Decoding instance `(H, s, w)` over a ring `F`: parity-check matrix
`H : Matrix (Fin r) (Fin n) F`, target syndrome `s : Fin r → F`, and weight bound `w`. -/
structure SDInstance (F : Type*) (r n : ℕ) where
  /-- Parity-check matrix `H : Matrix (Fin r) (Fin n) F`. -/
  parityCheck : Matrix (Fin r) (Fin n) F
  /-- Target syndrome `s : Fin r → F`. -/
  syndrome : Fin r → F
  /-- Target Hamming weight bound `w`. -/
  weight : ℕ

/-- Evaluate the syndrome of a candidate error vector `e` under `inst.parityCheck`. -/
@[expose] def SDInstance.evalSyndrome {F : Type*} [CommRing F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) : Fin r → F :=
  Cslib.Code.syndrome inst.parityCheck e

/-- Evaluating an instance's syndrome equals `inst.parityCheck *ᵥ e`. -/
@[simp, scoped grind =]
theorem SDInstance.evalSyndrome_eq {F : Type*} [CommRing F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) :
    inst.evalSyndrome e = inst.parityCheck *ᵥ e :=
  Cslib.Code.syndrome_eq inst.parityCheck e

/-- Evaluating an instance's syndrome at `0` yields `0`. -/
@[scoped grind =]
theorem SDInstance.evalSyndrome_zero {F : Type*} [CommRing F] {r n : ℕ}
    (inst : SDInstance F r n) :
    inst.evalSyndrome 0 = 0 := by
  simp [SDInstance.evalSyndrome_eq]

/-- Bounded-weight syndrome-decoding solution predicate: `hammingNorm e ≤ inst.weight` and
`Cslib.Code.syndrome inst.parityCheck e = inst.syndrome`. -/
@[expose] def SDInstance.IsSolution {F : Type*} [CommRing F] [DecidableEq F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) : Prop :=
  hammingNorm e ≤ inst.weight ∧ Cslib.Code.syndrome inst.parityCheck e = inst.syndrome

/-- Exact-weight syndrome-decoding solution predicate: `hammingNorm e = inst.weight` and
`Cslib.Code.syndrome inst.parityCheck e = inst.syndrome`. -/
@[expose] def SDInstance.IsExactSolution {F : Type*} [CommRing F] [DecidableEq F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) : Prop :=
  hammingNorm e = inst.weight ∧ Cslib.Code.syndrome inst.parityCheck e = inst.syndrome

instance {F : Type*} [CommRing F] [DecidableEq F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) : Decidable (inst.IsSolution e) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance {F : Type*} [CommRing F] [DecidableEq F] {r n : ℕ}
    (inst : SDInstance F r n) (e : Fin n → F) : Decidable (inst.IsExactSolution e) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Every exact-weight SD solution is a bounded-weight SD solution. -/
theorem SDInstance.IsExactSolution.isSolution {F : Type*} [CommRing F] [DecidableEq F] {r n : ℕ}
    {inst : SDInstance F r n} {e : Fin n → F} (h : inst.IsExactSolution e) :
    inst.IsSolution e :=
  ⟨h.1.le, h.2⟩

/-- At weight `0`, `e` solves `inst` iff `e = 0` and `inst.syndrome = 0`. -/
@[simp, scoped grind =]
theorem SDInstance.isSolution_weight_zero_iff {F : Type*} [CommRing F] [DecidableEq F] {r n : ℕ}
    {inst : SDInstance F r n} (hw : inst.weight = 0) (e : Fin n → F) :
    inst.IsSolution e ↔ e = 0 ∧ inst.syndrome = 0 := by
  simp only [IsSolution, hw, Nat.le_zero, hammingNorm_eq_zero, Cslib.Code.syndrome_eq]
  constructor
  · rintro ⟨rfl, hs⟩
    exact ⟨rfl, by simpa using hs.symm⟩
  · rintro ⟨rfl, hs⟩
    exact ⟨rfl, by simp [hs]⟩

/-! ### 2. Exact-weight spheres and canonical SD search & decision games -/

/-- The finite sphere of vectors in `Fin n → F` of exact Hamming weight `w`. -/
@[expose] def weightSphere (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (n w : ℕ) :
    Finset (Fin n → F) :=
  Finset.univ.filter fun e => hammingNorm e = w

/-- Membership in `weightSphere F n w` is exact Hamming weight `w`. -/
@[simp, scoped grind =]
theorem mem_weightSphere {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {n w : ℕ}
    {e : Fin n → F} :
    e ∈ weightSphere F n w ↔ hammingNorm e = w := by
  simp [weightSphere]

/-- Canonical vector of exact Hamming weight `w` when `w ≤ n` over a nontrivial semiring:
`1` on the first `w` coordinates and `0` elsewhere. -/
@[expose] def canonicalWeightVec (F : Type*) [Zero F] [One F] (n w : ℕ) : Fin n → F :=
  fun i => if i.val < w then 1 else 0

/-- `canonicalWeightVec F n w` has exact Hamming weight `w` whenever `w ≤ n` and `Nontrivial F`. -/
theorem hammingNorm_canonicalWeightVec {F : Type*} [Semiring F] [Nontrivial F] [DecidableEq F]
    {n w : ℕ} (hw : w ≤ n) :
    hammingNorm (canonicalWeightVec F n w) = w := by
  simp only [hammingNorm]
  have hmem : ∀ i : Fin n, canonicalWeightVec F n w i ≠ 0 ↔ i.val < w := fun i => by
    by_cases h : i.val < w <;> simp [canonicalWeightVec, h]
  have hcard : (Finset.univ.filter fun i : Fin n => canonicalWeightVec F n w i ≠ 0).card =
      Fintype.card (Fin w) := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (hmem i).mp (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin w => x.val) h))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hw⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem _).mpr j.isLt⟩, rfl⟩)
  simpa using hcard

/-- The exact-weight sphere `weightSphere F n w` is nonempty whenever `w ≤ n`. -/
theorem weightSphere_nonempty {F : Type*} [Semiring F] [Nontrivial F] [Fintype F] [DecidableEq F]
    {n w : ℕ} (hw : w ≤ n) : (weightSphere F n w).Nonempty :=
  ⟨canonicalWeightVec F n w, mem_weightSphere.mpr (hammingNorm_canonicalWeightVec hw)⟩

instance instNonemptyWeightSphere {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : SDParams) : Nonempty ↥(weightSphere F p.cols p.weight) :=
  (weightSphere_nonempty p.weight_le_cols).coe_sort

/-- A probabilistic Syndrome Decoding search solver. -/
abbrev SDSolver (F : Type) (r n : ℕ) : Type :=
  SDInstance F r n → ProbComp (Fin n → F)

/-- A probabilistic Syndrome Decoding distinguisher. -/
abbrev SDDistinguisher (F : Type) (r n : ℕ) : Type :=
  SDInstance F r n → ProbComp Bool

/-- The Syndrome Decoding search experiment over finite field `F` at parameters `p`:
draw uniform `H` and uniform exact-weight-`w` error `e`, pass `⟨H, H *ᵥ e, w⟩` to `A`, and accept
iff the solver's output `e'` satisfies `inst.IsSolution e'`. -/
@[expose] noncomputable def sdSearchExperiment (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : SDParams) (A : SDSolver F p.rows p.cols) : Experiment := do
  let H ← $ᵗ Matrix (Fin p.rows) (Fin p.cols) F
  let e ← $ᵗ ↥(weightSphere F p.cols p.weight)
  let inst : SDInstance F p.rows p.cols := ⟨H, Cslib.Code.syndrome H e.val, p.weight⟩
  let e' ← A inst
  return decide (inst.IsSolution e')

/-- The Syndrome Decoding search game (`Game := PMF Bool`). -/
@[expose] noncomputable def sdSearchGame (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : SDParams) (A : SDSolver F p.rows p.cols) : Game :=
  ProbComp.eval (sdSearchExperiment F p A)

/-- The real Syndrome Decoding decision experiment: sample `H` uniformly and `s = H *ᵥ e` for a
uniform exact-weight-`w` error `e`. -/
@[expose] noncomputable def sdRealExperiment (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : SDParams) (D : SDDistinguisher F p.rows p.cols) : Experiment := do
  let H ← $ᵗ Matrix (Fin p.rows) (Fin p.cols) F
  let e ← $ᵗ ↥(weightSphere F p.cols p.weight)
  D ⟨H, Cslib.Code.syndrome H e.val, p.weight⟩

/-- The real Syndrome Decoding decision game (`Game := PMF Bool`). -/
@[expose] noncomputable def sdRealGame (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : SDParams) (D : SDDistinguisher F p.rows p.cols) : Game :=
  ProbComp.eval (sdRealExperiment F p D)

/-- The uniform Syndrome Decoding decision experiment: sample `H` and `s` independently and
uniformly. -/
@[expose] noncomputable def sdUniformExperiment (F : Type) [Field F] [Fintype F]
    (p : SDParams) (D : SDDistinguisher F p.rows p.cols) : Experiment := do
  let H ← $ᵗ Matrix (Fin p.rows) (Fin p.cols) F
  let s ← $ᵗ (Fin p.rows → F)
  D ⟨H, s, p.weight⟩

/-- The uniform Syndrome Decoding decision game (`Game := PMF Bool`). -/
@[expose] noncomputable def sdUniformGame (F : Type) [Field F] [Fintype F]
    (p : SDParams) (D : SDDistinguisher F p.rows p.cols) : Game :=
  ProbComp.eval (sdUniformExperiment F p D)

/-! ### 3. Asymptotic SD hardness predicates -/

/-- Asymptotic Search Syndrome Decoding hardness against adversary class `Admissible`:
novel to this library. Parameterized by an arbitrary finite-field schedule `F`, parameter schedule
`P`, and caller-supplied adversary class `Admissible`, asserting negligible `Game.succProbability`
in `sdSearchGame` (sampling exact weight `P.weight` from `weightSphere` and accepting bounded
weight `≤ P.weight`). Related to worst-case NP-completeness of binary Syndrome Decoding
([BerlekampMcElieceVanTilborg1978]) when `F κ = ZMod 2` and `Admissible` is an efficient solver
class; plausible for standard non-degenerate growing code-based parameter regimes (where
information-set decoding takes superpolynomial time), and false on degenerate schedules such as
`weight = 0` or `weight = 1`. -/
@[expose] def SDSearchHard (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → SDParams)
    (Admissible : (∀ κ, SDSolver (F κ) (P κ).rows (P κ).cols) → Prop) : Prop :=
  Game.Indistinguishable (fun A κ => sdSearchGame (F κ) (P κ) (A κ))
    (fun _ _ => PMF.pure false) Admissible

/-- Asymptotic Decision Syndrome Decoding hardness against distinguisher class `Admissible`:
novel to this library. Parameterized by an arbitrary finite-field schedule `F`, parameter schedule
`P`, and caller-supplied distinguisher class `Admissible`, asserting negligible `Game.advantage`
between `sdRealGame` (sampling exact weight `P.weight` from `weightSphere`) and `sdUniformGame`.
This is an unstructured uniform-matrix classical `ProbComp` counterpart to structured binary
quasi-cyclic syndrome distinguishing (`HQC.NativeQuantumTwoDQCSDP` / `[HQC2026]`), which uses
quasi-cyclic `[I_n | rot(h)]` with parity-constrained `h`, split weight-`(w, w)` blocks, and
native quantum tests; neither implies the other. Plausible for standard non-degenerate growing
code-based parameter regimes under efficient distinguisher classes, and false on degenerate
schedules such as `weight = 0`. -/
@[expose] def SDDecisionHard (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → SDParams)
    (Admissible : (∀ κ, SDDistinguisher (F κ) (P κ).rows (P κ).cols) → Prop) : Prop :=
  Game.Indistinguishable (fun D κ => sdRealGame (F κ) (P κ) (D κ))
    (fun D κ => sdUniformGame (F κ) (P κ) (D κ)) Admissible

/-! ### 4. Negative attack witnesses (`w = 0` and `w = 1`) -/

/-- The trivial zero-vector solver returning `0 : Fin n → F`. -/
@[expose] def sdZeroSolver {F : Type} [Zero F] {r n : ℕ} : SDSolver F r n :=
  fun _ => pure 0

/-- The zero-syndrome distinguisher returning `decide (inst.syndrome = 0)`. -/
@[expose] def sdZeroDistinguisher {F : Type} [Zero F] [DecidableEq F] {r n : ℕ} :
    SDDistinguisher F r n :=
  fun inst => pure (decide (inst.syndrome = 0))

/-- **Negative search attack (`w = 0`):** on any weight-`0` SD parameter set, `sdZeroSolver`
succeeds with probability `1`. -/
theorem succProbability_sdSearchGame_zeroSolver_weight_zero (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hw : p.weight = 0) :
    Game.succProbability (sdSearchGame F p sdZeroSolver) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  simp only [sdSearchGame, sdSearchExperiment, sdZeroSolver, pmf_norm]
  drop_uniform with H
  drop_uniform with e
  have he0 : e.val = 0 := hammingNorm_eq_zero.mp (hw ▸ mem_weightSphere.mp e.property)
  simp [SDInstance.IsSolution, hw, he0]

/-- Exact acceptance probability of `sdZeroDistinguisher` in `sdUniformGame`: `|F|^{-r}`. -/
theorem succProbability_sdUniformGame_zeroDistinguisher (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) :
    Game.succProbability (sdUniformGame F p sdZeroDistinguisher) =
      (Fintype.card F : ℝ≥0)⁻¹ ^ p.rows := by
  have hlaw : sdUniformGame F p sdZeroDistinguisher =
      (PMF.uniformOfFintype (Fin p.rows → F)).bind (fun s => PMF.pure (decide (s = 0))) := by
    simp only [sdUniformGame, sdUniformExperiment, sdZeroDistinguisher, pmf_norm,
      ProbComp.eval_uniform]
    drop_uniform with H
  rw [hlaw, succProbability_uniform_decide_eq_zero]

/-- **Negative decision attack (`w = 0`):** on any weight-`0` SD parameter set,
`sdZeroDistinguisher` achieves exact advantage `1 - |F|^{-r}`. -/
theorem advantage_sdZeroDistinguisher_weight_zero (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hw : p.weight = 0) :
    Game.advantage (sdRealGame F p sdZeroDistinguisher)
        (sdUniformGame F p sdZeroDistinguisher) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ ^ p.rows := by
  have hreal : sdRealGame F p sdZeroDistinguisher = PMF.pure true := by
    simp only [sdRealGame, sdRealExperiment, sdZeroDistinguisher, pmf_norm]
    drop_uniform with H
    drop_uniform with e
    have he0 : e.val = 0 := hammingNorm_eq_zero.mp (hw ▸ mem_weightSphere.mp e.property)
    simp [he0]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq,
    succProbability_sdUniformGame_zeroDistinguisher]

/-- **Quantitative decision attack (`w = 0`):** for `1 ≤ p.rows`,
`sdZeroDistinguisher` achieves advantage at least `1 / 2`. -/
theorem half_le_advantage_sdZeroDistinguisher_weight_zero (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hw : p.weight = 0) (hr : 1 ≤ p.rows) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage (sdRealGame F p sdZeroDistinguisher)
        (sdUniformGame F p sdZeroDistinguisher) := by
  rw [advantage_sdZeroDistinguisher_weight_zero F p hw]
  exact half_le_one_sub_inv_pow_nnreal hr (Nat.succ_le_of_lt Fintype.one_lt_card)

/-- Computable column-lookup solver for weight-`1` Syndrome Decoding over any field `F`:
if `s = 0`, scan for a zero column `H.col j = 0` and return `Pi.single j 1`; otherwise pick a
nonzero syndrome coordinate `i₀` and scan columns `j` for `c_j = s i₀ * (H i₀ j)⁻¹` matching
`H *ᵥ (Pi.single j c_j) = s`. -/
@[expose] def sdWeightOneFind {F : Type*} [Field F] [DecidableEq F] {r n : ℕ}
    (inst : SDInstance F r n) : Fin n → F :=
  let H := inst.parityCheck
  let s := inst.syndrome
  match (List.finRange r).find? (fun i => decide (s i ≠ 0)) with
  | none =>
      match (List.finRange n).find? (fun j => decide (H.col j = 0)) with
      | some j => Pi.single j 1
      | none => 0
  | some i₀ =>
      match (List.finRange n).find? (fun j =>
        decide (H i₀ j ≠ 0 ∧ Cslib.Code.syndrome H (Pi.single j (s i₀ * (H i₀ j)⁻¹)) = s)) with
      | some j => Pi.single j (s i₀ * (H i₀ j)⁻¹)
      | none => 0

/-- Deterministic column-lookup solver as an `SDSolver`. -/
@[expose] def sdWeightOneSolver {F : Type} [Field F] [DecidableEq F] {r n : ℕ} :
    SDSolver F r n :=
  fun inst => pure (sdWeightOneFind inst)

/-- Algebraic correctness of `sdWeightOneFind`: whenever a weight-`1` witness `e` produces
`inst.syndrome`, `sdWeightOneFind inst` returns an exact weight-`1` solution. -/
theorem sdWeightOneFind_isExactSolution {F : Type*} [Field F] [DecidableEq F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) {e : Fin n → F} (he : hammingNorm e = 1) :
    (SDInstance.mk H (Cslib.Code.syndrome H e) 1).IsExactSolution
      (sdWeightOneFind ⟨H, Cslib.Code.syndrome H e, 1⟩) := by
  obtain ⟨j₀, c₀, hc₀, rfl⟩ := hammingNorm_eq_one_iff.mp he
  set s := Cslib.Code.syndrome H (Pi.single j₀ c₀)
  have hs_entry : ∀ i : Fin r, s i = H i j₀ * c₀ := by
    intro i
    simp [s, Cslib.Code.syndrome_eq, mul_comm]
  dsimp only [sdWeightOneFind]
  cases hfind_s : (List.finRange r).find? (fun i => decide (s i ≠ 0)) with
  | none =>
      have hs0 : s = 0 := funext fun i => by
        have h := List.find?_eq_none.mp hfind_s i (List.mem_finRange i)
        simpa using h
      have hcol0 : H.col j₀ = 0 := funext fun i => by
        have hi : H i j₀ * c₀ = 0 := by simpa [hs0] using (hs_entry i).symm
        exact (mul_eq_zero.mp hi).resolve_right hc₀
      have hex : ∃ j ∈ List.finRange n, decide (H.col j = 0) = true :=
        ⟨j₀, List.mem_finRange j₀, decide_eq_true hcol0⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hj_b := List.find?_some hj
      have hj_prop : H.col j = 0 := of_decide_eq_true hj_b
      rw [hj]
      refine ⟨hammingNorm_single_of_ne_zero j one_ne_zero, ?_⟩
      ext i
      have hcol_i : H i j = 0 := congrFun hj_prop i
      simp [hs0, Cslib.Code.syndrome_eq, Matrix.mulVec, dotProduct, Pi.single_apply, hcol_i]
  | some i₀ =>
      dsimp only
      have hi₀_b := List.find?_some hfind_s
      have hi₀ : s i₀ ≠ 0 := of_decide_eq_true hi₀_b
      have hHij₀ : H i₀ j₀ ≠ 0 := by
        intro h0
        have := hs_entry i₀
        rw [h0, zero_mul] at this
        exact hi₀ this
      have hc₀_eq : s i₀ * (H i₀ j₀)⁻¹ = c₀ := by
        rw [hs_entry i₀, mul_comm (H i₀ j₀) c₀, mul_assoc, mul_inv_cancel₀ hHij₀, mul_one]
      have hex : ∃ j ∈ List.finRange n,
          decide (H i₀ j ≠ 0 ∧ Cslib.Code.syndrome H (Pi.single j (s i₀ * (H i₀ j)⁻¹)) = s) =
            true :=
        ⟨j₀, List.mem_finRange j₀, decide_eq_true ⟨hHij₀, by rw [hc₀_eq]⟩⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hj_b := List.find?_some hj
      obtain ⟨hHij, hsyn⟩ := of_decide_eq_true hj_b
      rw [hj]
      refine ⟨hammingNorm_single_of_ne_zero j (mul_ne_zero hi₀ (inv_ne_zero hHij)), hsyn⟩

/-- **Negative search attack (`w = 1`):** on any weight-`1` SD parameter set, the computable
column-lookup solver `sdWeightOneSolver` achieves `Game.succProbability = 1`. -/
theorem succProbability_sdSearchGame_weightOneSolver (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hw : p.weight = 1) :
    Game.succProbability (sdSearchGame F p sdWeightOneSolver) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  simp only [sdSearchGame, sdSearchExperiment, sdWeightOneSolver, pmf_norm]
  drop_uniform with H
  drop_uniform with e
  have he1 : hammingNorm e.val = 1 := hw ▸ mem_weightSphere.mp e.property
  have hsol := (sdWeightOneFind_isExactSolution H he1).isSolution
  exact congrArg PMF.pure (decide_eq_true ⟨hsol.1.trans_eq hw.symm, hsol.2⟩)

/-! ### 5. Non-vacuity witnesses (`succProbability < 1` and `advantage = 0 < 1`) -/

/-- **Non-vacuity of `sdSearchGame`:** for any positive weight `1 ≤ p.weight`, the constant zero
solver `sdZeroSolver` succeeds with exact probability `|F|^{-r}`. -/
theorem succProbability_sdSearchGame_zeroSolver_pos (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hw : 1 ≤ p.weight) :
    Game.succProbability (sdSearchGame F p sdZeroSolver) =
      (Fintype.card F : ℝ≥0)⁻¹ ^ p.rows := by
  have heq : sdSearchGame F p sdZeroSolver =
      (PMF.uniformOfFintype (Matrix (Fin p.rows) (Fin p.cols) F)).bind fun H =>
        (PMF.uniformOfFintype ↥(weightSphere F p.cols p.weight)).bind fun e =>
          PMF.pure (decide (H *ᵥ e.val = 0)) := by
    simp only [sdSearchGame, sdSearchExperiment, sdZeroSolver, pmf_norm, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun H => congrArg (PMF.bind _) (funext fun e =>
      congrArg PMF.pure (decide_eq_decide.mpr ?_)))
    simp [SDInstance.IsSolution, eq_comm]
  rw [heq]
  exact succProbability_bind_uniform_syndrome_eq_zero
    (fun (H : Matrix (Fin p.rows) (Fin p.cols) F) (e : ↥(weightSphere F p.cols p.weight)) =>
      H *ᵥ e.val)
    fun e => uniformOfFintype_map_mulVec e.val fun h0 => by
      have hw0 : p.weight = 0 := by simpa [h0] using (mem_weightSphere.mp e.property).symm
      omega

/-- **Non-vacuity bound (`< 1`):** on any non-degenerate SD parameter set (`1 ≤ p.rows`,
`1 ≤ p.weight`), `sdZeroSolver` has `Game.succProbability < 1`. -/
theorem succProbability_sdSearchGame_zeroSolver_lt_one (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : SDParams) (hr : 1 ≤ p.rows) (hw : 1 ≤ p.weight) :
    Game.succProbability (sdSearchGame F p sdZeroSolver) < 1 := by
  rw [succProbability_sdSearchGame_zeroSolver_pos F p hw]
  exact inv_pow_lt_one_nnreal hr (Nat.succ_le_of_lt Fintype.one_lt_card)

/-- Constant-`false` dummy distinguisher for Syndrome Decoding. -/
@[expose] def sdDummyDistinguisher {F : Type} {r n : ℕ} : SDDistinguisher F r n :=
  fun _ => pure false

/-- **Decision non-vacuity (`= 0 < 1`):** `sdDummyDistinguisher` achieves advantage `0`. -/
theorem advantage_sdDummyDistinguisher (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : SDParams) :
    Game.advantage (sdRealGame F p sdDummyDistinguisher)
      (sdUniformGame F p sdDummyDistinguisher) = 0 := by
  have h1 : sdRealGame F p sdDummyDistinguisher = PMF.pure false := by
    simp only [sdRealGame, sdRealExperiment, sdDummyDistinguisher, pmf_norm, ProbComp.eval_uniform]
    rw [PMF.bind_const, PMF.bind_const]
  have h2 : sdUniformGame F p sdDummyDistinguisher = PMF.pure false := by
    simp only [sdUniformGame, sdUniformExperiment, sdDummyDistinguisher, pmf_norm,
      ProbComp.eval_uniform]
    rw [PMF.bind_const, PMF.bind_const]
  rw [h1, h2, Game.advantage_self]

/-! ### 6. Asymptotic refutations on broken parameter schedules -/

/-- `SDSearchHard` fails on any parameter schedule with `weight = 0` whenever `sdZeroSolver` is
admissible. -/
theorem not_sdSearchHard_weight_zero (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → SDParams) (hw : ∀ κ, (P κ).weight = 0)
    (Admissible : (∀ κ, SDSolver (F κ) (P κ).rows (P κ).cols) → Prop)
    (hadm : Admissible (fun _ => sdZeroSolver)) :
    ¬ SDSearchHard F P Admissible := fun hhard =>
  not_negligible_of_eventually_eq_one
    (Filter.Eventually.of_forall fun κ =>
      succProbability_sdSearchGame_zeroSolver_weight_zero (F κ) (P κ) (hw κ))
    ((Game.indistinguishable_pure_false_iff _ _).mp hhard (fun _ => sdZeroSolver) hadm)

/-- `SDDecisionHard` fails on any parameter schedule with `weight = 0` and `1 ≤ rows` whenever
`sdZeroDistinguisher` is admissible. -/
theorem not_sdDecisionHard_weight_zero (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → SDParams) (hw : ∀ κ, (P κ).weight = 0)
    (hr : ∀ κ, 1 ≤ (P κ).rows)
    (Admissible : (∀ κ, SDDistinguisher (F κ) (P κ).rows (P κ).cols) → Prop)
    (hadm : Admissible (fun _ => sdZeroDistinguisher)) :
    ¬ SDDecisionHard F P Admissible := fun hhard =>
  not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (Filter.Eventually.of_forall fun κ =>
      half_le_advantage_sdZeroDistinguisher_weight_zero (F κ) (P κ) (hw κ) (hr κ))
    (hhard (fun _ => sdZeroDistinguisher) hadm)

/-- `SDSearchHard` fails on any parameter schedule with `weight = 1` whenever `sdWeightOneSolver`
is admissible. -/
theorem not_sdSearchHard_weight_one (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → SDParams) (hw : ∀ κ, (P κ).weight = 1)
    (Admissible : (∀ κ, SDSolver (F κ) (P κ).rows (P κ).cols) → Prop)
    (hadm : Admissible (fun _ => sdWeightOneSolver)) :
    ¬ SDSearchHard F P Admissible := fun hhard =>
  not_negligible_of_eventually_eq_one
    (Filter.Eventually.of_forall fun κ =>
      succProbability_sdSearchGame_weightOneSolver (F κ) (P κ) (hw κ))
    ((Game.indistinguishable_pure_false_iff _ _).mp hhard (fun _ => sdWeightOneSolver) hadm)

/-- Concrete binary (`ZMod 2`) non-vacuity witness at `r = 1, n = 2, w = 1`: `sdZeroSolver`
has `Game.succProbability = 1 / 2 < 1` while `sdWeightOneSolver` achieves `1`. -/
private example :
    let p : SDParams := ⟨1, 2, 1, by omega⟩
    Game.succProbability (sdSearchGame (ZMod 2) p sdZeroSolver) < 1 ∧
      Game.succProbability (sdSearchGame (ZMod 2) p sdWeightOneSolver) = 1 ∧
      Game.advantage (sdRealGame (ZMod 2) p sdDummyDistinguisher)
        (sdUniformGame (ZMod 2) p sdDummyDistinguisher) < 1 := by
  dsimp only
  refine ⟨succProbability_sdSearchGame_zeroSolver_lt_one (ZMod 2) ⟨1, 2, 1, by omega⟩
      le_rfl le_rfl,
    succProbability_sdSearchGame_weightOneSolver (ZMod 2) ⟨1, 2, 1, by omega⟩ rfl, ?_⟩
  rw [advantage_sdDummyDistinguisher]
  norm_num

end SyndromeDecoding

end Cslib.Crypto.PostQuantum
