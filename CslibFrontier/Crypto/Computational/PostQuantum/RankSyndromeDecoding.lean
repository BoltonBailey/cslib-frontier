/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.PostQuantum.SyndromeDecoding
public import CslibFrontier.Foundations.LinearAlgebra.LinearSolve
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.UniformRelabel

/-!
# Rank Syndrome Decoding over finite fields

This module defines the canonical search and decision Rank Syndrome Decoding (RSD) games in the
matrix rank metric over an arbitrary finite field `F`, using Mathlib's `Matrix.rank` directly.

An error matrix `E : Matrix (Fin m) (Fin n) F` has rank `E.rank`.
A public linear syndrome map is represented by `r` check matrices
`H : Fin r → Matrix (Fin m) (Fin n) F` via the Frobenius pairing
`rsdSyndrome H E i := ∑ a : Fin m, H i a ⬝ᵥ E a`. This representation encompasses both
`𝔽_{q^m}`-linear rank-metric parity-check matrices (viewed as `r` `𝔽_q`-linear syndrome checks)
and left matrix parity checks `H₀ * E` (`RSDInstance.ofLeftMatrixCheck`), while giving the exact
syndrome space `Fin r → F` of cardinality `|F| ^ r`.

## Main definitions

* `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.RSDParams`: rank-syndrome parameter record
  `(checks, rows, cols, rankBound)` with `rankBound ≤ min rows cols`.
* `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.RSDInstance`: concrete RSD instance `(H, s, w)`
  with `IsSolution`, `IsExactSolution`, and `ofLeftMatrixCheck`.
* `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.diagRankMatrix`,
  `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rankSphere`: canonical
  rank-`w` diagonal matrix and exact-rank sphere `{E | E.rank = w}`.
* `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rsdSearchExperiment`,
  `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rsdSearchGame`,
  `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rsdRealExperiment`,
  `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rsdRealGame`,
  `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rsdUniformExperiment`,
  `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rsdUniformGame`: canonical search and decision RSD
  experiments and games.
* `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.RSDSearchHard`,
  `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.RSDDecisionHard`: asymptotic RSD hardness
  predicates (novel to this library).
* `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rsdZeroSolver`,
  `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rsdZeroDistinguisher`,
  `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rsdLinearPreimageFind`,
  `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rsdLinearPreimageSolver`,
  `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rsdDummyDistinguisher`: explicit attack and
  non-vacuity adversaries.

## Main results

* `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rank_diagRankMatrix`,
  `Cslib.Crypto.PostQuantum.RankSyndromeDecoding.rankSphere_nonempty`: every rank `w ≤ min m n`
  is realized over every field `F`.
* `succProbability_rsdSearchGame_zeroSolver_rank_zero`,
  `advantage_rsdZeroDistinguisher_rank_zero`,
  `half_le_advantage_rsdZeroDistinguisher_rank_zero`:
  exact `w = 0` search (`succProbability = 1`) and decision (`advantage = 1 - |F|^{-r} ≥ 1/2`)
  attacks.
* `rsdSyndrome_rsdLinearPreimageFind`, `rsdLinearPreimageFind_eq_zero`,
  `succProbability_rsdSearchGame_linearPreimageSolver_of_min_le`:
  computable elimination preimage solver and rank-degenerate `w ≥ min m n` attack achieving
  `succProbability = 1`.
* `succProbability_rsdSearchGame_zeroSolver_pos`,
  `succProbability_rsdSearchGame_zeroSolver_lt_one`,
  `advantage_rsdDummyDistinguisher`: non-vacuity bounds (`< 1` and `= 0`) on non-degenerate
  parameters.
* `not_rsdSearchHard_rank_zero`, `not_rsdDecisionHard_rank_zero`,
  `not_rsdSearchHard_rank_degenerate`: refutations of the asymptotic hardness predicates on
  broken parameter schedules.

## References

* P. Gaborit and G. Zémor, *On the Hardness of the Decoding and the Minimum Distance Problems for
  Rank Codes*, IEEE Trans. Inform. Theory 62(12), 2016 ([GaboritZemor2016]).
-/

public section

namespace Cslib.Crypto.PostQuantum.RankSyndromeDecoding

open Matrix Cslib.Probability
open scoped NNReal

/-! ### 1. Matrix rank helpers, linear syndrome map, and 4-tier `simp` / `grind` API -/

/-- Matrix rank is bounded above by `min m n`. -/
theorem rank_le_min {F : Type*} [Field F] {m n : ℕ} (E : Matrix (Fin m) (Fin n) F) :
    E.rank ≤ min m n :=
  le_min (by simpa using E.rank_le_card_height) (by simpa using E.rank_le_card_width)

scoped grind_pattern rank_le_min => Matrix.rank E

/-- Canonical `m × n` diagonal matrix with `w` ones on the leading diagonal and zeros elsewhere. -/
@[expose] def diagRankMatrix (F : Type*) [Zero F] [One F] (m n w : ℕ) :
    Matrix (Fin m) (Fin n) F :=
  Matrix.of fun a b => if a.val = b.val ∧ a.val < w then 1 else 0

/-- Matrix-vector product of `diagRankMatrix F m n w` truncates to the first `w` coordinates. -/
theorem diagRankMatrix_mulVec {F : Type*} [Semiring F] {m n w : ℕ} (hw : w ≤ n)
    (x : Fin n → F) (a : Fin m) :
    (diagRankMatrix F m n w *ᵥ x) a =
      if h : a.val < w then x ⟨a.val, lt_of_lt_of_le h hw⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, diagRankMatrix, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a.val, lt_of_lt_of_le h hw⟩]
    · simp [h]
    · intro b _ hb
      have hne : a.val ≠ b.val := fun heq => hb (Fin.ext heq.symm)
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · exact Finset.sum_eq_zero fun b _ => by simp [h]

/-- `diagRankMatrix F m n w` has exact rank `w` whenever `w ≤ min m n`. -/
theorem rank_diagRankMatrix (F : Type*) [Field F] {m n w : ℕ} (hw : w ≤ min m n) :
    (diagRankMatrix F m n w).rank = w := by
  have hwm : w ≤ m := (le_min_iff.mp hw).1
  have hwn : w ≤ n := (le_min_iff.mp hw).2
  set S : Submodule F (Fin m → F) :=
    { carrier := {v | ∀ a : Fin m, w ≤ a.val → v a = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hx hy a ha => by simp [hx a ha, hy a ha]
      smul_mem' := fun c _ hx a ha => by simp [hx a ha] }
  have hrange : LinearMap.range (diagRankMatrix F m n w).mulVecLin = S := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, S]
    constructor
    · rintro ⟨x, rfl⟩ a ha
      rw [diagRankMatrix_mulVec hwn x a, dite_eq_right (by omega)]
    · intro hv
      refine ⟨fun b => if h : b.val < w then v ⟨b.val, lt_of_lt_of_le h hwm⟩ else 0,
        funext fun a => ?_⟩
      rw [diagRankMatrix_mulVec hwn]
      split_ifs with h
      · rfl
      · exact (hv a (by omega)).symm
  let e : S ≃ₗ[F] (Fin w → F) :=
    { toFun := fun v i => v.val ⟨i.val, lt_of_lt_of_le i.isLt hwm⟩
      invFun := fun u =>
        ⟨fun a => if h : a.val < w then u ⟨a.val, h⟩ else 0,
         fun a ha => by simp [show ¬ a.val < w by omega]⟩
      left_inv := fun v => Subtype.ext <| funext fun a => by
        dsimp only
        split_ifs with h
        · rfl
        · exact (v.property a (by omega)).symm
      right_inv := fun u => funext fun i => by simp [i.isLt]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← Matrix.finrank_range_mulVecLin, hrange, e.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Linear Frobenius syndrome map: applies `r` parity-check matrices `H` to `E`. -/
@[expose] def rsdSyndrome {F : Type*} [Semiring F] {r m n : ℕ}
    (H : Fin r → Matrix (Fin m) (Fin n) F) (E : Matrix (Fin m) (Fin n) F) : Fin r → F :=
  fun i => ∑ a : Fin m, H i a ⬝ᵥ E a

/-- Coordinate evaluation of `rsdSyndrome`. -/
@[simp, scoped grind =]
theorem rsdSyndrome_apply {F : Type*} [Semiring F] {r m n : ℕ}
    (H : Fin r → Matrix (Fin m) (Fin n) F) (E : Matrix (Fin m) (Fin n) F) (i : Fin r) :
    rsdSyndrome H E i = ∑ a : Fin m, H i a ⬝ᵥ E a :=
  rfl

/-- `rsdSyndrome` vanishes on the zero error matrix. -/
@[simp, scoped grind =]
theorem rsdSyndrome_zero {F : Type*} [Semiring F] {r m n : ℕ}
    (H : Fin r → Matrix (Fin m) (Fin n) F) :
    rsdSyndrome H 0 = 0 := by
  ext i
  simp [rsdSyndrome, dotProduct]

/-- `rsdSyndrome` is additive in the error matrix `E`. -/
@[simp, scoped grind =]
theorem rsdSyndrome_add {F : Type*} [Semiring F] {r m n : ℕ}
    (H : Fin r → Matrix (Fin m) (Fin n) F) (E₁ E₂ : Matrix (Fin m) (Fin n) F) :
    rsdSyndrome H (E₁ + E₂) = rsdSyndrome H E₁ + rsdSyndrome H E₂ := by
  ext i
  simp [rsdSyndrome, dotProduct, mul_add, Finset.sum_add_distrib]

/-- `rsdSyndrome` is additive in the check-matrix tuple `H`. -/
theorem rsdSyndrome_add_left {F : Type*} [Semiring F] {r m n : ℕ}
    (H₁ H₂ : Fin r → Matrix (Fin m) (Fin n) F) (E : Matrix (Fin m) (Fin n) F) :
    rsdSyndrome (H₁ + H₂) E = rsdSyndrome H₁ E + rsdSyndrome H₂ E := by
  ext i
  simp [rsdSyndrome, dotProduct, add_mul, Finset.sum_add_distrib]

/-- `rsdSyndrome` vanishes on the zero check-matrix tuple. -/
@[simp]
theorem rsdSyndrome_zero_left {F : Type*} [Semiring F] {r m n : ℕ}
    (E : Matrix (Fin m) (Fin n) F) :
    rsdSyndrome (0 : Fin r → Matrix (Fin m) (Fin n) F) E = 0 := by
  ext i
  simp [rsdSyndrome, dotProduct]

/-! ### 2. Parameters, instances, exact-rank sphere, and canonical RSD games -/

/-- Fixed-parameter specification for Rank Syndrome Decoding: `checks` scalar syndrome equations
on `rows × cols` matrices over `F` of rank at most `rankBound ≤ min rows cols`. -/
structure RSDParams where
  /-- Number of scalar linear syndrome checks `r`. -/
  checks : ℕ
  /-- Matrix row dimension `m`. -/
  rows : ℕ
  /-- Matrix column dimension `n`. -/
  cols : ℕ
  /-- Target matrix rank bound `w`. -/
  rankBound : ℕ
  /-- The rank bound fits within `min rows cols`. -/
  rankBound_le_min : rankBound ≤ min rows cols

scoped grind_pattern RSDParams.rankBound_le_min => self.rankBound

/-- A concrete Rank Syndrome Decoding instance `(H, s, w)` over a ring `F`: a tuple of `r`
linear check matrices `H : Fin r → Matrix (Fin m) (Fin n) F`, target syndrome `s : Fin r → F`,
and rank bound `w`. -/
structure RSDInstance (F : Type*) (r m n : ℕ) where
  /-- Linear check matrices `H : Fin r → Matrix (Fin m) (Fin n) F`. -/
  checkMaps : Fin r → Matrix (Fin m) (Fin n) F
  /-- Target syndrome `s : Fin r → F`. -/
  syndrome : Fin r → F
  /-- Target matrix rank bound `w`. -/
  rankBound : ℕ

/-- Bounded-rank RSD solution predicate: `E.rank ≤ inst.rankBound` and
`rsdSyndrome inst.checkMaps E = inst.syndrome`. -/
@[expose] def RSDInstance.IsSolution {F : Type*} [Field F] {r m n : ℕ}
    (inst : RSDInstance F r m n) (E : Matrix (Fin m) (Fin n) F) : Prop :=
  E.rank ≤ inst.rankBound ∧ rsdSyndrome inst.checkMaps E = inst.syndrome

/-- Exact-rank RSD solution predicate: `E.rank = inst.rankBound` and
`rsdSyndrome inst.checkMaps E = inst.syndrome`. -/
@[expose] def RSDInstance.IsExactSolution {F : Type*} [Field F] {r m n : ℕ}
    (inst : RSDInstance F r m n) (E : Matrix (Fin m) (Fin n) F) : Prop :=
  E.rank = inst.rankBound ∧ rsdSyndrome inst.checkMaps E = inst.syndrome

/-- Every exact-rank RSD solution is a bounded-rank RSD solution. -/
theorem RSDInstance.IsExactSolution.isSolution {F : Type*} [Field F] {r m n : ℕ}
    {inst : RSDInstance F r m n} {E : Matrix (Fin m) (Fin n) F} (h : inst.IsExactSolution E) :
    inst.IsSolution E :=
  ⟨h.1.le, h.2⟩

/-- At rank bound `0`, `E` solves `inst` iff `E = 0` and `inst.syndrome = 0`. -/
@[simp, scoped grind =]
theorem RSDInstance.isSolution_rank_zero_iff {F : Type*} [Field F] {r m n : ℕ}
    {inst : RSDInstance F r m n} (hw : inst.rankBound = 0) (E : Matrix (Fin m) (Fin n) F) :
    inst.IsSolution E ↔ E = 0 ∧ inst.syndrome = 0 := by
  simp only [IsSolution, hw, Nat.le_zero, Matrix.rank_eq_zero_iff]
  constructor
  · rintro ⟨rfl, hs⟩
    exact ⟨rfl, by simpa using hs.symm⟩
  · rintro ⟨rfl, hs⟩
    exact ⟨rfl, by simp [hs]⟩

/-- Embed a left matrix parity check `H₀ * E = S` (`H₀ : Matrix (Fin r₀) (Fin m) F`,
`S : Matrix (Fin r₀) (Fin n) F`) into an `RSDInstance F (r₀ * n) m n`. -/
@[expose] def RSDInstance.ofLeftMatrixCheck {F : Type*} [Semiring F] {r₀ m n : ℕ}
    (H₀ : Matrix (Fin r₀) (Fin m) F) (S : Matrix (Fin r₀) (Fin n) F) (w : ℕ) :
    RSDInstance F (r₀ * n) m n where
  checkMaps idx :=
    let p := finProdFinEquiv.symm idx
    Matrix.of fun a b => if b = p.2 then H₀ p.1 a else 0
  syndrome idx :=
    let p := finProdFinEquiv.symm idx
    S p.1 p.2
  rankBound := w

/-- `rsdSyndrome` of `RSDInstance.ofLeftMatrixCheck` reproduces `H₀ * E` entry-by-entry. -/
@[scoped grind =]
theorem RSDInstance.rsdSyndrome_ofLeftMatrixCheck {F : Type*} [Semiring F] {r₀ m n : ℕ}
    (H₀ : Matrix (Fin r₀) (Fin m) F) (S : Matrix (Fin r₀) (Fin n) F) (w : ℕ)
    (E : Matrix (Fin m) (Fin n) F) (i : Fin r₀) (j : Fin n) :
    rsdSyndrome (RSDInstance.ofLeftMatrixCheck H₀ S w).checkMaps E (finProdFinEquiv (i, j)) =
      (H₀ * E) i j := by
  simp only [RSDInstance.ofLeftMatrixCheck, rsdSyndrome_apply, Equiv.symm_apply_apply,
    Matrix.of_apply, Matrix.mul_apply, dotProduct, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

open Classical in
/-- The finite sphere of `m × n` matrices over `F` of exact rank `w`. -/
@[expose] noncomputable def rankSphere (F : Type*) [Field F] [Fintype F] (m n w : ℕ) :
    Finset (Matrix (Fin m) (Fin n) F) :=
  Finset.univ.filter fun E => E.rank = w

/-- Membership in `rankSphere F m n w` is exact matrix rank `w`. -/
@[simp, scoped grind =]
theorem mem_rankSphere {F : Type*} [Field F] [Fintype F] {m n w : ℕ}
    {E : Matrix (Fin m) (Fin n) F} :
    E ∈ rankSphere F m n w ↔ E.rank = w := by
  classical
  simp [rankSphere]

/-- The exact-rank sphere `rankSphere F m n w` is nonempty whenever `w ≤ min m n`. -/
theorem rankSphere_nonempty {F : Type*} [Field F] [Fintype F] {m n w : ℕ} (hw : w ≤ min m n) :
    (rankSphere F m n w).Nonempty :=
  ⟨diagRankMatrix F m n w, mem_rankSphere.mpr (rank_diagRankMatrix F hw)⟩

instance instNonemptyRankSphere {F : Type*} [Field F] [Fintype F] (p : RSDParams) :
    Nonempty ↥(rankSphere F p.rows p.cols p.rankBound) :=
  (rankSphere_nonempty p.rankBound_le_min).coe_sort

/-- A probabilistic Rank Syndrome Decoding search solver. -/
abbrev RSDSolver (F : Type) (r m n : ℕ) : Type :=
  RSDInstance F r m n → ProbComp (Matrix (Fin m) (Fin n) F)

/-- A probabilistic Rank Syndrome Decoding distinguisher. -/
abbrev RSDDistinguisher (F : Type) (r m n : ℕ) : Type :=
  RSDInstance F r m n → ProbComp Bool

open Classical in
/-- The Rank Syndrome Decoding search experiment over finite field `F` at parameters `p`. -/
@[expose] noncomputable def rsdSearchExperiment (F : Type) [Field F] [Fintype F]
    (p : RSDParams) (A : RSDSolver F p.checks p.rows p.cols) : Experiment := do
  let H ← $ᵗ (Fin p.checks → Matrix (Fin p.rows) (Fin p.cols) F)
  let E ← $ᵗ ↥(rankSphere F p.rows p.cols p.rankBound)
  let inst : RSDInstance F p.checks p.rows p.cols := ⟨H, rsdSyndrome H E.val, p.rankBound⟩
  let E' ← A inst
  return decide (inst.IsSolution E')

/-- The Rank Syndrome Decoding search game (`Game := PMF Bool`). -/
@[expose] noncomputable def rsdSearchGame (F : Type) [Field F] [Fintype F]
    (p : RSDParams) (A : RSDSolver F p.checks p.rows p.cols) : Game :=
  ProbComp.eval (rsdSearchExperiment F p A)

/-- The real Rank Syndrome Decoding decision experiment. -/
@[expose] noncomputable def rsdRealExperiment (F : Type) [Field F] [Fintype F]
    (p : RSDParams) (D : RSDDistinguisher F p.checks p.rows p.cols) : Experiment := do
  let H ← $ᵗ (Fin p.checks → Matrix (Fin p.rows) (Fin p.cols) F)
  let E ← $ᵗ ↥(rankSphere F p.rows p.cols p.rankBound)
  D ⟨H, rsdSyndrome H E.val, p.rankBound⟩

/-- The real Rank Syndrome Decoding decision game (`Game := PMF Bool`). -/
@[expose] noncomputable def rsdRealGame (F : Type) [Field F] [Fintype F]
    (p : RSDParams) (D : RSDDistinguisher F p.checks p.rows p.cols) : Game :=
  ProbComp.eval (rsdRealExperiment F p D)

/-- The uniform Rank Syndrome Decoding decision experiment. -/
@[expose] noncomputable def rsdUniformExperiment (F : Type) [Field F] [Fintype F]
    (p : RSDParams) (D : RSDDistinguisher F p.checks p.rows p.cols) : Experiment := do
  let H ← $ᵗ (Fin p.checks → Matrix (Fin p.rows) (Fin p.cols) F)
  let s ← $ᵗ (Fin p.checks → F)
  D ⟨H, s, p.rankBound⟩

/-- The uniform Rank Syndrome Decoding decision game (`Game := PMF Bool`). -/
@[expose] noncomputable def rsdUniformGame (F : Type) [Field F] [Fintype F]
    (p : RSDParams) (D : RSDDistinguisher F p.checks p.rows p.cols) : Game :=
  ProbComp.eval (rsdUniformExperiment F p D)

/-! ### 3. Asymptotic RSD hardness predicates -/

/-- Asymptotic Search Rank Syndrome Decoding hardness against adversary class `Admissible`:
novel to this library. Parameterized by an arbitrary finite-field schedule `F`, parameter schedule
`P`, and caller-supplied adversary class `Admissible`, asserting negligible `Game.succProbability`
in `rsdSearchGame` (sampling exact rank `P.rankBound` from `rankSphere` and accepting bounded rank
`≤ P.rankBound`). Unlike the `𝔽_{q^m}`-linear parity-check formulation of Gaborit–Zémor
([GaboritZemor2016]), checks are drawn uniformly from unstructured `F`-linear matrix tuples
`Fin r → Matrix (Fin m) (Fin n) F` (matrix-code RSD); plausible for standard non-degenerate growing
rank-metric parameter regimes under efficient solver classes, and false on degenerate schedules such
as `rankBound = 0` or `min rows cols ≤ rankBound`. -/
@[expose] def RSDSearchHard (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    (P : ℕ → RSDParams)
    (Admissible : (∀ κ, RSDSolver (F κ) (P κ).checks (P κ).rows (P κ).cols) → Prop) : Prop :=
  Game.Indistinguishable (fun A κ => rsdSearchGame (F κ) (P κ) (A κ))
    (fun _ _ => PMF.pure false) Admissible

/-- Asymptotic Decision Rank Syndrome Decoding hardness against distinguisher class `Admissible`:
novel to this library. Parameterized by an arbitrary finite-field schedule `F`, parameter schedule
`P`, and caller-supplied distinguisher class `Admissible`, asserting negligible `Game.advantage`
between `rsdRealGame` (sampling exact rank `P.rankBound` from `rankSphere`) and `rsdUniformGame`.
Unlike the `𝔽_{q^m}`-linear parity-check formulation of Gaborit–Zémor ([GaboritZemor2016]), checks
are drawn uniformly from unstructured `F`-linear matrix tuples (matrix-code RSD); plausible for
standard non-degenerate growing rank-metric parameter regimes under efficient distinguisher classes,
and false on degenerate schedules such as `rankBound = 0`. -/
@[expose] def RSDDecisionHard (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    (P : ℕ → RSDParams)
    (Admissible : (∀ κ, RSDDistinguisher (F κ) (P κ).checks (P κ).rows (P κ).cols) → Prop) :
    Prop :=
  Game.Indistinguishable (fun D κ => rsdRealGame (F κ) (P κ) (D κ))
    (fun D κ => rsdUniformGame (F κ) (P κ) (D κ)) Admissible

/-! ### 4. Negative attack witnesses (`w = 0` and rank-degenerate `w ≥ min m n`) -/

/-- The trivial zero-matrix solver returning `0 : Matrix (Fin m) (Fin n) F`. -/
@[expose] def rsdZeroSolver {F : Type} [Zero F] {r m n : ℕ} : RSDSolver F r m n :=
  fun _ => pure 0

/-- The zero-syndrome distinguisher returning `decide (inst.syndrome = 0)`. -/
@[expose] def rsdZeroDistinguisher {F : Type} [Zero F] [DecidableEq F] {r m n : ℕ} :
    RSDDistinguisher F r m n :=
  fun inst => pure (decide (inst.syndrome = 0))

/-- Computable Gaussian-elimination preimage solver for `rsdSyndrome`: flattens
`inst.checkMaps` into an `(m * n) × r` matrix and applies `Cslib.LinearAlgebra.vecMulSolve`,
returning a matrix `E'` with `rsdSyndrome inst.checkMaps E' = inst.syndrome` whenever one exists,
and `0` otherwise. -/
@[expose] def rsdLinearPreimageFind {F : Type*} [Field F] [DecidableEq F] {r m n : ℕ}
    (inst : RSDInstance F r m n) : Matrix (Fin m) (Fin n) F :=
  let M : Matrix (Fin (m * n)) (Fin r) F :=
    Matrix.of fun idx i =>
      let p := finProdFinEquiv.symm idx
      inst.checkMaps i p.1 p.2
  let w : Fin (m * n) → F := Cslib.LinearAlgebra.vecMulSolve M inst.syndrome
  Matrix.of fun a b => w (finProdFinEquiv (a, b))

/-- Computable linear-algebra preimage solver wrapping `rsdLinearPreimageFind` as an `RSDSolver`:
returns a matrix `E'` with `rsdSyndrome inst.checkMaps E' = inst.syndrome` when one exists, and `0`
otherwise. -/
@[expose] def rsdLinearPreimageSolver {F : Type} [Field F] [DecidableEq F] {r m n : ℕ} :
    RSDSolver F r m n :=
  fun inst => pure (rsdLinearPreimageFind inst)

private theorem rsdSyndrome_unflatten {F : Type*} [CommSemiring F] {r m n : ℕ}
    (H : Fin r → Matrix (Fin m) (Fin n) F) (w : Fin (m * n) → F) :
    rsdSyndrome H (Matrix.of fun a b => w (finProdFinEquiv (a, b))) =
      w ᵥ* Matrix.of fun idx i => let p := finProdFinEquiv.symm idx; H i p.1 p.2 := by
  ext i
  rw [rsdSyndrome_apply, Matrix.vecMul, dotProduct, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.of_apply, Equiv.symm_apply_apply]
  exact mul_comm _ _

/-- Whenever `inst.syndrome` lies in the range of `rsdSyndrome inst.checkMaps`,
`rsdLinearPreimageFind inst` returns a valid preimage. -/
theorem rsdSyndrome_rsdLinearPreimageFind {F : Type*} [Field F] [DecidableEq F] {r m n : ℕ}
    (inst : RSDInstance F r m n)
    (h : ∃ E : Matrix (Fin m) (Fin n) F, rsdSyndrome inst.checkMaps E = inst.syndrome) :
    rsdSyndrome inst.checkMaps (rsdLinearPreimageFind inst) = inst.syndrome := by
  obtain ⟨E, hE⟩ := h
  let M : Matrix (Fin (m * n)) (Fin r) F :=
    Matrix.of fun idx i => let p := finProdFinEquiv.symm idx; inst.checkMaps i p.1 p.2
  have hw : ∃ w : Fin (m * n) → F, w ᵥ* M = inst.syndrome := by
    refine ⟨fun idx => let p := finProdFinEquiv.symm idx; E p.1 p.2, ?_⟩
    rw [← rsdSyndrome_unflatten]
    have hEq : (Matrix.of fun a b =>
        (fun idx => let p := finProdFinEquiv.symm idx; E p.1 p.2) (finProdFinEquiv (a, b))) = E :=
      Matrix.ext fun a b => by simp only [Matrix.of_apply, Equiv.symm_apply_apply]
    rw [hEq]
    exact hE
  dsimp only [rsdLinearPreimageFind]
  rw [rsdSyndrome_unflatten]
  exact Cslib.LinearAlgebra.vecMul_vecMulSolve M inst.syndrome hw

/-- When `inst.syndrome` has no `rsdSyndrome inst.checkMaps` preimage,
`rsdLinearPreimageFind inst` returns `0`. -/
theorem rsdLinearPreimageFind_eq_zero {F : Type*} [Field F] [DecidableEq F] {r m n : ℕ}
    (inst : RSDInstance F r m n)
    (h : ¬ ∃ E : Matrix (Fin m) (Fin n) F, rsdSyndrome inst.checkMaps E = inst.syndrome) :
    rsdLinearPreimageFind inst = 0 := by
  let M : Matrix (Fin (m * n)) (Fin r) F :=
    Matrix.of fun idx i => let p := finProdFinEquiv.symm idx; inst.checkMaps i p.1 p.2
  have hnw : ¬ ∃ w : Fin (m * n) → F, w ᵥ* M = inst.syndrome := by
    rintro ⟨w, hw⟩
    exact h ⟨Matrix.of fun a b => w (finProdFinEquiv (a, b)), by rw [rsdSyndrome_unflatten, hw]⟩
  have hz := Cslib.LinearAlgebra.vecMulSolve_eq_zero M inst.syndrome hnw
  change Matrix.of (fun a b => Cslib.LinearAlgebra.vecMulSolve M inst.syndrome
    (finProdFinEquiv (a, b))) = 0
  rw [hz]
  rfl

/-- **Negative search attack (`w = 0`):** on any rank-`0` RSD parameter set, `rsdZeroSolver`
succeeds with probability `1`. -/
theorem succProbability_rsdSearchGame_zeroSolver_rank_zero (F : Type) [Field F] [Fintype F]
    (p : RSDParams) (hw : p.rankBound = 0) :
    Game.succProbability (rsdSearchGame F p rsdZeroSolver) = 1 := by
  classical
  rw [Game.succProbability_eq_one_iff]
  simp only [rsdSearchGame, rsdSearchExperiment, rsdZeroSolver, pmf_norm]
  drop_uniform with H
  drop_uniform with E
  have hE0 : E.val = 0 := Matrix.rank_eq_zero_iff.mp (hw ▸ mem_rankSphere.mp E.property)
  simp [RSDInstance.IsSolution, hw, hE0]

/-- Exact acceptance probability of `rsdZeroDistinguisher` in `rsdUniformGame`: `|F|^{-r}`. -/
theorem succProbability_rsdUniformGame_zeroDistinguisher (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : RSDParams) :
    Game.succProbability (rsdUniformGame F p rsdZeroDistinguisher) =
      (Fintype.card F : ℝ≥0)⁻¹ ^ p.checks := by
  have hlaw : rsdUniformGame F p rsdZeroDistinguisher =
      (PMF.uniformOfFintype (Fin p.checks → F)).bind (fun s => PMF.pure (decide (s = 0))) := by
    simp only [rsdUniformGame, rsdUniformExperiment, rsdZeroDistinguisher, pmf_norm,
      ProbComp.eval_uniform]
    drop_uniform with H
  rw [hlaw, succProbability_uniform_decide_eq_zero]

/-- **Negative decision attack (`w = 0`):** on any rank-`0` RSD parameter set,
`rsdZeroDistinguisher` achieves exact advantage `1 - |F|^{-r}`. -/
theorem advantage_rsdZeroDistinguisher_rank_zero (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : RSDParams) (hw : p.rankBound = 0) :
    Game.advantage (rsdRealGame F p rsdZeroDistinguisher)
        (rsdUniformGame F p rsdZeroDistinguisher) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ ^ p.checks := by
  have hreal : rsdRealGame F p rsdZeroDistinguisher = PMF.pure true := by
    simp only [rsdRealGame, rsdRealExperiment, rsdZeroDistinguisher, pmf_norm]
    drop_uniform with H
    drop_uniform with E
    have hE0 : E.val = 0 := Matrix.rank_eq_zero_iff.mp (hw ▸ mem_rankSphere.mp E.property)
    simp [hE0]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq,
    succProbability_rsdUniformGame_zeroDistinguisher]

/-- **Quantitative decision attack (`w = 0`):** for `1 ≤ p.checks`,
`rsdZeroDistinguisher` achieves advantage at least `1 / 2`. -/
theorem half_le_advantage_rsdZeroDistinguisher_rank_zero (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : RSDParams) (hw : p.rankBound = 0) (hr : 1 ≤ p.checks) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage (rsdRealGame F p rsdZeroDistinguisher)
        (rsdUniformGame F p rsdZeroDistinguisher) := by
  rw [advantage_rsdZeroDistinguisher_rank_zero F p hw]
  exact half_le_one_sub_inv_pow_nnreal hr (Nat.succ_le_of_lt Fintype.one_lt_card)

/-- **Negative search attack (rank-degenerate `min m n ≤ w`):** when the rank bound reaches
`min rows cols`, every matrix satisfies the rank constraint, so `rsdLinearPreimageSolver`
succeeds with probability `1`. -/
theorem succProbability_rsdSearchGame_linearPreimageSolver_of_min_le (F : Type) [Field F]
    [Fintype F] [DecidableEq F] (p : RSDParams) (hdeg : min p.rows p.cols ≤ p.rankBound) :
    Game.succProbability (rsdSearchGame F p rsdLinearPreimageSolver) = 1 := by
  classical
  rw [Game.succProbability_eq_one_iff]
  simp only [rsdSearchGame, rsdSearchExperiment, rsdLinearPreimageSolver, pmf_norm]
  drop_uniform with H
  drop_uniform with E
  exact congrArg PMF.pure (decide_eq_true
    ⟨(rank_le_min _).trans hdeg,
      rsdSyndrome_rsdLinearPreimageFind ⟨H, rsdSyndrome H E.val, p.rankBound⟩ ⟨E.val, rfl⟩⟩)

/-! ### 5. Non-vacuity witnesses (`succProbability < 1` and `advantage = 0 < 1`) -/

/-- For any fixed nonzero error matrix `E : Matrix (Fin m) (Fin n) F`, evaluating
`H ↦ rsdSyndrome H E` on uniform check matrices `H` produces the uniform syndrome distribution on
`Fin r → F`. -/
theorem uniform_rsdSyndrome_of_ne_zero (F : Type) [Field F] [Fintype F] {r m n : ℕ}
    {E : Matrix (Fin m) (Fin n) F} (hE : E ≠ 0) :
    (PMF.uniformOfFintype (Fin r → Matrix (Fin m) (Fin n) F)).map (fun H => rsdSyndrome H E) =
      PMF.uniformOfFintype (Fin r → F) := by
  classical
  have hne : ∃ a b, E a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hE (Matrix.ext h)
  obtain ⟨a₀, b₀, hab₀⟩ := hne
  let f : (Fin r → Matrix (Fin m) (Fin n) F) →+ (Fin r → F) :=
    { toFun := fun H => rsdSyndrome H E
      map_zero' := rsdSyndrome_zero_left E
      map_add' := fun H₁ H₂ => rsdSyndrome_add_left H₁ H₂ E }
  have hsurj : Function.Surjective f := fun s =>
    ⟨fun i => Matrix.of fun a b => if a = a₀ ∧ b = b₀ then s i * (E a₀ b₀)⁻¹ else 0, by
      ext i
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, rsdSyndrome_apply, Matrix.of_apply,
        dotProduct]
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single b₀]
        · simp [mul_assoc, inv_mul_cancel₀ hab₀]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h⟩
  simpa only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
    PMF.uniformOfFintype_map_addHom f hsurj

/-- **Non-vacuity of `rsdSearchGame`:** for any positive rank bound `1 ≤ p.rankBound`,
`rsdZeroSolver` succeeds with exact probability `|F|^{-r}`. -/
theorem succProbability_rsdSearchGame_zeroSolver_pos (F : Type) [Field F] [Fintype F]
    (p : RSDParams) (hw : 1 ≤ p.rankBound) :
    Game.succProbability (rsdSearchGame F p rsdZeroSolver) =
      (Fintype.card F : ℝ≥0)⁻¹ ^ p.checks := by
  classical
  have heq : rsdSearchGame F p rsdZeroSolver =
      (PMF.uniformOfFintype (Fin p.checks → Matrix (Fin p.rows) (Fin p.cols) F)).bind fun H =>
        (PMF.uniformOfFintype ↥(rankSphere F p.rows p.cols p.rankBound)).bind fun E =>
          PMF.pure (decide (rsdSyndrome H E.val = 0)) := by
    simp only [rsdSearchGame, rsdSearchExperiment, rsdZeroSolver, pmf_norm, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun H => congrArg (PMF.bind _) (funext fun E =>
      congrArg PMF.pure (decide_eq_decide.mpr ?_)))
    simp [RSDInstance.IsSolution, eq_comm]
  rw [heq]
  exact succProbability_bind_uniform_syndrome_eq_zero
    (fun (H : Fin p.checks → Matrix (Fin p.rows) (Fin p.cols) F)
        (E : ↥(rankSphere F p.rows p.cols p.rankBound)) => rsdSyndrome H E.val)
    fun E => uniform_rsdSyndrome_of_ne_zero F fun h0 => by
      have hw0 : p.rankBound = 0 := by simpa [h0] using (mem_rankSphere.mp E.property).symm
      omega

/-- **Non-vacuity bound (`< 1`):** on any non-degenerate RSD parameter set (`1 ≤ p.checks`,
`1 ≤ p.rankBound`), `rsdZeroSolver` has `Game.succProbability < 1`. -/
theorem succProbability_rsdSearchGame_zeroSolver_lt_one (F : Type) [Field F] [Fintype F]
    (p : RSDParams) (hr : 1 ≤ p.checks) (hw : 1 ≤ p.rankBound) :
    Game.succProbability (rsdSearchGame F p rsdZeroSolver) < 1 := by
  rw [succProbability_rsdSearchGame_zeroSolver_pos F p hw]
  exact inv_pow_lt_one_nnreal hr (Nat.succ_le_of_lt Fintype.one_lt_card)

/-- Constant-`false` dummy distinguisher for Rank Syndrome Decoding. -/
@[expose] def rsdDummyDistinguisher {F : Type} {r m n : ℕ} : RSDDistinguisher F r m n :=
  fun _ => pure false

/-- **Decision non-vacuity (`= 0 < 1`):** `rsdDummyDistinguisher` achieves advantage `0`. -/
theorem advantage_rsdDummyDistinguisher (F : Type) [Field F] [Fintype F] (p : RSDParams) :
    Game.advantage (rsdRealGame F p rsdDummyDistinguisher)
      (rsdUniformGame F p rsdDummyDistinguisher) = 0 := by
  have h1 : rsdRealGame F p rsdDummyDistinguisher = PMF.pure false := by
    simp only [rsdRealGame, rsdRealExperiment, rsdDummyDistinguisher, pmf_norm,
      ProbComp.eval_uniform]
    rw [PMF.bind_const, PMF.bind_const]
  have h2 : rsdUniformGame F p rsdDummyDistinguisher = PMF.pure false := by
    simp only [rsdUniformGame, rsdUniformExperiment, rsdDummyDistinguisher, pmf_norm,
      ProbComp.eval_uniform]
    rw [PMF.bind_const, PMF.bind_const]
  rw [h1, h2, Game.advantage_self]

/-! ### 6. Asymptotic refutations on broken parameter schedules -/

/-- `RSDSearchHard` fails on any parameter schedule with `rankBound = 0` whenever `rsdZeroSolver`
is admissible. -/
theorem not_rsdSearchHard_rank_zero (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    (P : ℕ → RSDParams) (hw : ∀ κ, (P κ).rankBound = 0)
    (Admissible : (∀ κ, RSDSolver (F κ) (P κ).checks (P κ).rows (P κ).cols) → Prop)
    (hadm : Admissible (fun _ => rsdZeroSolver)) :
    ¬ RSDSearchHard F P Admissible := fun hhard =>
  not_negligible_of_eventually_eq_one
    (Filter.Eventually.of_forall fun κ =>
      succProbability_rsdSearchGame_zeroSolver_rank_zero (F κ) (P κ) (hw κ))
    ((Game.indistinguishable_pure_false_iff _ _).mp hhard (fun _ => rsdZeroSolver) hadm)

/-- `RSDDecisionHard` fails on any parameter schedule with `rankBound = 0` and `1 ≤ checks`
whenever `rsdZeroDistinguisher` is admissible. -/
theorem not_rsdDecisionHard_rank_zero (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → RSDParams) (hw : ∀ κ, (P κ).rankBound = 0)
    (hr : ∀ κ, 1 ≤ (P κ).checks)
    (Admissible : (∀ κ, RSDDistinguisher (F κ) (P κ).checks (P κ).rows (P κ).cols) → Prop)
    (hadm : Admissible (fun _ => rsdZeroDistinguisher)) :
    ¬ RSDDecisionHard F P Admissible := fun hhard =>
  not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (Filter.Eventually.of_forall fun κ =>
      half_le_advantage_rsdZeroDistinguisher_rank_zero (F κ) (P κ) (hw κ) (hr κ))
    (hhard (fun _ => rsdZeroDistinguisher) hadm)

/-- `RSDSearchHard` fails on any rank-degenerate parameter schedule (`min rows cols ≤ rankBound`)
whenever `rsdLinearPreimageSolver` is admissible. -/
theorem not_rsdSearchHard_rank_degenerate (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → RSDParams)
    (hdeg : ∀ κ, min (P κ).rows (P κ).cols ≤ (P κ).rankBound)
    (Admissible : (∀ κ, RSDSolver (F κ) (P κ).checks (P κ).rows (P κ).cols) → Prop)
    (hadm : Admissible (fun _ => rsdLinearPreimageSolver)) :
    ¬ RSDSearchHard F P Admissible := fun hhard =>
  not_negligible_of_eventually_eq_one
    (Filter.Eventually.of_forall fun κ =>
      succProbability_rsdSearchGame_linearPreimageSolver_of_min_le (F κ) (P κ) (hdeg κ))
    ((Game.indistinguishable_pure_false_iff _ _).mp hhard (fun _ => rsdLinearPreimageSolver) hadm)

/-- Concrete binary (`ZMod 2`) non-vacuity and rank-degeneracy witnesses on `2 × 2` matrices,
including computable positive and negative `rsdLinearPreimageFind` checks. -/
private example :
    let pGood : RSDParams := ⟨1, 2, 2, 1, by omega⟩
    let pDeg : RSDParams := ⟨1, 2, 2, 2, by omega⟩
    let instPos : RSDInstance (ZMod 2) 1 2 2 := ⟨![!![1, 0; 0, 1]], ![1], 2⟩
    let instNeg : RSDInstance (ZMod 2) 1 2 2 := ⟨0, ![1], 2⟩
    Game.succProbability (rsdSearchGame (ZMod 2) pGood rsdZeroSolver) < 1 ∧
      Game.advantage (rsdRealGame (ZMod 2) pGood rsdDummyDistinguisher)
        (rsdUniformGame (ZMod 2) pGood rsdDummyDistinguisher) < 1 ∧
      Game.succProbability (rsdSearchGame (ZMod 2) pDeg rsdLinearPreimageSolver) = 1 ∧
      rsdSyndrome instPos.checkMaps (rsdLinearPreimageFind instPos) = instPos.syndrome ∧
      rsdLinearPreimageFind instNeg = 0 ∧
      rsdSyndrome instNeg.checkMaps (rsdLinearPreimageFind instNeg) ≠ instNeg.syndrome := by
  dsimp only
  refine ⟨succProbability_rsdSearchGame_zeroSolver_lt_one (ZMod 2) ⟨1, 2, 2, 1, by omega⟩
      le_rfl le_rfl, ?_,
    succProbability_rsdSearchGame_linearPreimageSolver_of_min_le (ZMod 2)
      ⟨1, 2, 2, 2, by omega⟩ (by decide),
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [advantage_rsdDummyDistinguisher]
  norm_num

end Cslib.Crypto.PostQuantum.RankSyndromeDecoding
