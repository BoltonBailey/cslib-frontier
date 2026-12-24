/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Lattice.BDDFromLWE
public import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumStep

import CslibFrontier.Computability.Circuit.Quantum.Synthesis.DyadicToGateCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Partial-failure averaging and native `GateCode` compilation of Regev's quantum step

This module is a finite-parameter intermediate step toward the open `ROADMAP.md` line 45 landmark
(Regev's quantum worst-case to average-case lattice reduction, after [Regev2009]; archived umbrella
issue `#1213`), not a registered cited result in `CslibFrontierResults/`. It extends the
deterministic, unbounded-precision `DyadicGateCode` quantum BDD-to-DGS step of
`CslibFrontier/Crypto/Computational/Lattice/RegevQuantumStep.lean` in three ways:

1. **Partial-failure coherent uncomputation (`bddBallBadMass`,
   `closeTo_measureOut_coherentAffineQFTCodes_of_bdd_partial`).** Under
   `2 * d < ZLattice.minimum (intLattice B₀)` and `2 * M * (‖matR B₀‖ * Ru + d) < 2 ^ t`,
   `Cslib.Crypto.injOn_affineLatticeShift` makes the affine shift injective on the truncation ball
   `‖u‖ ≤ Ru, ‖z‖ ≤ M * d`. By `Cslib.Quantum.norm_eval_coherentAffineQFTCodes_sub_of_injOn`, the
   uncomputation error vectors `(|x + g (f x)⟩ - |0⟩) ⊗ |f x⟩` are pairwise orthogonal across
   distinct ball points with squared norm `2` where uncomputation fails and `0` where it succeeds.
   Thus a deterministic solver `solve` that fails on a subset of normalized squared-amplitude ball
   mass `bddBallBadMass` incurs at most `√2 * √(bddBallBadMass ...)` in `ℓ²` and hence in half-`L¹`
   `CloseTo` distance (avoiding any union bound over the exponentially large ball).
2. **Expectation and `PMF.bind` Jensen averaging (`tsum_toReal_mul_bddBallBadMass_le`,
   `tsum_toReal_mul_sqrt_bddBallBadMass_le`, `closeTo_bind_regevQuantumStep_of_bdd_prob`).** When
   `a ~ μ` is drawn from an arbitrary `PMF α` (for example a pre-sampled lattice-Gaussian pool
   paired with a fixed random tape) and `solve a` fails `BDD.IsSolution` with probability at most
   `δ_bdd` on each individual ball point (with no independence required across ball points),
   linearity of expectation gives `E[bddBallBadMass] ≤ δ_bdd`, Jensen's inequality
   (`Cslib.Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum`) gives `E[√bddBallBadMass] ≤ √δ_bdd`, and
   `Cslib.Probability.CloseTo.bind_right_tsum` yields
   `CloseTo (μ.bind ν) ν_ideal (ENNReal.ofReal (ε_base + √2 * √δ_bdd))` for any `0 ≤ ε_base`.
3. **Primal basis-coordinate readout and native `GateCode` compilation
   (`exists_regevQuantumStepCompiledPrimal_of_prep`,
   `exists_regevQuantumStepCompiledPrimal_of_prep_prob`).** Using
   `repr_intLatticeBasis_qftPrimalDecode` and `qftDualDecodeCoordsBits_scaledDual_eq_repr`, the
   executable polynomial-time readout
   `qftDualDecodeCoordsBits` on `scaledDualIntTable (RowTable.ofMatrix B)` produces the exact
   `intLatticeBasis B hB` coordinate list of `qftPrimalDecode B M (2 ^ t)`. Composing any uniform
   polynomial-time `DyadicGateCode` preparation family `(wPrep, prep)` and deterministic
   polynomial-time solver `solve : α × List ℚ → List ℤ` with the partial-failure core and
   `Cslib.Quantum.Synthesis.compileDyadicCodesInvEps` at unary inverse error `invEps : α → ℕ`
   (`1 ≤ invEps a * ε_comp`) yields a polynomial-time uniform, well-formed native `GateCode`
   (`{H, NOT, CNOT, Toffoli}`) circuit family, both pointwise in `bddBallBadMass` and averaged over
   `a ~ μ` (allowing `w a` and the padded width `W a` to vary across `μ.support`).

## Scope and limitations

* **Parameterized by state preparation and a deterministic BDD solver.** Both the `DyadicGateCode`
  input preparation family `(wPrep, prep)` (matching `exists_regevQuantumStepPrimalCodes_of_prep`
  verbatim) and the classical BDD solver `solve : α × List ℚ → List ℤ` remain caller-supplied
  parameters. Constructing `(wPrep, prep)` for `productGaussianInputState`, instantiating `solve`
  from a pool-fed LWE-to-BDD reduction, selecting step parameters, iterating the DGS loop, and
  deriving asymptotic `GapSVP`/`SIVP` reductions remain outside this module (`ROADMAP.md`, `#1213`).
* **Deterministic `RegevQuantumStep` theorems retained.** The all-ball deterministic
  `DyadicGateCode` theorems in `RegevQuantumStep.lean` are left unchanged for existing and parallel
  callers; `bddBallBadMass_eq_zero_iff` recovers their exact bound when `solve` succeeds on the
  whole ball.
* **Compilation overhead and conventions.** Compilation uses `poly(1 / ε_comp)`-gate,
  `O(log(|C| / ε_comp))`-ancilla real-encoded synthesis (so `invEps` is unary, not binary).
  `CloseTo` is half-`L¹` total variation distance in `[0, 1]`, and `‖matR B₀‖` uses
  `Matrix.Norms.L2Operator`. Exact theorem-level correspondence with [Regev2009] is not claimed,
  and internal locators are omitted.
* **Dimension-zero boundary.** Because `ZLattice.minimum ⊥ = 0`, the joint hypotheses `0 ≤ d` and
  `2 * d < ZLattice.minimum (intLattice B₀)` imply `1 ≤ n`. The `bddBallBadMass` lemmas,
  `closeTo_bind_regevQuantumStep_of_bdd_prob`, and the `intLatticeBasis` coordinate-readout lemmas
  hold in all dimensions including `n = 0`.

## Main definitions

* `Cslib.Crypto.bddBallBadMass`: normalized squared-amplitude Gaussian probability mass of
  truncation-ball points where a deterministic solver fails `BDD.IsSolution`.

## Main results

* `Cslib.Crypto.bddBallBadMass_nonneg`, `Cslib.Crypto.bddBallBadMass_le_one`,
  `Cslib.Crypto.bddBallBadMass_eq_zero_iff`: `[0, 1]` range and exact zero characterization.
* `Cslib.Crypto.tsum_toReal_mul_bddBallBadMass_le`,
  `Cslib.Crypto.tsum_toReal_mul_sqrt_bddBallBadMass_le`,
  `Cslib.Crypto.closeTo_bind_regevQuantumStep_of_bdd_prob`: linearity-of-expectation, Jensen, and
  `PMF.bind` mixture `CloseTo` bounds from per-point BDD failure probability `δ_bdd`.
* `Cslib.Crypto.closeTo_measureOut_coherentAffineQFTCodes_of_bdd_partial`: explicit-circuit
  dual-lattice `CloseTo` bound with additive `√2 * √(bddBallBadMass ...)` partial-failure error.
* `Cslib.Crypto.repr_intLatticeBasis_qftPrimalDecode`,
  `Cslib.Crypto.qftDualDecodeCoordsBits_scaledDual_eq_repr`,
  `Cslib.Crypto.closeTo_map_qftDualDecodeCoordsBits_scaledDual_iff`: exact `intLatticeBasis`
  coordinate readout and `CloseTo` equivalence with `qftPrimalDecode`.
* `Cslib.Crypto.exists_regevQuantumStepCompiledPrimal_of_prep`,
  `Cslib.Crypto.exists_regevQuantumStepCompiledPrimal_of_prep_prob`: uniform polynomial-time native
  `GateCode` primal quantum BDD-to-DGS step (pointwise partial-failure and `PMF.bind`
  probabilistic-BDD forms) in `intLatticeBasis B hB` coordinates.

## References

Cited as background (internal section and lemma locators were not inspected and are omitted):

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
-/

public section

namespace Cslib.Crypto

open Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.Quantum
open Cslib.Quantum.Synthesis
open LinearMap.BilinForm (dualSubmodule)
open NormedSpace (normalize)
open ProbabilityTheory Turing.MultiTapeTM ZLattice
open scoped BigOperators ENNReal IntTable Matrix.Norms.L2Operator Real RealInnerProductSpace
  _root_.Matrix

/-! ### 1. Truncation-ball BDD failure mass and `PMF.bind` Jensen averaging -/

open Classical in
/-- Normalized squared-amplitude Gaussian probability mass of the pairs `(u, z)` in the truncation
ball `‖u‖ ≤ Ru, ‖z‖ ≤ M * d` on which a deterministic solver `solve : List ℚ → List ℤ` fails to
return a `BDD.IsSolution` for `qftGridTarget M Q (affineLatticeShift B₀ M Q u z)`. Equals `0` when
the truncation ball is empty (i.e., `Ru < 0` or `M * d < 0`). -/
@[expose] noncomputable def bddBallBadMass {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℤ)
    (M Q : ℕ) (T s Ru d : ℝ) (solve : List ℚ → List ℤ) : ℝ :=
  let S := (finite_truncatedGaussianBall (n := n) M Ru d).toFinset
  let wt (p : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ :=
    (gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2)) ^ 2
  (∑ p ∈ S,
    if BDD.IsSolution (intLattice B₀) d
        (qftGridTarget M Q (affineLatticeShift B₀ M Q p.1 p.2))
        (toVecℤ fun i : Fin n =>
          (solve (qftGridTargetList M Q (affineLatticeShift B₀ M Q p.1 p.2))).getD i.val 0)
    then 0 else wt p) / ∑ p ∈ S, wt p

private noncomputable def ballAmp {n : ℕ} (M : ℕ) (T s : ℝ)
    (p : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ :=
  gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2)

private theorem ballAmp_pos {n : ℕ} (M : ℕ) (T s : ℝ) (p : (Fin n → ℤ) × (Fin n → ℤ)) :
    0 < ballAmp M T s p :=
  mul_pos (gaussianWeight_pos _ _) (gaussianWeight_pos _ _)

private def bddSolvesGrid {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ) (d : ℝ)
    (solve : List ℚ → List ℤ) (p : (Fin n → ℤ) × (Fin n → ℤ)) : Prop :=
  BDD.IsSolution (intLattice B₀) d
    (qftGridTarget M Q (affineLatticeShift B₀ M Q p.1 p.2))
    (toVecℤ fun i : Fin n =>
      (solve (qftGridTargetList M Q (affineLatticeShift B₀ M Q p.1 p.2))).getD i.val 0)

/-- `bddBallBadMass` is unconditionally nonnegative (including when the ball is empty). -/
theorem bddBallBadMass_nonneg {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℤ)
    (M Q : ℕ) (T s Ru d : ℝ) (solve : List ℚ → List ℤ) :
    0 ≤ bddBallBadMass B₀ M Q T s Ru d solve := by
  classical
  refine div_nonneg (Finset.sum_nonneg fun p _ => ?_) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- `bddBallBadMass` is unconditionally at most `1` (including when the ball is empty). -/
theorem bddBallBadMass_le_one {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℤ)
    (M Q : ℕ) (T s Ru d : ℝ) (solve : List ℚ → List ℤ) :
    bddBallBadMass B₀ M Q T s Ru d solve ≤ 1 := by
  classical
  refine div_le_one_of_le₀ (Finset.sum_le_sum fun p _ => ?_)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- `bddBallBadMass` vanishes if and only if `solve` returns a `BDD.IsSolution` on every point of
the truncation ball `‖u‖ ≤ Ru, ‖z‖ ≤ M * d` (unconditionally, including when the ball is empty,
since every Gaussian weight is strictly positive). -/
theorem bddBallBadMass_eq_zero_iff {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℤ)
    (M Q : ℕ) (T s Ru d : ℝ) (solve : List ℚ → List ℤ) :
    bddBallBadMass B₀ M Q T s Ru d solve = 0 ↔
      ∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
        BDD.IsSolution (intLattice B₀) d
          (qftGridTarget M Q (affineLatticeShift B₀ M Q u z))
          (toVecℤ fun i : Fin n =>
            (solve (qftGridTargetList M Q (affineLatticeShift B₀ M Q u z))).getD i.val 0) := by
  classical
  let hfin := finite_truncatedGaussianBall (n := n) M Ru d
  set S := hfin.toFinset
  change (∑ p ∈ S, if bddSolvesGrid B₀ M Q d solve p then (0 : ℝ) else ballAmp M T s p ^ 2) /
      (∑ p ∈ S, ballAmp M T s p ^ 2) = 0 ↔
    ∀ u z, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d → bddSolvesGrid B₀ M Q d solve (u, z)
  rcases S.eq_empty_or_nonempty with hE | ⟨p₀, hp₀⟩
  · simp only [hE, Finset.sum_empty, div_zero, true_iff]
    intro u z hu hz
    exact (Finset.notMem_empty (u, z) (hE ▸ hfin.mem_toFinset.mpr ⟨hu, hz⟩)).elim
  · have hden : 0 < ∑ p ∈ S, ballAmp M T s p ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨p₀, hp₀, sq_pos_of_pos (ballAmp_pos M T s p₀)⟩
    have hnn : ∀ p ∈ S,
        0 ≤ if bddSolvesGrid B₀ M Q d solve p then (0 : ℝ) else ballAmp M T s p ^ 2 :=
      fun _ _ => by split_ifs <;> simp [sq_nonneg]
    rw [div_eq_zero_iff, or_iff_left hden.ne', Finset.sum_eq_zero_iff_of_nonneg hnn]
    constructor
    · intro h u z hu hz
      have hp := h (u, z) (hfin.mem_toFinset.mpr ⟨hu, hz⟩)
      by_contra hnot
      rw [ite_eq_right hnot] at hp
      exact (sq_pos_of_pos (ballAmp_pos M T s (u, z))).ne' hp
    · intro h p hp
      obtain ⟨hu, hz⟩ := hfin.mem_toFinset.mp hp
      exact ite_eq_left (h p.1 p.2 hu hz)

/-- **Linearity of expectation for `bddBallBadMass`**: if for every point `(u, z)` in the
truncation ball, `solve a` fails `BDD.IsSolution` with probability at most `δ_bdd` over `a ~ μ`
(with no independence required across ball points), then `E_{a ~ μ}[bddBallBadMass (solve a)] ≤
δ_bdd` whenever `0 ≤ δ_bdd` (needed only when the truncation ball is empty). -/
theorem tsum_toReal_mul_bddBallBadMass_le {α : Type*} {n : ℕ}
    (μ : PMF α) (B₀ : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ) (T s Ru d : ℝ)
    (solve : α → List ℚ → List ℤ) {δ_bdd : ℝ} (hδ : 0 ≤ δ_bdd)
    (hfail : ∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
      (μ.toOuterMeasure {a | ¬ BDD.IsSolution (intLattice B₀) d
        (qftGridTarget M Q (affineLatticeShift B₀ M Q u z))
        (toVecℤ fun i : Fin n =>
          (solve a (qftGridTargetList M Q
            (affineLatticeShift B₀ M Q u z))).getD i.val 0)}).toReal ≤ δ_bdd) :
    (∑' a, (μ a).toReal * bddBallBadMass B₀ M Q T s Ru d (solve a)) ≤ δ_bdd := by
  classical
  let hfin := finite_truncatedGaussianBall (n := n) M Ru d
  set S := hfin.toFinset
  let w (p : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ := ballAmp M T s p ^ 2
  set Z : ℝ := ∑ p ∈ S, w p
  rcases S.eq_empty_or_nonempty with hE | ⟨p₀, hp₀⟩
  · have h0 (a : α) : bddBallBadMass B₀ M Q T s Ru d (solve a) = 0 := by
      simp only [bddBallBadMass, show hfin.toFinset = ∅ from hE, Finset.sum_empty, div_zero]
    simpa only [h0, mul_zero, tsum_zero] using hδ
  · have hZ : 0 < Z :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨p₀, hp₀, sq_pos_of_pos (ballAmp_pos M T s p₀)⟩
    let ind (p : (Fin n → ℤ) × (Fin n → ℤ)) (a : α) : ℝ :=
      if ¬ bddSolvesGrid B₀ M Q d (solve a) p then 1 else 0
    have hsum_p (p : (Fin n → ℤ) × (Fin n → ℤ)) :
        Summable fun a => (μ a).toReal * (w p * ind p a) :=
      PMF.summable_toReal_mul_of_abs_le μ _ (C := w p) fun a _ => by
        dsimp only [ind]
        split_ifs <;> simp [w, sq_nonneg]
    have hrew (a : α) : (μ a).toReal * bddBallBadMass B₀ M Q T s Ru d (solve a) =
        (∑ p ∈ S, (μ a).toReal * (w p * ind p a)) / Z := by
      change (μ a).toReal *
          ((∑ p ∈ S, if bddSolvesGrid B₀ M Q d (solve a) p then (0 : ℝ) else w p) / Z) = _
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : bddSolvesGrid B₀ M Q d (solve a) p <;> simp [ind, hp]
    have hprob (p : (Fin n → ℤ) × (Fin n → ℤ)) (hp : p ∈ S) :
        (∑' a, (μ a).toReal * ind p a) ≤ δ_bdd := by
      let E : Set α := {a | ¬ bddSolvesGrid B₀ M Q d (solve a) p}
      have hne : ∀ a, E.indicator μ a ≠ ⊤ := fun a =>
        ne_top_of_le_ne_top (μ.apply_ne_top a) (Set.indicator_apply_le fun _ => le_rfl)
      have heq : (∑' a, (μ a).toReal * ind p a) = (μ.toOuterMeasure E).toReal := by
        rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq hne]
        refine tsum_congr fun a => ?_
        by_cases ha : bddSolvesGrid B₀ M Q d (solve a) p <;> simp [E, ind, ha]
      obtain ⟨hu, hz⟩ := hfin.mem_toFinset.mp hp
      exact heq.trans_le (hfail p.1 p.2 hu hz)
    simp_rw [hrew]
    rw [tsum_div_const, Summable.tsum_finsetSum (fun p _ => hsum_p p), div_le_iff₀ hZ]
    calc ∑ p ∈ S, ∑' a, (μ a).toReal * (w p * ind p a)
        = ∑ p ∈ S, w p * ∑' a, (μ a).toReal * ind p a :=
          Finset.sum_congr rfl fun p _ => by
            simp_rw [mul_left_comm ((μ _).toReal) (w p)]
            exact tsum_mul_left
      _ ≤ ∑ p ∈ S, w p * δ_bdd :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hprob p hp) (sq_nonneg _)
      _ = δ_bdd * Z := by rw [← Finset.sum_mul, mul_comm]

/-- **Jensen bound on `E[√bddBallBadMass]`**: under a per-point BDD failure probability bound
`δ_bdd` over an arbitrary `μ : PMF α` (with no independence required across ball points),
`E_{a ~ μ}[√(bddBallBadMass (solve a))] ≤ √δ_bdd`. (Nonnegativity of `δ_bdd` is automatic from
`hfail` whenever the ball is nonempty, and when the ball is empty the left-hand side is `0`.) -/
theorem tsum_toReal_mul_sqrt_bddBallBadMass_le {α : Type*} {n : ℕ}
    (μ : PMF α) (B₀ : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ) (T s Ru d : ℝ)
    (solve : α → List ℚ → List ℤ) {δ_bdd : ℝ}
    (hfail : ∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
      (μ.toOuterMeasure {a | ¬ BDD.IsSolution (intLattice B₀) d
        (qftGridTarget M Q (affineLatticeShift B₀ M Q u z))
        (toVecℤ fun i : Fin n =>
          (solve a (qftGridTargetList M Q
            (affineLatticeShift B₀ M Q u z))).getD i.val 0)}).toReal ≤ δ_bdd) :
    (∑' a, (μ a).toReal * √(bddBallBadMass B₀ M Q T s Ru d (solve a))) ≤ √δ_bdd := by
  let hfin := finite_truncatedGaussianBall (n := n) M Ru d
  rcases hfin.toFinset.eq_empty_or_nonempty with hE | ⟨p₀, hp₀⟩
  · have h0 (a : α) : bddBallBadMass B₀ M Q T s Ru d (solve a) = 0 := by
      simp only [bddBallBadMass, show hfin.toFinset = ∅ from hE, Finset.sum_empty, div_zero]
    simp only [h0, Real.sqrt_zero, mul_zero, tsum_zero, Real.sqrt_nonneg]
  · obtain ⟨hu₀, hz₀⟩ := hfin.mem_toFinset.mp hp₀
    have hδ : 0 ≤ δ_bdd := ENNReal.toReal_nonneg.trans (hfail p₀.1 p₀.2 hu₀ hz₀)
    exact (PMF.tsum_mul_sqrt_le_sqrt_tsum μ 1
      (fun a => bddBallBadMass_nonneg B₀ M Q T s Ru d (solve a))
      (fun a => bddBallBadMass_le_one B₀ M Q T s Ru d (solve a))).trans
      (Real.sqrt_le_sqrt (tsum_toReal_mul_bddBallBadMass_le μ B₀ M Q T s Ru d solve hδ hfail))

/-- **`PMF.bind` convexity and Jensen averaging for partial-failure quantum steps**: if for every
`a ∈ μ.support`, `ν a` is within `ε_base + √2 * √(bddBallBadMass ... (solve a))` (`CloseTo`) of a
fixed target `ν_ideal` with `0 ≤ ε_base`, and for every point `(u, z)` in the truncation ball
`solve a` fails `BDD.IsSolution` with probability at most `δ_bdd` over `a ~ μ` (no independence
across ball points needed), then `μ.bind ν` is within `ε_base + √2 * √δ_bdd` of `ν_ideal`. -/
theorem closeTo_bind_regevQuantumStep_of_bdd_prob {α β : Type} {n : ℕ}
    (μ : PMF α) {ν : α → PMF β} {ν_ideal : PMF β}
    {B₀ : Matrix (Fin n) (Fin n) ℤ} {M Q : ℕ} {T s Ru d ε_base δ_bdd : ℝ}
    {solve : α → List ℚ → List ℤ} (hε : 0 ≤ ε_base)
    (hstep : ∀ a ∈ μ.support,
      CloseTo (ν a) ν_ideal
        (ENNReal.ofReal (ε_base + √2 * √(bddBallBadMass B₀ M Q T s Ru d (solve a)))))
    (hfail : ∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
      (μ.toOuterMeasure {a | ¬ BDD.IsSolution (intLattice B₀) d
        (qftGridTarget M Q (affineLatticeShift B₀ M Q u z))
        (toVecℤ fun i : Fin n =>
          (solve a (qftGridTargetList M Q
            (affineLatticeShift B₀ M Q u z))).getD i.val 0)}).toReal ≤ δ_bdd) :
    CloseTo (μ.bind ν) ν_ideal (ENNReal.ofReal (ε_base + √2 * √δ_bdd)) := by
  let bm (a : α) : ℝ := bddBallBadMass B₀ M Q T s Ru d (solve a)
  have hmix := CloseTo.bind_right_tsum μ (g := fun _ => ν_ideal) hstep
  rw [PMF.bind_const] at hmix
  refine hmix.mono ?_
  have hsplit (a : α) : ENNReal.ofReal (ε_base + √2 * √(bm a)) =
      ENNReal.ofReal √2 * ENNReal.ofReal √(bm a) + ENNReal.ofReal ε_base := by
    rw [ENNReal.ofReal_add hε (by positivity), ENNReal.ofReal_mul (Real.sqrt_nonneg 2), add_comm]
  change (∑' a, μ a * ENNReal.ofReal (ε_base + √2 * √(bm a))) ≤ _
  simp_rw [hsplit]
  rw [PMF.tsum_mul_affine μ (fun a => ENNReal.ofReal √(bm a)) (ENNReal.ofReal √2)
    (ENNReal.ofReal ε_base)]
  have hsum : Summable fun a => (μ a).toReal * √(bm a) :=
    PMF.summable_toReal_mul_of_abs_le μ _ (C := 1) fun a _ =>
      (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le
        (Real.sqrt_le_one.mpr (bddBallBadMass_le_one B₀ M Q T s Ru d (solve a)))
  have hexp : (∑' a, μ a * ENNReal.ofReal √(bm a)) ≤ ENNReal.ofReal √δ_bdd := by
    have hterm : (fun a => μ a * ENNReal.ofReal √(bm a)) =
        fun a => ENNReal.ofReal ((μ a).toReal * √(bm a)) := funext fun a => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top a)]
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)) hsum]
    exact ENNReal.ofReal_le_ofReal
      (tsum_toReal_mul_sqrt_bddBallBadMass_le μ B₀ M Q T s Ru d solve hfail)
  calc ENNReal.ofReal √2 * (∑' a, μ a * ENNReal.ofReal √(bm a)) + ENNReal.ofReal ε_base
      ≤ ENNReal.ofReal √2 * ENNReal.ofReal √δ_bdd + ENNReal.ofReal ε_base := by gcongr
    _ = ENNReal.ofReal (ε_base + √2 * √δ_bdd) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg 2), add_comm,
          ← ENNReal.ofReal_add hε (by positivity)]

/-! ### 2. Partial-failure coherent uncomputation on the truncation ball -/

private def encBallPair (n t : ℕ) (p : (Fin n → ℤ) × (Fin n → ℤ)) : BitString ((n + n) * t) :=
  BitString.ofList ((n + n) * t)
    (encodeVecModPow2 (fun i => (p.1 i : ZMod (2 ^ t))) ++
      encodeVecModPow2 (fun i => (p.2 i : ZMod (2 ^ t))))

private theorem ofFn_encBallPair {n t : ℕ} (p : (Fin n → ℤ) × (Fin n → ℤ)) :
    List.ofFn (encBallPair n t p) =
      encodeVecModPow2 (fun i => (p.1 i : ZMod (2 ^ t))) ++
        encodeVecModPow2 (fun i => (p.2 i : ZMod (2 ^ t))) :=
  BitString.ofFn_ofList (by simp [Nat.add_mul])

private theorem norm_eval_coherentAffineQFTCodes_ball_sub_le {n M t W : ℕ}
    {B₀ : Matrix (Fin n) (Fin n) ℤ} (hB₀ : B₀.det ≠ 0) (hM : 0 < M)
    (hW : (n + n) * t + n * t ≤ W) (hnt : 0 + n * t ≤ W)
    {F G : List GateCode} {solve : List ℚ → List ℤ}
    (hF : ∀ (x : BitString ((n + n) * t)) (y : BitString (n * t)),
      (Circuit.ofCodes W F).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++
          List.ofFn (y + BitString.ofList (n * t)
            (affineShiftModPow2Bits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ (List.ofFn x))))))
    (hG : ∀ (u : BitString ((n + n) * t)) (v : BitString (n * t)),
      (Circuit.ofCodes W G).eval (ket (inputState W (List.ofFn u ++ List.ofFn v))) =
        ket (inputState W (List.ofFn (u + BitString.ofList ((n + n) * t)
            (bddUncomputeBits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ solve (List.ofFn v))) ++
          List.ofFn v)))
    {T s Ru d : ℝ} (hd : 2 * d < minimum (intLattice B₀))
    (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ)) :
    ‖(Circuit.ofDyadicCodes W (coherentAffineQFTCodes t n ((n + n) * t) F G)).eval
        (normalize (∑ p ∈ (finite_truncatedGaussianBall (n := n) M Ru d).toFinset,
          ((ballAmp M T s p : ℝ) : ℂ) • ket (inputState W (List.ofFn (encBallPair n t p))))) -
      (Circuit.ofDyadicCodes W (qftNDCodes t n)).eval
        (embedState (blockEmb 0 hnt) (inputState W [])
          (normalize (truncatedLatticeGaussianVec B₀ M t T s Ru d)))‖ ≤
      √2 * √(bddBallBadMass B₀ M (2 ^ t) T s Ru d solve) := by
  classical
  let inst : AffineShiftInstance := ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩
  let hf := finite_truncatedGaussianBall (n := n) M Ru d
  set Ball := hf.toFinset
  let f (x : BitString ((n + n) * t)) : Fin n → ZMod (2 ^ t) := affineShiftVec inst (List.ofFn x)
  have hf_enc (p : _ × _) : f (encBallPair n t p) = affineLatticeShift B₀ M (2 ^ t) p.1 p.2 := by
    simp only [f, inst, ofFn_encBallPair, affineShiftVec_ofMatrix_intCast]
  have henc (x) : encodeVecModPow2 (f x) = affineShiftModPow2Bits inst (List.ofFn x) :=
    encodeVecModPow2_affineShiftVec inst (List.ofFn x)
  have hsh_inj : Set.InjOn (fun p : _ × _ => affineLatticeShift B₀ M (2 ^ t) p.1 p.2) Ball :=
    hf.coe_toFinset ▸ injOn_affineLatticeShift hB₀ hM hd hnoWrap
  set vIn : Qubits W := ∑ p ∈ Ball, (ballAmp M T s p : ℂ) •
    ket (inputState W (List.ofFn (encBallPair n t p)))
  set Ψ := truncatedLatticeGaussianVec B₀ M t T s Ru d
  set Z : ℝ := √(∑ p ∈ Ball, ballAmp M T s p ^ 2)
  have hvIn_norm : ‖vIn‖ = Z := by
    rw [norm_sum_smul_ket_of_injOn fun p₁ h₁ p₂ h₂ h => hsh_inj h₁ h₂ ((hf_enc p₁).symm.trans
      ((congrArg f (List.ofFn_injective (inputState_inj (by simp)
        (by simpa only [List.length_ofFn] using (Nat.le_add_right _ _).trans hW) h))).trans
        (hf_enc p₂)))]
    simp only [Z, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hΨ_eq := truncatedLatticeGaussianVec_eq_sum_ket B₀ M t T s Ru d Ball fun _ => hf.mem_toFinset
  have hΨ_norm : ‖Ψ‖ = Z := by
    rw [show Ψ = _ from hΨ_eq, norm_sum_smul_ket_of_injOn fun _ h₁ _ h₂ h =>
      hsh_inj h₁ h₂ ((bitsEquivZModVec t n).symm.injective h)]
    simp only [Z, ballAmp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let S := Ball.filter (bddSolvesGrid B₀ M (2 ^ t) d solve)
  have hraw := norm_eval_coherentAffineQFTCodes_sub_of_injOn (F := F) (G := G)
    (Nat.mul_le_mul_right t (Nat.le_add_left n n)) hW (f := f)
    (g := fun v => BitString.ofList ((n + n) * t) (bddUncomputeBits inst solve (List.ofFn v)))
    (fun x y => by simpa only [henc x] using hF x y) hG (encBallPair n t) Ball S
    (fun p₁ h₁ p₂ h₂ h => hsh_inj h₁ h₂ ((hf_enc p₁).symm.trans (h.trans (hf_enc p₂))))
    (fun p hp => by
      obtain ⟨hu, hz⟩ := hf.mem_toFinset.mp (Finset.mem_filter.mp hp).1
      have hlen : (affineShiftModPow2Bits inst (List.ofFn (encBallPair n t p))).length = n * t :=
        length_affineShiftModPow2Bits inst _
      rw [henc, BitString.ofFn_ofList hlen, ofFn_encBallPair,
        bddUncomputeBits_affineShiftModPow2Bits hB₀ hM hd hnoWrap hu hz (Finset.mem_filter.mp hp).2]
      rfl) (fun p => (ballAmp M T s p : ℂ))
  have hOut_eq : (∑ p ∈ Ball, (ballAmp M T s p : ℂ) • ket (inputState W (List.ofFn
      ((bitsEquivZModVec t n).symm (f (encBallPair n t p)))))) =
      embedState (blockEmb 0 hnt) (inputState W []) Ψ := by
    rw [show Ψ = _ from hΨ_eq, map_sum]
    exact Finset.sum_congr rfl fun p _ => by
      simp only [hf_enc p, map_smul, embedState_ket, glue_blockEmb_inputState hnt [] rfl,
        List.nil_append, ballAmp]
  simp only [show List.ofFn (0 : BitString (n * t)) = List.replicate (n * t) false from
    List.ofFn_const _ false, inputState_append_replicate_false, hOut_eq] at hraw
  have hbad : ∑ p ∈ Ball \ S, ‖(ballAmp M T s p : ℂ)‖ ^ 2 =
      ∑ p ∈ Ball, if bddSolvesGrid B₀ M (2 ^ t) d solve p then 0 else ballAmp M T s p ^ 2 := by
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun p hp => by
      by_cases hs : bddSolvesGrid B₀ M (2 ^ t) d solve p <;> simp [S, hp, hs]
  rw [NormedSpace.normalize, NormedSpace.normalize, hvIn_norm, hΨ_norm, ← Complex.coe_smul,
    ← Complex.coe_smul, map_smul, map_smul, map_smul, ← smul_sub, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine (mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq ?_
  rw [mul_left_comm, inv_mul_eq_div, ← Real.sqrt_div (by positivity), hbad]
  rfl

private theorem norm_eval_coherentAffineQFTCodes_productGaussian_sub_le {n M t W : ℕ}
    {B₀ : Matrix (Fin n) (Fin n) ℤ} (hB₀ : B₀.det ≠ 0) (hM : 0 < M)
    (hW : (n + n) * t + n * t ≤ W) (hnt : 0 + n * t ≤ W)
    {F G : List GateCode} {solve : List ℚ → List ℤ}
    (hF : ∀ (x : BitString ((n + n) * t)) (y : BitString (n * t)),
      (Circuit.ofCodes W F).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++
          List.ofFn (y + BitString.ofList (n * t)
            (affineShiftModPow2Bits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ (List.ofFn x))))))
    (hG : ∀ (u : BitString ((n + n) * t)) (v : BitString (n * t)),
      (Circuit.ofCodes W G).eval (ket (inputState W (List.ofFn u ++ List.ofFn v))) =
        ket (inputState W (List.ofFn (u + BitString.ofList ((n + n) * t)
            (bddUncomputeBits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ solve (List.ofFn v))) ++
          List.ofFn v)))
    {T s Ru d : ℝ} (hT : 0 < T) (hs : 0 < s) (hRu : 0 ≤ Ru) (hd0 : 0 ≤ d)
    (hd : 2 * d < minimum (intLattice B₀))
    (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ)) :
    ‖(Circuit.ofDyadicCodes W (coherentAffineQFTCodes t n ((n + n) * t) F G)).eval
        (productGaussianInputState n t W T ((M : ℝ) * s)) -
      (Circuit.ofDyadicCodes W (qftNDCodes t n)).eval
        (embedState (blockEmb 0 hnt) (inputState W [])
          (normalize (truncatedLatticeGaussianVec B₀ M t T s Ru d)))‖ ≤
      2 * √((2 : ℝ) ^ n * Real.exp (-3 * π * Ru ^ 2 / (2 * T ^ 2)) +
        (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2))) +
        √2 * √(bddBallBadMass B₀ M (2 ^ t) T s Ru d solve) := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have hbot : intLattice B₀ = ⊥ := eq_bot_iff.mpr fun v _ =>
      (Submodule.mem_bot ℤ).mpr (PiLp.ext fun i => i.elim0)
    rw [hbot, ZLattice.minimum_bot] at hd
    linarith
  have hB1 : (1 : ℝ) ≤ ‖matR B₀‖ := one_le_norm_matR_of_det_ne_zero hB₀ ⟨0, hn⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hRuW : 2 * Ru < ((2 ^ t : ℕ) : ℝ) := by
    have hBRu : Ru ≤ ‖matR B₀‖ * Ru := le_mul_of_one_le_left hRu hB1
    nlinarith [mul_le_mul_of_nonneg_right hM1 (hRu.trans hBRu)]
  have hdW : 2 * (M : ℝ) * d < ((2 ^ t : ℕ) : ℝ) := by
    nlinarith [mul_nonneg (norm_nonneg (matR B₀)) hRu]
  let ψB : Qubits W := normalize (∑ p ∈ (finite_truncatedGaussianBall (n := n) M Ru d).toFinset,
    (ballAmp M T s p : ℂ) • ket (inputState W (List.ofFn (encBallPair n t p))))
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((Circuit.ofDyadicCodes W (coherentAffineQFTCodes t n ((n + n) * t) F G)).eval ψB) _).trans ?_
  rw [← map_sub, Circuit.norm_eval]
  refine add_le_add ?_
    (norm_eval_coherentAffineQFTCodes_ball_sub_le hB₀ hM hW hnt hF hG hd hnoWrap)
  simpa only [ψB, ballAmp, ofFn_encBallPair] using
    norm_productGaussianInputState_sub_normalize_ball_le hM (by omega) hT hs hRu hd0 hRuW hdW

/-- **Explicit-circuit partial-failure dual-lattice quantum BDD-to-DGS bound**: generalizes
`closeTo_measureOut_coherentAffineQFTCodes_of_bdd` to an arbitrary deterministic solver `solve`
without requiring `solve` to succeed on every point of the truncation ball. Because
`affineLatticeShift` is injective on `‖u‖ ≤ Ru, ‖z‖ ≤ M * d`, the failing-branch uncomputation
errors are pairwise orthogonal with squared norm at most `2`, adding at most
`√2 * √(bddBallBadMass B₀ M (2 ^ t) T s Ru d solve)` to the `CloseTo` distance (and recovering
`closeTo_measureOut_coherentAffineQFTCodes_of_bdd` when `bddBallBadMass = 0`). -/
theorem closeTo_measureOut_coherentAffineQFTCodes_of_bdd_partial {n M t W : ℕ}
    {B₀ : Matrix (Fin n) (Fin n) ℤ} (hB₀ : B₀.det ≠ 0)
    (hW : (n + n) * t + n * t ≤ W) {F G : List GateCode} {solve : List ℚ → List ℤ}
    (hF : ∀ (x : BitString ((n + n) * t)) (y : BitString (n * t)),
      (Circuit.ofCodes W F).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++
          List.ofFn (y + BitString.ofList (n * t)
            (affineShiftModPow2Bits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ (List.ofFn x))))))
    (hG : ∀ (u : BitString ((n + n) * t)) (v : BitString (n * t)),
      (Circuit.ofCodes W G).eval (ket (inputState W (List.ofFn u ++ List.ofFn v))) =
        ket (inputState W (List.ofFn (u + BitString.ofList ((n + n) * t)
            (bddUncomputeBits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ solve (List.ofFn v))) ++
          List.ofFn v)))
    {T s Ru d R δ : ℝ} (hT : 0 < T) (hs : 0 < s) (hRu : 0 ≤ Ru) (hd0 : 0 ≤ d)
    (hd : 2 * d < minimum (intLattice B₀))
    (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ))
    (hR : 0 ≤ R) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hM : R + ‖(matR B₀)⁻¹‖ * δ < (M : ℝ) / 2)
    {ψ : Qubits W} (hψ : ‖ψ‖ = 1) :
    letI : IsZLattice ℝ (intLattice B₀) := isZLattice_intLattice hB₀
    letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀)) :=
      discreteTopology_dualSubmodule (intLattice B₀)
    let C := Circuit.ofDyadicCodes W (coherentAffineQFTCodes t n ((n + n) * t) F G)
    CloseTo
      (measureOut (C.eval ψ) (by rw [Circuit.norm_eval, hψ])
        (fun y => qftDualDecode B₀ hB₀ M (2 ^ t)
          (bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))))
      (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀))
        (1 / (√2 * s)) (by positivity) 0)
      (ENNReal.ofReal (‖ψ - productGaussianInputState n t W T ((M : ℝ) * s)‖ +
        2 * qftTruncationError B₀ M (2 ^ t) T s Ru d +
        qftDualSamplingError B₀ M (2 ^ t) T s R δ +
        √2 * √(bddBallBadMass B₀ M (2 ^ t) T s Ru d solve))) := by
  have hMpos : 0 < M :=
    (Nat.cast_pos (α := ℝ)).mp (by linarith [mul_nonneg (norm_nonneg (matR B₀)⁻¹) hδ0])
  have hnt : 0 + n * t ≤ W := by omega
  have hunc := norm_eval_coherentAffineQFTCodes_productGaussian_sub_le hB₀ hMpos hW hnt hF hG
    hT hs hRu hd0 hd hnoWrap
  have htail : 2 * √((2 : ℝ) ^ n * Real.exp (-3 * π * Ru ^ 2 / (2 * T ^ 2)) +
      (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2))) ≤
      qftTruncationError B₀ M (2 ^ t) T s Ru d := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
    have heL := gaussianMass_zero_sub_one_nonneg (intLattice B₀) (√2 * s) (by positivity)
    have hew := qftWrapError_nonneg B₀ hMpos (Nat.two_pow_pos t) T hs
    linarith
  refine (closeTo_measureOut_qftDualDecode_of_norm_sub_le hB₀ hnt hT hs hRu hd0 hR hδ0 hδ1 hM
    hunc hψ).mono (ENNReal.ofReal_le_ofReal ?_)
  linarith [norm_normalize_truncatedLatticeGaussianVec_sub_le hB₀ t hMpos hT hs hRu hd0]

private theorem exists_regevQuantumStepCoreCodes_partial {α : Type} {enc : α ↪ List Bool}
    {inst : α → AffineShiftInstance} {solve : α × List ℚ → List ℤ}
    (hinst : ComputableInPolyTime inst enc encAffineShiftInstance)
    (hsolve : ComputableInPolyTime solve (encBDDTargetQuery enc) (encList encIntBin)) :
    ∃ (w : α → ℕ) (C : α → List DyadicGateCode),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime C enc (encList encDyadicGateCode) ∧
      (∀ a, ((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth +
        (inst a).basis.numRows * (inst a).bitWidth ≤ w a) ∧
      (∀ a, ∀ g ∈ C a, g.WellFormed (w a)) ∧
      ∀ (a : α) {n t M : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ},
        inst a = ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ →
        ∀ (hB₀ : B₀.det ≠ 0) {T s Ru d R δ : ℝ},
          0 < T → ∀ (hs : 0 < s), 0 ≤ Ru → 0 ≤ d →
          2 * d < minimum (intLattice B₀) →
          2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ) →
          0 ≤ R → 0 ≤ δ → δ < 1 / 2 →
          R + ‖(matR B₀)⁻¹‖ * δ < (M : ℝ) / 2 →
          ∀ W, w a ≤ W → ∀ {ψ : Qubits W} (hψ : ‖ψ‖ = 1),
            letI : IsZLattice ℝ (intLattice B₀) := isZLattice_intLattice hB₀
            letI : DiscreteTopology
                (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀)) :=
              discreteTopology_dualSubmodule (intLattice B₀)
            CloseTo
              (measureOut ((Circuit.ofDyadicCodes W (C a)).eval ψ)
                (by rw [Circuit.norm_eval, hψ])
                (fun y => qftDualDecode B₀ hB₀ M (2 ^ t)
                  (bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))))
              (discreteGaussian
                (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀))
                (1 / (√2 * s)) (by positivity) 0)
              (ENNReal.ofReal (‖ψ - productGaussianInputState n t W T ((M : ℝ) * s)‖ +
                2 * qftTruncationExpBound B₀ M (2 ^ t) T s Ru d +
                qftDualSamplingExpBound B₀ M (2 ^ t) T s R δ +
                √2 * √(bddBallBadMass B₀ M (2 ^ t) T s Ru d (fun tgt => solve (a, tgt))))) := by
  obtain ⟨w, F, G, hw, hF, hG, hle, hclsF, hclsG, hFket, hGket⟩ :=
    exists_affineShiftUncomputeCodes hinst (computableInPolyTime_bddUncomputeBits hinst hsolve)
  refine ⟨w, fun a => coherentAffineQFTCodes (inst a).bitWidth (inst a).basis.numRows
      (((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth) (F a) (G a),
    hw, computableInPolyTime_coherentAffineQFTCodes (by polytime) (by polytime) (by polytime) hF hG,
    hle, fun a => wellFormed_coherentAffineQFTCodes (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      (hle a) (hclsF a) (hclsG a), ?_⟩
  intro a n t M B₀ hinst_eq hB₀ T s Ru d R δ hT hs hRu hd0 hd hnoWrap hR hδ0 hδ1 hM W hW ψ hψ
  by_cases hbd : qftDualSamplingExpBound B₀ M (2 ^ t) T s R δ ≤ 1
  · have hMpos : 0 < M :=
      (Nat.cast_pos (α := ℝ)).mp (by linarith [mul_nonneg (norm_nonneg (matR B₀)⁻¹) hδ0])
    have hW' : (n + n) * t + n * t ≤ W := by
      simpa only [hinst_eq, RowTable.numCols_ofMatrix, RowTable.numRows_ofMatrix] using
        (hle a).trans hW
    have hnt : 0 + n * t ≤ W := by omega
    let PFG (I : AffineShiftInstance) : Prop :=
      ∀ (x : BitString ((I.basis.numCols + I.basis.numRows) * I.bitWidth))
        (y : BitString (I.basis.numRows * I.bitWidth)),
        (Circuit.ofCodes W (F a)).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
          ket (inputState W (List.ofFn x ++ List.ofFn (y + BitString.ofList _
            (affineShiftModPow2Bits I (List.ofFn x))))) ∧
        (Circuit.ofCodes W (G a)).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
          ket (inputState W (List.ofFn (x + BitString.ofList _
            (bddUncomputeBits I (fun tgt => solve (a, tgt)) (List.ofFn y))) ++ List.ofFn y))
    have hFG : PFG ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ :=
      Eq.ndrec (motive := PFG) (fun x y => ⟨hFket a W hW x y, hGket a W hW x y⟩) hinst_eq
    dsimp +instances only [PFG, RowTable.numCols_ofMatrix, RowTable.numRows_ofMatrix] at hFG
    simp only [hinst_eq, RowTable.numCols_ofMatrix, RowTable.numRows_ofMatrix]
    have hunc := norm_eval_coherentAffineQFTCodes_productGaussian_sub_le hB₀ hMpos hW' hnt
      (fun x y => (hFG x y).1) (fun u v => (hFG u v).2) hT hs hRu hd0 hd hnoWrap
    have htail : 2 * √((2 : ℝ) ^ n * Real.exp (-3 * π * Ru ^ 2 / (2 * T ^ 2)) +
        (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2))) ≤
        qftTruncationExpBound B₀ M (2 ^ t) T s Ru d := by
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
      have h1 : 0 ≤ (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2)) := by positivity
      have h2 : 0 ≤ 4 * (2 * √2) ^ n * Real.exp (-3 * π * ((2 ^ t : ℕ) : ℝ) ^ 2 /
          (64 * max s (T * ‖matR B₀‖) ^ 2 * (M : ℝ) ^ 2)) := by positivity
      linarith
    refine (closeTo_measureOut_qftDualDecode_of_norm_sub_le hB₀ hnt hT hs hRu hd0 hR hδ0 hδ1 hM
      hunc hψ).mono (ENNReal.ofReal_le_ofReal ?_)
    linarith [norm_normalize_truncatedLatticeGaussianVec_sub_le_exp hB₀ t hMpos hT hs hRu hd0 hd.le,
      qftDualSamplingError_le_expBound hB₀ hMpos (Nat.two_pow_pos t) hT hs hR hδ0 hbd]
  · intro E
    have htr : 0 ≤ qftTruncationExpBound B₀ M (2 ^ t) T s Ru d :=
      mul_nonneg zero_le_two (Real.sqrt_nonneg _)
    have hbm : 0 ≤ √2 * √(bddBallBadMass B₀ M (2 ^ t) T s Ru d (fun tgt => solve (a, tgt))) := by
      positivity
    refine (PMF.toOuterMeasure_le_one _ E).trans (le_trans ?_ le_add_self)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [norm_nonneg (ψ - productGaussianInputState n t W T ((M : ℝ) * s))])

/-! ### 3. Primal basis-coordinate readout and compiled `GateCode` quantum step -/

/-- The `intLatticeBasis B hB` coordinates of `qftPrimalDecode B M Q y` are exactly
`qftDualDecodeCoords (scaledDualBasis B) M Q y` (for every `B.det ≠ 0` and every `n`, including
`n = 0`). -/
@[simp] theorem repr_intLatticeBasis_qftPrimalDecode {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) (M Q : ℕ)
    (y : Fin n → ZMod Q) (j : Fin n) :
    (intLatticeBasis B hB).repr (qftPrimalDecode B M Q y) j =
      qftDualDecodeCoords (scaledDualBasis B) M Q y j := by
  have hexp : qftPrimalDecode B M Q y =
      ∑ k : Fin n, qftDualDecodeCoords (scaledDualBasis B) M Q y k • intLatticeBasis B hB k := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    simp only [qftPrimalDecode, Submodule.coe_sum, SetLike.val_smul, coe_intLatticeBasis_apply,
      Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, zsmul_eq_mul, Pi.mul_apply,
      Pi.intCast_apply, intCol, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, mul_comm]
  rw [hexp, Module.Basis.repr_sum_self]

/-- Running the executable readout `qftDualDecodeCoordsBits` on the scaled dual instance
`⟨t, M, scaledDualIntTable (RowTable.ofMatrix B)⟩` and any raw measurement word `yWord` produces the
exact `intLatticeBasis B hB` coordinate list of `qftPrimalDecode B M (2 ^ t)` on the first `n * t`
bits (in all dimensions, including `n = 0`). -/
theorem qftDualDecodeCoordsBits_scaledDual_eq_repr {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) (M t : ℕ) (yWord : List Bool) :
    qftDualDecodeCoordsBits ⟨t, (M : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩ yWord =
      List.ofFn fun j => (intLatticeBasis B hB).repr
        (qftPrimalDecode B M (2 ^ t)
          (bitsEquivZModVec t n (BitString.ofList (n * t) yWord))) j := by
  rw [scaledDualIntTable_ofMatrix, qftDualDecodeCoordsBits_ofMatrix]
  simp only [repr_intLatticeBasis_qftPrimalDecode]

/-- Basis-coordinate `CloseTo` equivalence: decoding a raw measurement-word distribution `μ` via
`qftDualDecodeCoordsBits` on `scaledDualIntTable (RowTable.ofMatrix B)` is `ε`-close to the
`intLatticeBasis B hB` coordinate-list law of `discreteGaussian (intLattice B) s' hs' 0` iff
decoding `μ` via `qftPrimalDecode B M (2 ^ t)` is `ε`-close to
`discreteGaussian (intLattice B) s' hs' 0`. -/
theorem closeTo_map_qftDualDecodeCoordsBits_scaledDual_iff {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) (M t : ℕ)
    (μ : PMF (List Bool)) {s' : ℝ} (hs' : 0 < s') (ε : ℝ≥0∞) :
    CloseTo
      (μ.map (qftDualDecodeCoordsBits ⟨t, (M : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩))
      ((discreteGaussian (intLattice B) s' hs' 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) ε ↔
    CloseTo
      (μ.map fun y => qftPrimalDecode B M (2 ^ t)
        (bitsEquivZModVec t n (BitString.ofList (n * t) y)))
      (discreteGaussian (intLattice B) s' hs' 0) ε := by
  let toCoords : intLattice B → List ℤ :=
    fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j
  let ofCoords : List ℤ → intLattice B := fun c =>
    ∑ j : Fin n, c.getD j.val 0 • intLatticeBasis B hB j
  have hleft : ofCoords ∘ toCoords = id := funext fun v => by
    change ∑ j : Fin n, (List.ofFn fun k => (intLatticeBasis B hB).repr v k).getD j.val 0 •
      intLatticeBasis B hB j = v
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, ↓reduceDIte,
      Option.getD_some]
    exact (intLatticeBasis B hB).sum_repr v
  have hdec : qftDualDecodeCoordsBits ⟨t, (M : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩ =
      toCoords ∘ fun y => qftPrimalDecode B M (2 ^ t)
        (bitsEquivZModVec t n (BitString.ofList (n * t) y)) :=
    funext (qftDualDecodeCoordsBits_scaledDual_eq_repr hB M t)
  rw [hdec, ← PMF.map_comp]
  change CloseTo _ ((discreteGaussian (intLattice B) s' hs' 0).map toCoords) ε ↔ _
  refine ⟨fun h => ?_, fun h => h.map toCoords⟩
  simpa only [PMF.map_comp, ← Function.comp_assoc, hleft, Function.id_comp, PMF.map_id] using
    h.map ofCoords

private theorem closeTo_primalCoords_of_dual {n M t m : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {s' : ℝ} (hs' : 0 < s')
    {φ : Qubits m} (hφ : ‖φ‖ = 1) {ε : ℝ≥0∞}
    (hdual :
      let B₀ := scaledDualBasis B
      let s₀ := |(B.det : ℝ)| / (√2 * s')
      letI : IsZLattice ℝ (intLattice B₀) := isZLattice_intLattice (det_scaledDualBasis_ne_zero hB)
      letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀)) :=
        discreteTopology_dualSubmodule _
      CloseTo
        (measureOut φ hφ (fun y => qftDualDecode B₀ (det_scaledDualBasis_ne_zero hB) M (2 ^ t)
          (bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))))
        (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀))
          (1 / (√2 * s₀)) (by
            have : 0 < |(B.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hB)
            positivity) 0) ε) :
    CloseTo
      (measureOut φ hφ (fun y => qftDualDecodeCoordsBits
        ⟨t, (M : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩ (List.ofFn y)))
      ((discreteGaussian (intLattice B) s' hs' 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) ε := by
  have hdet_pos : 0 < |(B.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hB)
  have hwidth : s' / |(B.det : ℝ)| = 1 / (√2 * (|(B.det : ℝ)| / (√2 * s'))) := by
    field_simp [hdet_pos.ne', hs'.ne', (Real.sqrt_pos.mpr two_pos).ne']
  change CloseTo (measureOut φ hφ
    (qftDualDecodeCoordsBits ⟨t, (M : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩ ∘ List.ofFn))
    _ _
  rw [← measureOut_map, closeTo_map_qftDualDecodeCoordsBits_scaledDual_iff hB M t _ hs',
    measureOut_map]
  change CloseTo (measureOut φ hφ (qftPrimalDecode B M (2 ^ t) ∘
    fun y => bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))) _ _
  rw [← measureOut_map, closeTo_map_qftPrimalDecode_iff hB M (2 ^ t) _ hs', measureOut_map]
  simp only [hwidth]
  exact hdual

private theorem qftDualDecodeCoordsBits_ofFn_comp_castLE {n t m W : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (M : ℕ) (hnt : n * t ≤ m) (hmW : m ≤ W) (y : Fin W → Bool) :
    qftDualDecodeCoordsBits ⟨t, (M : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩
        (List.ofFn (y ∘ Fin.castLE hmW)) =
      qftDualDecodeCoordsBits ⟨t, (M : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩
        (List.ofFn y) := by
  have hbits : BitString.ofList (n * t) (List.ofFn (y ∘ Fin.castLE hmW)) =
      BitString.ofList (n * t) (List.ofFn y) := funext fun i => by
    simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show i.val < m by omega, show i.val < W by omega, ↓reduceDIte, Option.getD_some,
      Function.comp_apply, Fin.castLE_mk]
  rw [scaledDualIntTable_ofMatrix, qftDualDecodeCoordsBits_ofMatrix,
    qftDualDecodeCoordsBits_ofMatrix, hbits]

private theorem qftDualSamplingExpBound_nonneg {n M Q : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    {T s R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) :
    0 ≤ qftDualSamplingExpBound B M Q T s R δ := by
  unfold qftDualSamplingExpBound
  dsimp only
  positivity

private theorem nonneg_of_one_le_natCast_mul {N : ℕ} {ε : ℝ} (h : 1 ≤ (N : ℝ) * ε) : 0 ≤ ε := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num at h
  · have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    nlinarith

private theorem closeTo_compiled_primalCoords {n t M m invEps W : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (hnt : n * t ≤ m) {gs : List DyadicGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m)
    (hW : dyadicCompileWidth m (dyadicCompilePrec invEps gs.length) ≤ W)
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) {ν : PMF (List ℤ)} {ε_comp ε_step : ℝ}
    (hεc : 1 ≤ (invEps : ℝ) * ε_comp) (hεs : 0 ≤ ε_step)
    (hdyad : CloseTo
      (measureOut ((Circuit.ofDyadicCodes m gs).eval ψ) (by rw [Circuit.norm_eval, hψ])
        (fun y => qftDualDecodeCoordsBits
          ⟨t, (M : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩ (List.ofFn y)))
      ν (ENNReal.ofReal ε_step)) :
    CloseTo
      (measureOut
        ((Circuit.ofCodes W (compileDyadicCodesInvEps m invEps gs)).eval
          (embedRealEncode ((le_dyadicCompileWidth m _).trans hW) ψ))
        (by rw [Circuit.norm_eval, norm_embedRealEncode, hψ])
        (fun y => qftDualDecodeCoordsBits
          ⟨t, (M : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩ (List.ofFn y)))
      ν (ENNReal.ofReal (ε_comp + ε_step)) := by
  have hcomp := closeTo_measureOut_compileDyadicCodesInvEps hεc hgs hW hψ
    (fun y => qftDualDecodeCoordsBits
      ⟨t, (M : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩ (List.ofFn y))
  simp_rw [qftDualDecodeCoordsBits_ofFn_comp_castLE B M hnt] at hcomp
  rw [ENNReal.ofReal_add (nonneg_of_one_le_natCast_mul hεc) hεs]
  exact hcomp.trans hdyad

private theorem stepExpSum_nonneg {n M Q : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℤ)
    {T s Ru d R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) :
    0 ≤ 2 * qftTruncationExpBound B₀ M Q T s Ru d + qftDualSamplingExpBound B₀ M Q T s R δ :=
  add_nonneg (mul_nonneg zero_le_two (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))
    (qftDualSamplingExpBound_nonneg B₀ hR hδ)

/-- **Uniform polynomial-time compiled native `GateCode` primal quantum BDD-to-DGS step (pointwise
partial-failure bound, parameterized by `prep`)**: intermediate step toward `#1213`. Given a
polynomial-time primal instance map `inst a = (t, M, B)`, a deterministic polynomial-time BDD
solver `solve : α × List ℚ → List ℤ` on `intLattice (scaledDualBasis B)`, a polynomial-time
well-formed `DyadicGateCode` state-preparation family `(wPrep, prep)` (matching
`exists_regevQuantumStepPrimalCodes_of_prep` verbatim), and a unary polynomial-time inverse
compilation error `invEps : α → ℕ`, produces a polynomial-time uniform, well-formed native
`GateCode` (`{H, NOT, CNOT, Toffoli}`) circuit family `(w, G)`. Starting from
`|0⟩ = inputState W []` (`W ≥ w a`) and decoding via the executable polynomial-time readout
`qftDualDecodeCoordsBits` on
`scaledDualIntTable (RowTable.ofMatrix B)` yields a distribution within
`ε_comp + ε_prep + 2 * qftTruncationExpBound + qftDualSamplingExpBound + √2 * √(bddBallBadMass ...)`
(`CloseTo`) of the `intLatticeBasis B hB` coordinate-list law of
`ZLattice.discreteGaussian (intLattice B) s' hs' 0` whenever `1 ≤ invEps a * ε_comp`. -/
theorem exists_regevQuantumStepCompiledPrimal_of_prep {α : Type} {enc : α ↪ List Bool}
    {inst : α → AffineShiftInstance} {solve : α × List ℚ → List ℤ}
    {wPrep : α → ℕ} {prep : α → List DyadicGateCode} {invEps : α → ℕ}
    (hinst : ComputableInPolyTime inst enc encAffineShiftInstance)
    (hsolve : ComputableInPolyTime solve (encBDDTargetQuery enc) (encList encIntBin))
    (hwPrep : ComputableInPolyTime wPrep enc encUnary)
    (hprep : ComputableInPolyTime prep enc (encList encDyadicGateCode))
    (hprepWF : ∀ a, ∀ g ∈ prep a, g.WellFormed (wPrep a))
    (hinvEps : ComputableInPolyTime invEps enc encUnary) :
    ∃ (w : α → ℕ) (G : α → List GateCode),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime G enc (encList encGateCode) ∧
      (∀ a, wPrep a + 1 ≤ w a ∧
        ((inst a).basis.numRows + (inst a).basis.numRows) * (inst a).bitWidth +
          (inst a).basis.numRows * (inst a).bitWidth + 1 ≤ w a) ∧
      (∀ a, ∀ g ∈ G a, g.WellFormed (w a)) ∧
      ∀ (a : α) {n t M : ℕ} {B : Matrix (Fin n) (Fin n) ℤ},
        inst a = ⟨t, (M : ℤ), RowTable.ofMatrix B⟩ →
        ∀ (hB : B.det ≠ 0),
          (n + n) * t ≤ wPrep a →
          ∀ {T s' Ru d R δ ε_prep ε_comp : ℝ},
            0 < T → ∀ (hs' : 0 < s'), 0 ≤ Ru → 0 ≤ d →
            let B₀ := scaledDualBasis B
            let s₀ := |(B.det : ℝ)| / (√2 * s')
            2 * d < minimum (intLattice B₀) →
            2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ) →
            0 ≤ R → 0 ≤ δ → δ < 1 / 2 →
            R + ‖(matR B₀)⁻¹‖ * δ < (M : ℝ) / 2 →
            ‖(Circuit.ofDyadicCodes (wPrep a) (prep a)).run (inputState (wPrep a) []) -
              productGaussianInputState n t (wPrep a) T ((M : ℝ) * s₀)‖ ≤ ε_prep →
            1 ≤ (invEps a : ℝ) * ε_comp →
            ∀ W, w a ≤ W →
              CloseTo
                (measureOut ((Circuit.ofCodes W (G a)).run (inputState W []))
                  (Circuit.norm_run _ _)
                  (fun y => qftDualDecodeCoordsBits
                    ⟨t, (M : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩ (List.ofFn y)))
                ((discreteGaussian (intLattice B) s' hs' 0).map
                  fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
                (ENNReal.ofReal (ε_comp + ε_prep +
                  2 * qftTruncationExpBound B₀ M (2 ^ t) T s₀ Ru d +
                  qftDualSamplingExpBound B₀ M (2 ^ t) T s₀ R δ +
                  √2 * √(bddBallBadMass B₀ M (2 ^ t) T s₀ Ru d
                    (fun tgt => solve (a, tgt))))) := by
  let dualInst : α → AffineShiftInstance := fun a =>
    ⟨(inst a).bitWidth, (inst a).scale, scaledDualIntTable (inst a).basis⟩
  obtain ⟨wCore, core, hwCore, hcore, hleCore, hWFCore, hsemCore⟩ :=
    exists_regevQuantumStepCoreCodes_partial (inst := dualInst) (by polytime [dualInst]) hsolve
  let w₀ : α → ℕ := fun a => max (wPrep a) (wCore a)
  let C : α → List DyadicGateCode := fun a => prep a ++ core a
  have hw₀ := ComputableInPolyTime.unary_max' hwPrep hwCore
  have hC : ComputableInPolyTime C enc (encList encDyadicGateCode) := by polytime [C]
  have hCWF (a : α) (g) (hg : g ∈ C a) : g.WellFormed (max (wPrep a) (wCore a)) := by
    rcases List.mem_append.mp hg with hg | hg
    · exact DyadicGateCode.shift_zero g ▸ (hprepWF a g hg).shift (by omega)
    · exact DyadicGateCode.shift_zero g ▸ (hWFCore a g hg).shift (by omega)
  let w : α → ℕ := fun a => dyadicCompileWidth (w₀ a) (dyadicCompilePrec (invEps a) (C a).length)
  let G : α → List GateCode := fun a => compileDyadicCodesInvEps (w₀ a) (invEps a) (C a)
  refine ⟨w, G, computableInPolyTime_dyadicCompileWidthInvEps hw₀ hinvEps hC,
    computableInPolyTime_compileDyadicCodesInvEps hw₀ hinvEps hC, fun a => ?_,
    fun a => wellFormed_compileDyadicCodesInvEps (hCWF a) le_rfl, ?_⟩
  · have htab := scaledDualIntTable_of_entry (T := (inst a).basis) rfl
      (B := Matrix.of fun i j => (inst a).basis.entry i.val j.val) (fun _ _ => rfl)
    have h1 : w₀ a + 1 ≤ w a := le_dyadicCompileWidth _ _
    have h2 : ((inst a).basis.numRows + (inst a).basis.numRows) * (inst a).bitWidth +
        (inst a).basis.numRows * (inst a).bitWidth ≤ wCore a := by
      simpa only [dualInst, htab, RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix] using
        hleCore a
    exact ⟨(Nat.add_le_add_right (le_max_left _ _) 1).trans h1,
      (Nat.add_le_add_right (h2.trans (le_max_right _ _)) 1).trans h1⟩
  · intro a n t M B hinst_eq hB hntP T s' Ru d R δ ε_prep ε_comp hT hs' hRu hd0 B₀ s₀ hd hnoWrap
      hR hδ0 hδ1 hM hεp hεc W hW
    have hs₀ : 0 < s₀ := div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hB)) (by positivity)
    have hdual_eq : dualInst a = ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ := by
      simp only [dualInst, hinst_eq, scaledDualIntTable_ofMatrix, B₀]
    have hnt_w₀ : n * t ≤ w₀ a :=
      (Nat.mul_le_mul_right t (Nat.le_add_left n n)).trans (hntP.trans (le_max_left _ _))
    have hdual := hsemCore a hdual_eq (det_scaledDualBasis_ne_zero hB) hT hs₀ hRu hd0 hd hnoWrap
      hR hδ0 hδ1 hM (w₀ a) (le_max_right _ _)
      (Circuit.norm_run (Circuit.ofDyadicCodes (w₀ a) (prep a)) (inputState (w₀ a) []))
    rw [norm_run_sub_productGaussian_widen (hprepWF a) hntP (le_max_left _ _)] at hdual
    have hrun : (Circuit.ofDyadicCodes (w₀ a) (C a)).eval (ket (inputState (w₀ a) [])) =
        (Circuit.ofDyadicCodes (w₀ a) (core a)).eval
          ((Circuit.ofDyadicCodes (w₀ a) (prep a)).run (inputState (w₀ a) [])) := by
      rw [Circuit.run, show C a = prep a ++ core a from rfl, Circuit.ofDyadicCodes_append,
        Circuit.eval_append]
    set ε_step := ε_prep + 2 * qftTruncationExpBound B₀ M (2 ^ t) T s₀ Ru d +
      qftDualSamplingExpBound B₀ M (2 ^ t) T s₀ R δ +
      √2 * √(bddBallBadMass B₀ M (2 ^ t) T s₀ Ru d (fun tgt => solve (a, tgt)))
    have hdyad := closeTo_primalCoords_of_dual hB hs' (by rw [Circuit.norm_eval, Circuit.norm_run])
      (hdual.mono (ENNReal.ofReal_le_ofReal (by linarith : _ ≤ ε_step)))
    have hstep_nn : 0 ≤ ε_step := by
      have hbm : 0 ≤ √2 * √(bddBallBadMass B₀ M (2 ^ t) T s₀ Ru d (fun tgt => solve (a, tgt))) := by
        positivity
      linarith [(norm_nonneg _).trans hεp,
        stepExpSum_nonneg (M := M) (Q := 2 ^ t) (T := T) (s := s₀) (Ru := Ru) (d := d) B₀ hR hδ0]
    have hres := closeTo_compiled_primalCoords B hnt_w₀ (hCWF a) hW
      (norm_ket (inputState (w₀ a) [])) hεc hstep_nn (by simpa only [hrun] using hdyad)
    simp only [embedRealEncode_ket_inputState ((le_dyadicCompileWidth _ _).trans hW)
      (show ([] : List Bool).length ≤ w₀ a from Nat.zero_le _)] at hres
    simp only [Circuit.run, G]
    exact hres.mono (ENNReal.ofReal_le_ofReal (by linarith))

/-- **Probabilistic-BDD `PMF.bind` corollary of `exists_regevQuantumStepCompiledPrimal_of_prep`**:
intermediate step toward `#1213`. Produces a single polynomial-time uniform, well-formed native
`GateCode` family `(w, G)` (independent of the distribution `μ`) such that for every `μ : PMF α`
whose support shares the primal instance `(t, M, B)` and satisfies the `prep` and `invEps` bounds
(allowing the execution width `W a ≥ w a` to depend on `a`, e.g., when `a` carries a variable-size
Gaussian pool and coin tape), if `solve (a, ·)` fails `BDD.IsSolution` on each truncation-ball
point with probability at most `δ_bdd` over `a ~ μ`, then the `μ.bind` output distribution is
within `ε_comp + ε_prep + 2 * qftTruncationExpBound + qftDualSamplingExpBound + √2 * √δ_bdd`
(`CloseTo`) of the `intLatticeBasis B hB` coordinate-list law of
`ZLattice.discreteGaussian (intLattice B) s' hs' 0`. -/
theorem exists_regevQuantumStepCompiledPrimal_of_prep_prob {α : Type} {enc : α ↪ List Bool}
    {inst : α → AffineShiftInstance} {solve : α × List ℚ → List ℤ}
    {wPrep : α → ℕ} {prep : α → List DyadicGateCode} {invEps : α → ℕ}
    (hinst : ComputableInPolyTime inst enc encAffineShiftInstance)
    (hsolve : ComputableInPolyTime solve (encBDDTargetQuery enc) (encList encIntBin))
    (hwPrep : ComputableInPolyTime wPrep enc encUnary)
    (hprep : ComputableInPolyTime prep enc (encList encDyadicGateCode))
    (hprepWF : ∀ a, ∀ g ∈ prep a, g.WellFormed (wPrep a))
    (hinvEps : ComputableInPolyTime invEps enc encUnary) :
    ∃ (w : α → ℕ) (G : α → List GateCode),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime G enc (encList encGateCode) ∧
      (∀ a, wPrep a + 1 ≤ w a ∧
        ((inst a).basis.numRows + (inst a).basis.numRows) * (inst a).bitWidth +
          (inst a).basis.numRows * (inst a).bitWidth + 1 ≤ w a) ∧
      (∀ a, ∀ g ∈ G a, g.WellFormed (w a)) ∧
      ∀ (μ : PMF α) {n t M : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
        {T s' Ru d R δ ε_prep ε_comp δ_bdd : ℝ},
        0 < T → ∀ (hs' : 0 < s'), 0 ≤ Ru → 0 ≤ d →
        let B₀ := scaledDualBasis B
        let s₀ := |(B.det : ℝ)| / (√2 * s')
        2 * d < minimum (intLattice B₀) →
        2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ) →
        0 ≤ R → 0 ≤ δ → δ < 1 / 2 →
        R + ‖(matR B₀)⁻¹‖ * δ < (M : ℝ) / 2 →
        (∀ a ∈ μ.support,
          inst a = ⟨t, (M : ℤ), RowTable.ofMatrix B⟩ ∧
          (n + n) * t ≤ wPrep a ∧
          ‖(Circuit.ofDyadicCodes (wPrep a) (prep a)).run (inputState (wPrep a) []) -
            productGaussianInputState n t (wPrep a) T ((M : ℝ) * s₀)‖ ≤ ε_prep ∧
          1 ≤ (invEps a : ℝ) * ε_comp) →
        (∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
          (μ.toOuterMeasure {a | ¬ BDD.IsSolution (intLattice B₀) d
            (qftGridTarget M (2 ^ t) (affineLatticeShift B₀ M (2 ^ t) u z))
            (toVecℤ fun i : Fin n =>
              (solve (a, qftGridTargetList M (2 ^ t)
                (affineLatticeShift B₀ M (2 ^ t) u z))).getD i.val 0)}).toReal ≤ δ_bdd) →
        ∀ (W : α → ℕ), (∀ a ∈ μ.support, w a ≤ W a) →
          CloseTo
            (μ.bind fun a =>
              measureOut ((Circuit.ofCodes (W a) (G a)).run (inputState (W a) []))
                (Circuit.norm_run _ _)
                (fun y => qftDualDecodeCoordsBits
                  ⟨t, (M : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩ (List.ofFn y)))
            ((discreteGaussian (intLattice B) s' hs' 0).map
              fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
            (ENNReal.ofReal (ε_comp + ε_prep +
              2 * qftTruncationExpBound B₀ M (2 ^ t) T s₀ Ru d +
              qftDualSamplingExpBound B₀ M (2 ^ t) T s₀ R δ +
              √2 * √δ_bdd)) := by
  obtain ⟨w, G, hw, hG, hle, hWF, hsem⟩ :=
    exists_regevQuantumStepCompiledPrimal_of_prep hinst hsolve hwPrep hprep hprepWF hinvEps
  refine ⟨w, G, hw, hG, hle, hWF, ?_⟩
  intro μ n t M B hB T s' Ru d R δ ε_prep ε_comp δ_bdd hT hs' hRu hd0 B₀ s₀ hd hnoWrap hR hδ0 hδ1
    hM hsupp hfail W hW
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  obtain ⟨-, -, hεp₀, hεc₀⟩ := hsupp a₀ ha₀
  have hbase : 0 ≤ ε_comp + ε_prep + 2 * qftTruncationExpBound B₀ M (2 ^ t) T s₀ Ru d +
      qftDualSamplingExpBound B₀ M (2 ^ t) T s₀ R δ := by
    linarith [nonneg_of_one_le_natCast_mul hεc₀, (norm_nonneg _).trans hεp₀,
      stepExpSum_nonneg (M := M) (Q := 2 ^ t) (T := T) (s := s₀) (Ru := Ru) (d := d) B₀ hR hδ0]
  exact closeTo_bind_regevQuantumStep_of_bdd_prob μ (solve := fun a tgt => solve (a, tgt)) hbase
    (fun a ha => by
      obtain ⟨hi, hntP, hεp, hεc⟩ := hsupp a ha
      exact hsem a hi hB hntP hT hs' hRu hd0 hd hnoWrap hR hδ0 hδ1 hM hεp hεc (W a) (hW a ha))
    hfail

end Cslib.Crypto

end

/-! ### 4. Unconditional non-vacuity, boundary, and sharpness witnesses -/

namespace Cslib.Crypto

open Cslib.Crypto.SIS.MR07 Cslib.Probability Cslib.Quantum Cslib.Quantum.Synthesis
open Turing.MultiTapeTM ZLattice
open scoped ENNReal Matrix.Norms.L2Operator Real _root_.Matrix

private theorem singletonBall1D_spec :
    (∀ v : Fin 1 → ℤ, ‖toVecℤ v‖ ≤ 0 → v = 0) ∧
      BDD.IsSolution (intLattice !![(1 : ℤ)]) 0
        (qftGridTarget 1 4 (affineLatticeShift !![(1 : ℤ)] 1 4 0 0))
        (toVecℤ fun i : Fin 1 => ([0] : List ℤ).getD i.val 0) ∧
      bddBallBadMass !![(1 : ℤ)] 1 4 1 1 0 0 (fun _ => [1]) = 1 := by
  classical
  have hzero1 : ∀ v : Fin 1 → ℤ, ‖toVecℤ v‖ ≤ 0 → v = 0 := fun v hv => funext fun i =>
    Int.cast_eq_zero.mp (abs_nonpos_iff.mp <|
      le_trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toVecℤ v) i) hv)
  have hsol0 : BDD.IsSolution (intLattice !![(1 : ℤ)]) 0
      (qftGridTarget 1 4 (affineLatticeShift !![(1 : ℤ)] 1 4 0 0))
      (toVecℤ fun i : Fin 1 => ([0] : List ℤ).getD i.val 0) := by
    refine ⟨(mem_intLattice_iff _ _).mpr ⟨0, PiLp.ext fun i => by
        fin_cases i
        simp⟩, ?_⟩
    have hsub : qftGridTarget 1 4 (affineLatticeShift !![(1 : ℤ)] 1 4 0 0) -
        toVecℤ (fun i : Fin 1 => ([0] : List ℤ).getD i.val 0) = 0 := PiLp.ext fun i => by
      fin_cases i
      simp [qftGridTarget, affineLatticeShift]
    rw [hsub, norm_zero]
  have hnot1 : ¬ BDD.IsSolution (intLattice !![(1 : ℤ)]) 0
      (qftGridTarget 1 4 (affineLatticeShift !![(1 : ℤ)] 1 4 0 0))
      (toVecℤ fun i : Fin 1 => ([1] : List ℤ).getD i.val 0) := by
    rintro ⟨-, hle⟩
    have h0 := (PiLp.norm_apply_le
      (qftGridTarget 1 4 (affineLatticeShift !![(1 : ℤ)] 1 4 0 0) -
        toVecℤ fun i : Fin 1 => ([1] : List ℤ).getD i.val 0) 0).trans hle
    simp only [qftGridTarget, affineLatticeShift, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero, Int.cast_zero, ZMod.valMinAbs_zero,
      Fin.val_zero, List.getD_cons_zero, Int.cast_one, zero_sub, norm_neg, norm_one] at h0
    linarith
  have hS : (finite_truncatedGaussianBall (n := 1) 1 0 0).toFinset = {(0, 0)} := by
    ext ⟨u, z⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.cast_one, one_mul,
      Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨hu, hz⟩ => ⟨hzero1 u hu, hzero1 z hz⟩, by
      rintro ⟨rfl, rfl⟩
      simp [show toVecℤ (0 : Fin 1 → ℤ) = 0 from PiLp.ext fun _ => Int.cast_zero]⟩
  refine ⟨hzero1, hsol0, ?_⟩
  simp only [bddBallBadMass, hS, Finset.sum_singleton, hnot1, ↓reduceIte]
  exact div_self (sq_pos_of_pos (mul_pos (ProbabilityTheory.gaussianWeight_pos _ _)
    (ProbabilityTheory.gaussianWeight_pos _ _))).ne'

/-- Boundary witnesses for `bddBallBadMass` (empty ball `Ru = -1`, dimension `n = 0`, and singleton
1-D ball `Ru = d = 0` achieving both `0` and `1`), `qftDualDecodeCoordsBits_scaledDual_eq_repr`
at `n = 0`, and `repr_intLatticeBasis_qftPrimalDecode` on the skewed negative-determinant 2-D
matrix `B = !![1, 2; 3, 0]` (`det = -6`). -/
private example :
    bddBallBadMass !![(1 : ℤ)] 1 4 1 1 (-1) 0 (fun _ => [1]) = 0 ∧
      bddBallBadMass (1 : Matrix (Fin 0) (Fin 0) ℤ) 1 1 1 1 0 0 (fun _ => []) = 0 ∧
      bddBallBadMass !![(1 : ℤ)] 1 4 1 1 0 0 (fun _ => [0]) = 0 ∧
      bddBallBadMass !![(1 : ℤ)] 1 4 1 1 0 0 (fun _ => [1]) = 1 ∧
      qftDualDecodeCoordsBits
        ⟨0, 1, scaledDualIntTable (RowTable.ofMatrix (1 : Matrix (Fin 0) (Fin 0) ℤ))⟩ [] = [] ∧
      (let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 0]
       have hB : B.det ≠ 0 := by decide
       List.ofFn (fun j => (intLatticeBasis B hB).repr
         (qftPrimalDecode B 4 (2 ^ 4) ![2, -2]) j) = [1, -2]) := by
  obtain ⟨hzero1, hsol0, hbm1⟩ := singletonBall1D_spec
  refine ⟨(bddBallBadMass_eq_zero_iff ..).mpr fun u _ hu _ => by linarith [norm_nonneg (toVecℤ u)],
    (bddBallBadMass_eq_zero_iff ..).mpr fun _ _ _ _ =>
      ⟨(mem_intLattice_iff _ _).mpr ⟨0, PiLp.ext fun i => i.elim0⟩, by
        have hv0 : ∀ v : EuclideanSpace ℝ (Fin 0), v = 0 := fun _ => PiLp.ext fun i => i.elim0
        simp [hv0]⟩,
    (bddBallBadMass_eq_zero_iff ..).mpr fun u z hu hz => by
      rwa [hzero1 u hu, hzero1 z (by simpa using hz)],
    hbm1,
    by
      have h0 : (1 : Matrix (Fin 0) (Fin 0) ℤ).det ≠ 0 := by decide
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, qftDualDecodeCoordsBits_scaledDual_eq_repr h0]
      simp,
    ?_⟩
  intro B hB
  have hadj : scaledDualBasis B = !![(0 : ℤ), -3; -2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scaledDualBasis, B, Matrix.adjugate_fin_two]
  have hv2 : (2 : ZMod 16).valMinAbs = 2 := by decide
  have hvm2 : (-2 : ZMod 16).valMinAbs = -2 := by decide
  simp only [repr_intLatticeBasis_qftPrimalDecode, List.ofFn_succ, List.ofFn_zero,
    Fin.succ_zero_eq_one]
  congr 1
  · norm_num [qftDualDecodeCoords, hadj, Fin.sum_univ_two, hv2, hvm2, round_eq_iff]
  · congr 1
    norm_num [qftDualDecodeCoords, hadj, Fin.sum_univ_two, hv2, hvm2, round_eq_iff]

/-- Exact recovery at `δ_bdd = 0` (`badMass = 0`) and sharpness of `0 ≤ ε_base` in
`closeTo_bind_regevQuantumStep_of_bdd_prob`: at `ε_base = -1`, `δ_bdd = 1 / 2`, and
`μ = PMF.uniformOfFintype Bool` on the singleton ball `Ru = d = 0`, all other hypotheses hold for
`ν false = PMF.pure false` and `ν true = (PMF.uniformOfFintype (Fin 4)).map (fun i => decide
(i = 0))` (mass `1 / 4` on `true`), yet `μ.bind ν` is not `0`-close to `PMF.pure false` (while
`ENNReal.ofReal (-1 + √2 * √(1 / 2)) = 0`). -/
private example :
    (∀ (ν : Bool → PMF Bool) (ν₀ : PMF Bool) (ε : ℝ), 0 ≤ ε →
      (∀ b, CloseTo (ν b) ν₀ (ENNReal.ofReal
        (ε + √2 * √(bddBallBadMass !![(1 : ℤ)] 1 4 1 1 0 0 (fun _ => [0]))))) →
      CloseTo ((PMF.uniformOfFintype Bool).bind ν) ν₀ (ENNReal.ofReal ε)) ∧
    (let μ := PMF.uniformOfFintype Bool
     let solve : Bool → List ℚ → List ℤ := fun b _ => if b then [1] else [0]
     let ν : Bool → PMF Bool := fun b =>
       if b then (PMF.uniformOfFintype (Fin 4)).map (fun i => decide (i = 0))
       else PMF.pure false
     (∀ b ∈ μ.support, CloseTo (ν b) (PMF.pure false)
       (ENNReal.ofReal (-1 + √2 * √(bddBallBadMass !![(1 : ℤ)] 1 4 1 1 0 0 (solve b))))) ∧
     (∀ u z : Fin 1 → ℤ, ‖toVecℤ u‖ ≤ 0 → ‖toVecℤ z‖ ≤ ((1 : ℕ) : ℝ) * 0 →
       (μ.toOuterMeasure {b | ¬ BDD.IsSolution (intLattice !![(1 : ℤ)]) 0
         (qftGridTarget 1 4 (affineLatticeShift !![(1 : ℤ)] 1 4 u z))
         (toVecℤ fun i : Fin 1 =>
           (solve b (qftGridTargetList 1 4
             (affineLatticeShift !![(1 : ℤ)] 1 4 u z))).getD i.val 0)}).toReal ≤ 1 / 2) ∧
     ¬ CloseTo (μ.bind ν) (PMF.pure false) (ENNReal.ofReal (-1 + √2 * √(1 / 2 : ℝ)))) := by
  obtain ⟨hzero1, hsol0, hbm1⟩ := singletonBall1D_spec
  constructor
  · intro ν ν₀ ε hε hstep
    have h := closeTo_bind_regevQuantumStep_of_bdd_prob (PMF.uniformOfFintype Bool)
      (B₀ := !![(1 : ℤ)]) (M := 1) (Q := 4) (T := 1) (s := 1) (Ru := 0) (d := 0) (δ_bdd := 0)
      (solve := fun _ _ => [0]) hε (fun b _ => hstep b) fun u z hu hz => by
        rw [hzero1 u hu, hzero1 z (by simpa using hz),
          show {a : Bool | ¬ BDD.IsSolution (intLattice !![(1 : ℤ)]) 0
            (qftGridTarget 1 4 (affineLatticeShift !![(1 : ℤ)] 1 4 0 0))
            (toVecℤ fun i : Fin 1 => ([0] : List ℤ).getD i.val 0)} = ∅ from
            Set.eq_empty_iff_forall_notMem.mpr fun _ h => h hsol0,
          PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, ENNReal.toReal_zero]
    simpa only [Real.sqrt_zero, mul_zero, add_zero] using h
  · intro μ solve ν
    have hνt : ((PMF.uniformOfFintype (Fin 4)).map fun i : Fin 4 => decide (i = 0)) true =
        1 / 4 := by
      rw [PMF.map_apply, tsum_fintype]
      norm_num [Fin.sum_univ_four, PMF.uniformOfFintype_apply]
    refine ⟨fun b _ => ?_, fun u z hu hz => ?_, fun hcl => ?_⟩
    · cases b
      · exact (CloseTo.refl _).mono bot_le
      · change CloseTo ((PMF.uniformOfFintype (Fin 4)).map fun i : Fin 4 => decide (i = 0))
          (PMF.pure false)
          (ENNReal.ofReal (-1 + √2 * √(bddBallBadMass !![(1 : ℤ)] 1 4 1 1 0 0 (fun _ => [1]))))
        rw [hbm1, Real.sqrt_one, mul_one, closeTo_pure_iff,
          show ({false}ᶜ : Set Bool) = {true} by
            ext x
            cases x <;> simp,
          PMF.toOuterMeasure_apply_singleton, hνt,
          show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
        exact ENNReal.ofReal_le_ofReal (by
          nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2])
    · rw [hzero1 u hu, hzero1 z (by simpa using hz)]
      refine (PMF.toOuterMeasure_toReal_mono μ (t := {true}) fun b hb => ?_).trans ?_
      · cases b
        · exact absurd hsol0 hb
        · rfl
      · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
        norm_num
    · have hrhs : -1 + √2 * √(1 / 2 : ℝ) = 0 := by
        rw [← Real.sqrt_mul zero_le_two]
        norm_num
      have ht := hcl {true}
      rw [hrhs, ENNReal.ofReal_zero, add_zero, PMF.toOuterMeasure_apply_singleton,
        PMF.toOuterMeasure_apply_singleton, PMF.pure_apply_of_ne false true (by decide),
        PMF.bind_apply, tsum_fintype, Fintype.sum_bool] at ht
      simp only [μ, ν, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte,
        Bool.false_eq_true, hνt, PMF.pure_apply_of_ne false true (by decide), mul_zero,
        add_zero] at ht
      norm_num at ht

private theorem id1_props :
    ‖matR !![(1 : ℤ)]‖ ≤ 1 ∧ ‖(matR !![(1 : ℤ)])⁻¹‖ ≤ 1 ∧
      (1 : ℝ) ≤ minimum (intLattice !![(1 : ℤ)]) := by
  have h1 : matR !![(1 : ℤ)] = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [matR]
  have hn1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 :=
    (Matrix.l2_opNorm_le_frobenius_norm 1).trans (by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sqrt_le_left zero_le_one]
      norm_num [Fin.sum_univ_one])
  have hne : intLattice !![(1 : ℤ)] ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨toVecℤ ![1], (mem_intLattice_iff _ _).mpr ⟨![1], PiLp.ext fun i => by
        fin_cases i
        simp⟩,
      fun h0 => by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0
        norm_num at this⟩
  refine ⟨h1 ▸ hn1, by simpa only [h1, inv_one] using hn1,
    (le_minimum_iff hne).mpr fun v hv hv0 => ?_⟩
  obtain ⟨c, rfl⟩ := (mem_intLattice_iff _ v).mp hv
  have hBc : (!![(1 : ℤ)] *ᵥ c) 0 = c 0 := by simp [Matrix.mulVec, dotProduct]
  have hc0 : c 0 ≠ 0 := fun h => hv0 (PiLp.ext fun i => by
    fin_cases i
    simp [hBc, h])
  have hle : |((!![(1 : ℤ)] *ᵥ c) 0 : ℝ)| ≤ ‖toVecℤ (!![(1 : ℤ)] *ᵥ c)‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toVecℤ (!![(1 : ℤ)] *ᵥ c)) 0
  rw [hBc] at hle
  exact (by exact_mod_cast Int.one_le_abs hc0 : (1 : ℝ) ≤ |(c 0 : ℝ)|).trans hle

private def skipOneSolver (k : ℕ) (tgt : List ℚ) : List ℤ :=
  let r := round (tgt.getD 0 0)
  if r = (k : ℤ) then [r + 1] else [r]

private theorem skipOneSolver_spec {M t : ℕ} (hM : 0 < M) {Ru d : ℝ} (hd : 2 * d < 1)
    (hnw : 2 * (M : ℝ) * (‖matR !![(1 : ℤ)]‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ))
    (k : ℕ) {u z : Fin 1 → ℤ} (hu : ‖toVecℤ u‖ ≤ Ru) (hz : ‖toVecℤ z‖ ≤ (M : ℝ) * d) :
    BDD.IsSolution (intLattice !![(1 : ℤ)]) d
      (qftGridTarget M (2 ^ t) (affineLatticeShift !![(1 : ℤ)] M (2 ^ t) u z))
      (toVecℤ fun i : Fin 1 =>
        (skipOneSolver k (qftGridTargetList M (2 ^ t)
          (affineLatticeShift !![(1 : ℤ)] M (2 ^ t) u z))).getD i.val 0) ↔
      u 0 ≠ (k : ℤ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨hval, hsol⟩ := bdd_isSolution_affineLatticeShift !![(1 : ℤ)] hM hnw hu hz
  set y := affineLatticeShift !![(1 : ℤ)] M (2 ^ t) u z
  have hz0 : |(z 0 : ℝ)| ≤ (M : ℝ) * d :=
    le_trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toVecℤ z) 0) hz
  have hq : (((qftGridTargetList M (2 ^ t) y).getD 0 0 : ℚ) : ℝ) - (u 0 : ℝ) =
      (z 0 : ℝ) / (M : ℝ) := by
    have hy0 : (y 0).valMinAbs = (M : ℤ) * u 0 + z 0 := by
      simpa [Matrix.mulVec, dotProduct] using hval 0
    simp only [qftGridTargetList, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      Nat.zero_lt_one, ↓reduceDIte, Option.getD_some, Fin.zero_eta, hy0]
    push_cast
    field_simp [hMR.ne']
    ring
  have hrnd : round ((qftGridTargetList M (2 ^ t) y).getD 0 0) = u 0 := by
    rw [← Int.map_round (Rat.castHom ℝ) Rat.cast_strictMono, Rat.coe_castHom, round_eq_iff,
      Set.mem_Ico]
    have habs : |(z 0 : ℝ) / (M : ℝ)| < 1 / 2 := by
      rw [abs_div, abs_of_pos hMR, div_lt_iff₀ hMR]
      nlinarith
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hq ▸ habs)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨-, -, hmin1⟩ := id1_props
  have hmin : 2 * d < minimum (intLattice !![(1 : ℤ)]) := hd.trans_le hmin1
  simp only [skipOneSolver, hrnd]
  by_cases huk : u 0 = (k : ℤ)
  · simp only [huk, ↓reduceIte, ne_eq, not_true_eq_false, iff_false]
    intro hbad
    have heq := (eq_of_bdd_isSolution_affineLatticeShift (by decide) hM hmin hnw hu hz hbad).1
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) heq
    simp only [Fin.val_zero, List.getD_cons_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one, one_mul, huk] at h0
    cast_linarith
  · simp only [huk, ↓reduceIte, ne_eq, not_false_eq_true, iff_true]
    have hvec : (toVecℤ fun i : Fin 1 => ([u 0] : List ℤ).getD i.val 0) =
        toVecℤ (!![(1 : ℤ)] *ᵥ u) := PiLp.ext fun i => by
      fin_cases i
      simp [Matrix.mulVec, dotProduct]
    rwa [hvec]

private theorem skipOneSolver_failProb_le {M t : ℕ} (hM : 0 < M) {Ru d : ℝ} (hd : 2 * d < 1)
    (hnw : 2 * (M : ℝ) * (‖matR !![(1 : ℤ)]‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ))
    (u z : Fin 1 → ℤ) (hu : ‖toVecℤ u‖ ≤ Ru) (hz : ‖toVecℤ z‖ ≤ (M : ℝ) * d) :
    ((PMF.uniformOfFintype (Fin 100)).toOuterMeasure
      {k : Fin 100 | ¬ BDD.IsSolution (intLattice !![(1 : ℤ)]) d
        (qftGridTarget M (2 ^ t) (affineLatticeShift !![(1 : ℤ)] M (2 ^ t) u z))
        (toVecℤ fun i : Fin 1 =>
          (skipOneSolver k.val (qftGridTargetList M (2 ^ t)
            (affineLatticeShift !![(1 : ℤ)] M (2 ^ t) u z))).getD i.val 0)}).toReal ≤ 1 / 100 := by
  classical
  by_cases hex : ∃ k₀ : Fin 100, u 0 = (k₀.val : ℤ)
  · obtain ⟨k₀, hk₀⟩ := hex
    refine (PMF.toOuterMeasure_toReal_mono _ (t := {k₀}) fun k hk => ?_).trans ?_
    · have hkeq : u 0 = (k.val : ℤ) :=
        not_not.mp (mt (skipOneSolver_spec hM hd hnw k.val hu hz).mpr hk)
      exact Fin.ext (Int.ofNat.inj (hkeq.symm.trans hk₀))
    · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
      norm_num
  · have hemp : {k : Fin 100 | ¬ BDD.IsSolution (intLattice !![(1 : ℤ)]) d
        (qftGridTarget M (2 ^ t) (affineLatticeShift !![(1 : ℤ)] M (2 ^ t) u z))
        (toVecℤ fun i : Fin 1 =>
          (skipOneSolver k.val (qftGridTargetList M (2 ^ t)
            (affineLatticeShift !![(1 : ℤ)] M (2 ^ t) u z))).getD i.val 0)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun k hk =>
        hex ⟨k, not_not.mp (mt (skipOneSolver_spec hM hd hnw k.val hu hz).mpr hk)⟩
    rw [hemp, PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, ENNReal.toReal_zero]
    norm_num

private theorem id1_expBound_lt_tenth :
    2 * qftTruncationExpBound !![(1 : ℤ)] 64 (2 ^ 21) 2000 (1 / 8) 4000 (1 / 4) +
      qftDualSamplingExpBound !![(1 : ℤ)] 64 (2 ^ 21) 2000 (1 / 8) 16 (1 / 1000) < 1 / 10 := by
  obtain ⟨hB, hinv, -⟩ := id1_props
  obtain ⟨htr, hds⟩ := qftExpBounds_le_of_margin !![(1 : ℤ)] (M := 64) (Q := 2 ^ 21) (T := 2000)
    (s := 1 / 8) (Ru := 4000) (d := 1 / 4) (R := 16) (δ := 1 / 1000) (bMax := 1) (invMax := 1)
    le_rfl hB hinv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [max_eq_right])
  have hsq : √((4 * (2 : ℝ) ^ 1 + 4 * (4 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 18) < 1 / 80 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private theorem computableInPolyTime_skipOneSolver :
    ComputableInPolyTime
      (fun p : (AffineShiftInstance × ℕ) × List ℚ => skipOneSolver p.1.2 p.2)
      (encBDDTargetQuery (encProd encAffineShiftInstance encUnary)) (encList encIntBin) := by
  let e := encProd (encProd encAffineShiftInstance encUnary) (encList encRat)
  have hr : ComputableInPolyTime
      (fun p : (AffineShiftInstance × ℕ) × List ℚ => round (p.2.getD 0 0)) e encIntBin := by
    polytime [e]
  have hk : ComputableInPolyTime
      (fun p : (AffineShiftInstance × ℕ) × List ℚ => (p.1.2 : ℤ)) e encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp (by polytime [e])
  have hr1 : ComputableInPolyTime
      (fun p : (AffineShiftInstance × ℕ) × List ℚ => round (p.2.getD 0 0) + 1) e encIntBin :=
    ComputableInPolyTime.intBin_add' hr (.const 1)
  have hsel : ComputableInPolyTime
      (fun q : (ℤ × ℤ) × ℤ => if q.1.1 = q.1.2 then [q.2] else [q.1.1])
      (encProd (encProd encIntBin encIntBin) encIntBin) (encList encIntBin) := by
    polytime
  exact hsel.comp ((hr.prod hk).prod hr1)

/-- Strictly interior failure mass (`0 < bddBallBadMass < 1`) for every `k : Fin 100` (so no `k`
satisfies the deterministic all-ball premise of `RegevQuantumStep.lean`, and failures are correlated
across all `z` in `[-16, 16]`), plus exact `bddBallBadMass = 0` at `k = 5000` (outside
`Ru = 4000`). -/
private example :
    (∀ k : Fin 100,
      0 < bddBallBadMass !![(1 : ℤ)] 64 (2 ^ 21) 2000 (1 / 8) 4000 (1 / 4)
          (skipOneSolver k.val) ∧
        bddBallBadMass !![(1 : ℤ)] 64 (2 ^ 21) 2000 (1 / 8) 4000 (1 / 4)
          (skipOneSolver k.val) < 1) ∧
    bddBallBadMass !![(1 : ℤ)] 64 (2 ^ 21) 2000 (1 / 8) 4000 (1 / 4) (skipOneSolver 5000) = 0 := by
  obtain ⟨hnormB, -, -⟩ := id1_props
  have hnw : 2 * ((64 : ℕ) : ℝ) * (‖matR !![(1 : ℤ)]‖ * 4000 + 1 / 4) < ((2 ^ 21 : ℕ) : ℝ) := by
    cast_linarith
  have hmem1 (m : ℤ) (hm : |(m : ℝ)| ≤ 4000) :
      ‖toVecℤ (![m] : Fin 1 → ℤ)‖ ≤ 4000 ∧
        ‖toVecℤ (![(0 : ℤ)] : Fin 1 → ℤ)‖ ≤ ((64 : ℕ) : ℝ) * (1 / 4) := by
    refine ⟨?_, ?_⟩ <;> rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    · simpa [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] using hm
    · norm_num
  refine ⟨fun k => ?_, (bddBallBadMass_eq_zero_iff ..).mpr fun u z hu hz => ?_⟩
  · classical
    have hk_le : |((k.val : ℤ) : ℝ)| ≤ 4000 := by
      have hk : k.val < 100 := k.isLt
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (by omega : k.val ≤ 4000)
    obtain ⟨huk, hzk⟩ := hmem1 k.val hk_le
    obtain ⟨hu100, hz100⟩ := hmem1 100 (by norm_num)
    refine ⟨lt_of_le_of_ne (bddBallBadMass_nonneg ..) (Ne.symm fun h0 => ?_), ?_⟩
    · exact (skipOneSolver_spec (by norm_num) (by norm_num) hnw k.val huk hzk).mp
        ((bddBallBadMass_eq_zero_iff ..).mp h0 ![k.val] ![0] huk hzk) rfl
    · let hfin := finite_truncatedGaussianBall (n := 1) 64 4000 (1 / 4)
      have hp100 : (![(100 : ℤ)], ![(0 : ℤ)]) ∈ hfin.toFinset :=
        hfin.mem_toFinset.mpr ⟨hu100, hz100⟩
      have hne100 : (![(100 : ℤ)] : Fin 1 → ℤ) 0 ≠ (k.val : ℤ) := by
        have hk : k.val < 100 := k.isLt
        simp only [Matrix.cons_val_zero]
        omega
      have hsol100 := (skipOneSolver_spec (by norm_num) (by norm_num) hnw k.val hu100 hz100).mpr
        hne100
      have hden : 0 < ∑ p ∈ hfin.toFinset, ballAmp 64 2000 (1 / 8) p ^ 2 :=
        Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨_, hp100, sq_pos_of_pos (ballAmp_pos _ _ _ _)⟩
      refine (div_lt_one hden).mpr (Finset.sum_lt_sum (fun _ _ => by
        split_ifs <;> simp [ballAmp, sq_nonneg]) ⟨_, hp100, ?_⟩)
      simpa only [hsol100, ↓reduceIte] using
        sq_pos_of_pos (ballAmp_pos 64 2000 (1 / 8) (![100], ![0]))
  · refine (skipOneSolver_spec (by norm_num) (by norm_num) hnw 5000 hu hz).mpr fun heq => ?_
    have h0 : |(u 0 : ℝ)| ≤ 4000 :=
      le_trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toVecℤ u) 0) hu
    rw [heq] at h0
    norm_num at h0

private theorem neg3_witness_params :
    scaledDualBasis !![(-3 : ℤ)] = !![(1 : ℤ)] ∧
      |((!![(-3 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ).det : ℝ)| / (√2 * (12 * √2)) = 1 / 8 ∧
      2 * ((64 : ℕ) : ℝ) * (‖matR !![(1 : ℤ)]‖ * 4000 + 1 / 4) < ((2 ^ 21 : ℕ) : ℝ) ∧
      (16 : ℝ) + ‖(matR !![(1 : ℤ)])⁻¹‖ * (1 / 1000) < ((64 : ℕ) : ℝ) / 2 ∧
      √2 * √(1 / 100 : ℝ) ≤ 1 / 5 := by
  obtain ⟨hnormB, hnormInv, -⟩ := id1_props
  refine ⟨(congrArg Matrix.transpose (Matrix.adjugate_fin_one _)).trans (by decide), ?_,
    by cast_linarith, by cast_linarith, ?_⟩
  · rw [show |((!![(-3 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ).det : ℝ)| = 3 by norm_num,
      show √2 * (12 * √2) = 24 by nlinarith only [Real.sq_sqrt zero_le_two]]
    norm_num
  · rw [← Real.sqrt_mul zero_le_two, Real.sqrt_le_left (by norm_num)]
    norm_num

/-- Concrete 1-D negative-determinant (`B = !![-3]`, `scaledDualBasis B = !![1]`) nontrivial
compiled-core witness: averaging the native `GateCode`-compiled partial-failure core (`invEps = 20`,
`ε_comp = 1 / 20`) on the exact `embedRealEncode (productGaussianInputState ...)` over
`k ~ PMF.uniformOfFintype (Fin 100)` (`δ_bdd = 1 / 100`, with `0 < bddBallBadMass < 1` for every
`k` by the preceding witness) achieves `CloseTo` distance `≤ 7 / 20 < 1` in `intLatticeBasis B`
coordinates. -/
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-3]
    have hB : B.det ≠ 0 := by decide
    ∃ (w₀ w : Fin 100 → ℕ) (G : Fin 100 → List GateCode) (hw : ∀ k, w₀ k + 1 ≤ w k),
      (∀ k, ∀ g ∈ G k, g.WellFormed (w k)) ∧
      CloseTo
        ((PMF.uniformOfFintype (Fin 100)).bind fun k =>
          measureOut
            ((Circuit.ofCodes (w k) (G k)).eval
              (embedRealEncode (hw k)
                (productGaussianInputState 1 21 (w₀ k) 2000 (((64 : ℕ) : ℝ) * (1 / 8)))))
            (by rw [Circuit.norm_eval, norm_embedRealEncode, norm_productGaussianInputState])
            (fun y => qftDualDecodeCoordsBits
              ⟨21, ((64 : ℕ) : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩ (List.ofFn y)))
        ((discreteGaussian (intLattice B) (12 * √2) (by positivity) 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
        (ENNReal.ofReal (7 / 20)) := by
  intro B hB
  obtain ⟨-, -, hmin⟩ := id1_props
  obtain ⟨hadj, hs₀, hnw, hM, hsq⟩ := neg3_witness_params
  obtain ⟨wC, C, -, -, hle, hWF, hsem⟩ := exists_regevQuantumStepCoreCodes_partial
    (enc := encProd encAffineShiftInstance encUnary) (inst := Prod.fst)
    (by polytime) computableInPolyTime_skipOneSolver
  let dual₀ : AffineShiftInstance := ⟨21, ((64 : ℕ) : ℤ), RowTable.ofMatrix !![(1 : ℤ)]⟩
  let w₀ (k : Fin 100) := wC (dual₀, k.val)
  let w (k : Fin 100) :=
    dyadicCompileWidth (w₀ k) (dyadicCompilePrec 20 (C (dual₀, k.val)).length)
  let G (k : Fin 100) := compileDyadicCodesInvEps (w₀ k) 20 (C (dual₀, k.val))
  refine ⟨w₀, w, G, fun _ => le_dyadicCompileWidth _ _,
    fun k => wellFormed_compileDyadicCodesInvEps (hWF (dual₀, k.val)) le_rfl, ?_⟩
  refine CloseTo.mono ?_ (ENNReal.ofReal_le_ofReal
    (show (1 / 20 : ℝ) + 1 / 10 + √2 * √(1 / 100 : ℝ) ≤ 7 / 20 by linarith))
  refine closeTo_bind_regevQuantumStep_of_bdd_prob (PMF.uniformOfFintype (Fin 100))
    (B₀ := !![(1 : ℤ)]) (M := 64) (Q := 2 ^ 21) (T := 2000) (s := 1 / 8) (Ru := 4000)
    (d := 1 / 4) (ε_base := 1 / 20 + 1 / 10) (δ_bdd := 1 / 100)
    (solve := fun k => skipOneSolver k.val) (by norm_num)
    (fun k _ => by
      have hnt : 1 * 21 ≤ w₀ k := by
        have := hle (dual₀, k.val)
        dsimp only [w₀, dual₀, RowTable.numCols_ofMatrix, RowTable.numRows_ofMatrix] at this ⊢
        omega
      let ψ₀ := productGaussianInputState 1 21 (w₀ k) 2000 (((64 : ℕ) : ℝ) * (1 / 8))
      have hψ₀ : ‖ψ₀‖ = 1 := norm_productGaussianInputState 1 21 (w₀ k) 2000 _
      have hdual_eq : dual₀ = ⟨21, ((64 : ℕ) : ℤ), RowTable.ofMatrix (scaledDualBasis B)⟩ := by
        simp only [dual₀, B, hadj]
      have hd_lt : 2 * (1 / 4 : ℝ) < minimum (intLattice (scaledDualBasis B)) := by
        dsimp only [B]
        rw [hadj]
        linarith
      have hc := hsem (dual₀, k.val) hdual_eq (det_scaledDualBasis_ne_zero hB) (T := 2000)
        (s := 1 / 8) (Ru := 4000) (d := 1 / 4) (R := 16) (δ := 1 / 1000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hd_lt (by simpa only [B, hadj] using hnw) (by norm_num)
        (by norm_num) (by norm_num) (by simpa only [B, hadj] using hM) (w₀ k) le_rfl hψ₀
      simp only [ψ₀, sub_self, norm_zero, zero_add] at hc
      have hφ : ‖(Circuit.ofDyadicCodes (w₀ k) (C (dual₀, k.val))).eval ψ₀‖ = 1 :=
        (Circuit.norm_eval _ _).trans hψ₀
      set ε_s : ℝ := 1 / 10 + √2 * √(bddBallBadMass !![(1 : ℤ)] 64 (2 ^ 21) 2000 (1 / 8)
        4000 (1 / 4) (skipOneSolver k.val))
      have hpr := closeTo_primalCoords_of_dual (M := 64) (t := 21) hB
        (by positivity : 0 < 12 * √2) hφ (ε := ENNReal.ofReal ε_s) (by
          dsimp only [B]
          simp only [hs₀]
          refine hc.mono (ENNReal.ofReal_le_ofReal ?_)
          dsimp only [B, ε_s]
          rw [hadj]
          exact add_le_add id1_expBound_lt_tenth.le le_rfl)
      have hcomp := closeTo_compiled_primalCoords B hnt (hWF (dual₀, k.val)) (le_rfl : w k ≤ w k)
        hψ₀ (ε_comp := 1 / 20) (by norm_num) (by positivity) hpr
      dsimp only [G]
      rwa [show (1 / 20 : ℝ) + ε_s = 1 / 20 + 1 / 10 + √2 * √(bddBallBadMass !![(1 : ℤ)] 64
        (2 ^ 21) 2000 (1 / 8) 4000 (1 / 4) (skipOneSolver k.val)) from (add_assoc _ _ _).symm]
        at hcomp)
    (skipOneSolver_failProb_le (by norm_num) (by norm_num) hnw)

/-- Joint-satisfiability witness for `exists_regevQuantumStepCompiledPrimal_of_prep_prob` on
`B = !![-3]` with `skipOneSolver` (`δ_bdd = 1 / 100`), `invEps = 20` (`ε_comp = 1 / 20`), and empty
`prep = []` at `ε_prep = 2`
(giving total bound `2 + 7 / 20`, vacuous solely because Gaussian state preparation is external to
this module; see the preceding witness for the nontrivial `7 / 20 < 1` compiled-core bound on the
exact `productGaussianInputState`). -/
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-3]
    have hB : B.det ≠ 0 := by decide
    let inst₀ : AffineShiftInstance := ⟨21, ((64 : ℕ) : ℤ), RowTable.ofMatrix B⟩
    let μ : PMF (AffineShiftInstance × ℕ) :=
      (PMF.uniformOfFintype (Fin 100)).map fun k => (inst₀, k.val)
    ∃ (w : AffineShiftInstance × ℕ → ℕ) (G : AffineShiftInstance × ℕ → List GateCode),
      ComputableInPolyTime w (encProd encAffineShiftInstance encUnary) encUnary ∧
      ComputableInPolyTime G (encProd encAffineShiftInstance encUnary) (encList encGateCode) ∧
      (∀ a, ∀ g ∈ G a, g.WellFormed (w a)) ∧
      CloseTo
        (μ.bind fun a =>
          measureOut ((Circuit.ofCodes (w a) (G a)).run (inputState (w a) []))
            (Circuit.norm_run _ _)
            (fun y => qftDualDecodeCoordsBits
              ⟨21, ((64 : ℕ) : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩ (List.ofFn y)))
        ((discreteGaussian (intLattice B) (12 * √2) (by positivity) 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
        (ENNReal.ofReal (2 + 7 / 20)) := by
  intro B hB inst₀ μ
  obtain ⟨w, G, hw, hG, -, hWF, hsem⟩ := exists_regevQuantumStepCompiledPrimal_of_prep_prob
    (enc := encProd encAffineShiftInstance encUnary) (inst := Prod.fst)
    (wPrep := fun _ => 42) (prep := fun _ => []) (invEps := fun _ => 20)
    (by polytime) computableInPolyTime_skipOneSolver (by polytime) (by polytime)
    (fun _ _ h => by simp at h) (by polytime)
  obtain ⟨-, -, hmin⟩ := id1_props
  obtain ⟨hadj, hs₀, hnw, hM, hsq⟩ := neg3_witness_params
  refine ⟨w, G, hw, hG, hWF, ?_⟩
  have hc := hsem μ (n := 1) (t := 21) (M := 64) (B := B) hB (T := 2000) (s' := 12 * √2)
    (Ru := 4000) (d := 1 / 4) (R := 16) (δ := 1 / 1000) (ε_prep := 2) (ε_comp := 1 / 20)
    (δ_bdd := 1 / 100) (by norm_num) (by positivity) (by norm_num) (by norm_num)
    (by
      dsimp only [B]
      rw [hadj]
      linarith) (by simpa only [B, hadj] using hnw) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [B, hadj] using hM)
    (fun a ha => by
      obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
      refine ⟨rfl, by norm_num, (norm_sub_le _ _).trans ?_, by norm_num⟩
      rw [Circuit.norm_run, norm_productGaussianInputState]
      norm_num)
    (fun u z hu hz => by
      dsimp only [B]
      rw [hadj, PMF.toOuterMeasure_map_apply]
      exact skipOneSolver_failProb_le (by norm_num) (by norm_num) hnw u z hu hz)
    w (fun _ _ => le_rfl)
  simp only [B, hadj, hs₀] at hc
  exact hc.mono (ENNReal.ofReal_le_ofReal (by linarith [id1_expBound_lt_tenth]))

end Cslib.Crypto
