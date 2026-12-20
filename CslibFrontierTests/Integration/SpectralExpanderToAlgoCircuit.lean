/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.CommunityDetection.Spectral
import CslibFrontier.Computability.Circuit.Boolean.Gates
import CslibFrontier.Computability.Circuit.Boolean.NonlinearCost
import CslibFrontier.Foundations.Combinatorics.Expander.Chernoff
import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
import CslibFrontier.Probability.Fooling
import CslibFrontier.Probability.SmallBias.Powering
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cross-area stress test: Expanders → Spectral community recovery & Circuit Fourier norms

Exercises explicit Cheeger edge expansion and lazy-walk Chernoff concentration on
`shearTranslation`, exact spectral community recovery on a `RotationMap`-derived simple graph, and
small-bias fooling of fan-in-`≤ 2` Boolean circuits bounded by `Boolean.nonlinearCost` instantiated
on a strictly stretching (`10 → 11` bits) non-uniform powering generator and a concrete 2-gate NAND
circuit.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Integration.SpectralExpanderToAlgoCircuit

open Cslib Cslib.Algorithms.CommunityDetection Cslib.BitString Cslib.Circuits
open Cslib.Probability Cslib.Probability.StochasticBlockModel Cslib.RotationMap Finset
open scoped unitInterval

theorem shearTranslation_edgeExpansion_and_chernoff (n : ℕ) (hn : 2 ≤ n)
    (B : Finset (ZMod n × ZMod n)) {δ : ℝ} (hδ : 0 < δ) (t : ℕ) :
    have : NeZero n := ⟨by omega⟩
    (1 / 1024 : ℝ) ≤ (shearTranslation n).edgeExpansion ∧
      (dens {p : (ZMod n × ZMod n) × (Fin t → (Fin 4 × Bool) ⊕ (Fin 4 × Bool)) |
        δ < |((shearTranslation n).lazy.visitCount B p : ℝ) / (t + 1) - dens B|} : ℝ) ≤
        2 * Real.exp (-(1 / 8192 : ℝ) * δ ^ 2 * (t + 1) / 36) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hcheeg := (shearTranslation n).card_mul_one_sub_secondEigenvalue_div_two_le_edgeExpansion
  have hgap := secondEigenvalue_shearTranslation_le n
  have hcard : (Fintype.card (Fin 4 × Bool) : ℝ) = 8 := by norm_num
  rw [hcard] at hcheeg
  have hlazy := spectralExpansion_lazy_shearTranslation_le n
  have hch := (shearTranslation n).lazy.dens_filter_abs_visitCount_div_sub_dens_gt_le B hδ t
  refine ⟨by linarith, hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)⟩
  nlinarith [mul_nonneg (sq_nonneg δ) (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)]

theorem isSmallBias_fools_circuit_nonlinearCost {sig : Signature} {n m : ℕ}
    (c : Circuit sig n m) (interp : Interpretation sig Bool) (hArity : ∀ op, sig.Arity op ≤ 2)
    (j : Fin m) {X : PMF (BitString n)} {ε : ℝ} (hε : 0 ≤ ε) (hX : IsSmallBias ε X) :
    Fools X ((2 : ℝ) ^ c.program.cost (Boolean.nonlinearCost interp) * ε)
      (fun x => signVal (c.eval interp x j)) :=
  (hX.fools hε _).mono (mul_le_mul_of_nonneg_right
    (c.sum_abs_fourierCoeff_signVal_eval_le_two_pow_nonlinearCost interp hArity j) hε)

/-- Concrete `RotationMap.toSimpleGraph` → `recoverSpectral_eq_or_not_of_opNorm_le` check on
`Fin 4`. -/
example :
    let f : Fin 4 → Fin 4 := ![1, 0, 3, 2]
    let R : RotationMap (Fin 4) Unit :=
      RotationMap.ofInvolutive f (fun i => by fin_cases i <;> rfl)
    let g : Fin 4 → Bool := ![true, true, false, false]
    let p1 : I := ⟨1, zero_le_one, le_rfl⟩
    let q0 : I := ⟨0, le_rfl, zero_le_one⟩
    R.toSimpleGraph.IsRegularOfDegree 1 ∧
      (recoverSpectral p1 q0 R.toSimpleGraph = g ∨
        recoverSpectral p1 q0 R.toSimpleGraph = fun i => !g i) := by
  intro f R g p1 q0
  have hS : R.IsSimple :=
    ⟨fun v _ => by
      fin_cases v <;> simp only [R, f, RotationMap.neighbor, RotationMap.ofInvolutive] <;> decide,
      fun _ _ _ _ => rfl⟩
  have hadj (i j : Fin 4) : R.toSimpleGraph.Adj i j ↔ f i = j := by
    rw [hS.toSimpleGraph_adj_iff]
    simp only [R, RotationMap.neighbor, RotationMap.ofInvolutive, exists_const]
  have hM : shiftedCenteredAdjacency p1 q0 R.toSimpleGraph =
      gap p1 q0 • Matrix.vecMulVec (fun i => signVal (g i)) (fun i => signVal (g i)) := by
    ext i j
    simp only [shiftedCenteredAdjacency, centeredAdjacency, gap,
      Probability.StochasticBlockModel.midpoint, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      SimpleGraph.adjMatrix_apply, hadj]
    fin_cases i <;> fin_cases j <;> simp only [p1, q0, g, f, signVal] <;> norm_num
  have hrec := recoverSpectral_eq_or_not_of_opNorm_le p1 q0 R.toSimpleGraph g (by decide)
    (by norm_num [gap, p1, q0]) (r := 0) (by rw [hM, sub_self, map_zero, norm_zero]) (fun i => by
      rw [hM]
      fin_cases i <;>
        simp only [Fin.sum_univ_four, gap, p1, q0, g, Matrix.smul_apply, Matrix.vecMulVec_apply,
          signVal] <;> norm_num)
  exact ⟨by simpa only [Fintype.card_unit] using hS.isRegularOfDegree, hrec⟩

/-- Concrete non-uniform strictly stretching (`10 → 11` bits) powering small-bias generator fooling
the 2-gate NAND circuit (`nonlinearCost = 1`) via `isSmallBias_fools_circuit_nonlinearCost` with
explicit bound `5 / 8 < 1`. -/
example :
    ∃ g : BitString 10 → BitString 11,
      let c : Circuit Boolean.signature 11 1 := Boolean.nandCircuit.mapInputs ![0, 1]
      (PMF.uniformOfFintype (BitString 10)).map g ≠ PMF.uniformOfFintype (BitString 11) ∧
        c.program.cost (Boolean.nonlinearCost Boolean.interpretation) = 1 ∧
        Fools ((PMF.uniformOfFintype (BitString 10)).map g) (5 / 8)
          (fun x => signVal (c.eval Boolean.interpretation x 0)) := by
  obtain ⟨g, hg⟩ := exists_isSmallBias_uniformOfFintype_map 11 (m := 5) (by decide)
  refine ⟨g, ?_⟩
  intro c
  have hne : (PMF.uniformOfFintype (BitString 10)).map g ≠ PMF.uniformOfFintype (BitString 11) := by
    intro heq
    have hsurj : Function.Surjective g := fun y => by
      have hy : y ∈ ((PMF.uniformOfFintype (BitString 10)).map g).support := by
        rw [heq]
        simp
      rw [PMF.support_map] at hy
      obtain ⟨x, _, hx⟩ := hy
      exact ⟨x, hx⟩
    have hle := Fintype.card_le_of_surjective g hsurj
    simp only [BitString.card] at hle
    omega
  have hnot_aff : IsAffine (Boolean.interpretation .not) :=
    (isAffine_of_add fun _ _ => rfl).not
  have hand_nonaff : ¬ IsAffine (Boolean.interpretation .and) := fun h => by
    have h0 := h ![true, false] ![false, true] ![false, false]
    simp only [Boolean.interpretation] at h0
    revert h0
    decide
  have hcost : c.program.cost (Boolean.nonlinearCost Boolean.interpretation) = 1 := by
    simp only [c, Boolean.nandCircuit, Circuit.mapInputs_program, Circuit.comp, Circuit.oneGate,
      Program.mapInputs, Program.append, Program.cost, Program.foldl, Line.mapInputs,
      Line.mapWires, Boolean.nonlinearCost, hnot_aff, hand_nonaff, ↓reduceIte, zero_add, add_zero]
  have hfools := isSmallBias_fools_circuit_nonlinearCost c Boolean.interpretation
    (fun op => by cases op <;> simp) 0 (by positivity) hg
  rw [hcost] at hfools
  exact ⟨hne, hcost, hfools.mono (by norm_num)⟩

end CslibFrontierTests.Integration.SpectralExpanderToAlgoCircuit
