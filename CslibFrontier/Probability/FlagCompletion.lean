/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.FlagMetric
public import CslibFrontier.Probability.RandomInsertion
public import Mathlib.Topology.MetricSpace.Completion

/-!
# The flag completion is an insertion space

The metric completion of the space of finite flags (`Cslib.SubspaceExpr.FlagCompletion`) carries
the insertion `F ⊕ G = F + G`, extended from the grid combination of two flags by uniform
continuity, and the pairing recovered from norms by polarization,
`⟨F, G⟩ = (‖F ⊕ G‖² - ‖F‖² - ‖G‖²) / 2`. With the zero flag as base point it is an insertion space
(`Cslib.SubspaceExpr.FlagCompletion.insertionSpace`): insertion is `1`-Lipschitz in each argument,
inserting into the base point does nothing, and pairing with `Q` is `‖Q‖`-Lipschitz
[OpenAI2026HamiltonianPermanent, Proposition 9.3]. These are the properties of flags used by the
random insertion of [OpenAI2026HamiltonianPermanent, Section 10.3]
(`Cslib.InsertionSpace.expect_norm_insertionSum_sq_le`).

## Main definitions

* `Cslib.SubspaceExpr.FlagCompletion`, `Cslib.SubspaceExpr.FlagCompletion.insertionSpace`.

## Main results

* `FlagCompletion.ins_coe` and `FlagCompletion.pair_coe` recover the finite flag operations.
* `FlagCompletion.dist_coe_base_sq` identifies the squared distance to the base point.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Proposition 9.3][OpenAI2026HamiltonianPermanent]
-/

public section

open UniformSpace

namespace Cslib.SubspaceExpr

variable {K J : Type*} [Field K] (D : DimCalculus K J)

namespace FlagSpace

/-- Insertion of flags. -/
@[expose] noncomputable def ins (x y : FlagSpace K J D) : FlagSpace K J D := ⟨x.toFlag.ins y.toFlag⟩

/-- The zero flag. -/
@[expose] def zero : FlagSpace K J D := ⟨Flag.zeroFlag⟩

variable {D}

private theorem dist_ins_left_le (x y z : FlagSpace K J D) :
    dist (ins D x z) (ins D y z) ≤ dist x y :=
  Real.sqrt_le_sqrt (Flag.sqDist_ins_left_le x.toFlag y.toFlag z.toFlag)

private theorem dist_ins_right_le (x z w : FlagSpace K J D) :
    dist (ins D x z) (ins D x w) ≤ dist z w :=
  Real.sqrt_le_sqrt (Flag.sqDist_ins_right_le x.toFlag z.toFlag w.toFlag)

private theorem uniformContinuous₂_ins : UniformContinuous₂ (ins D) := by
  rw [UniformContinuous₂, Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε / 2, by positivity, fun {a b} h => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at h
  calc dist (ins D a.1 a.2) (ins D b.1 b.2)
      ≤ dist (ins D a.1 a.2) (ins D b.1 a.2) + dist (ins D b.1 a.2) (ins D b.1 b.2) :=
        dist_triangle _ _ _
    _ ≤ dist a.1 b.1 + dist a.2 b.2 := add_le_add (dist_ins_left_le _ _ _) (dist_ins_right_le _ _ _)
    _ < ε := by linarith

end FlagSpace

/-- The metric completion of the space of finite flags. -/
abbrev FlagCompletion := Completion (FlagSpace K J D)

namespace FlagCompletion

/-- Insertion, extended to the completion. -/
@[expose] noncomputable def ins : FlagCompletion D → FlagCompletion D → FlagCompletion D :=
  Completion.map₂ (FlagSpace.ins D)

/-- The base point: the zero flag. -/
@[expose] noncomputable def base : FlagCompletion D := ((FlagSpace.zero D : FlagSpace K J D) :
  Completion (FlagSpace K J D))

/-- The pairing, by polarization: `⟨x, y⟩ = (‖x ⊕ y‖² - ‖x‖² - ‖y‖²) / 2`. -/
@[expose] noncomputable def pair (x y : FlagCompletion D) : ℝ :=
  (dist (ins D x y) (base D) ^ 2 - dist x (base D) ^ 2 - dist y (base D) ^ 2) / 2

variable {D}

theorem ins_coe (x y : FlagSpace K J D) :
    ins D (x : FlagCompletion D) (y : FlagCompletion D) = ((FlagSpace.ins D x y : FlagSpace K J D) :
      FlagCompletion D) :=
  Completion.map₂_coe_coe x y _ FlagSpace.uniformContinuous₂_ins

@[local fun_prop]
private theorem continuous_ins :
    Continuous fun p : FlagCompletion D × FlagCompletion D => ins D p.1 p.2 :=
  (Completion.uniformContinuous_map₂ (FlagSpace.ins D)).continuous

@[local fun_prop]
theorem continuous_pair :
    Continuous fun p : FlagCompletion D × FlagCompletion D => pair D p.1 p.2 := by
  unfold pair
  fun_prop

theorem dist_coe_base_sq (x : FlagSpace K J D) :
    dist (x : FlagCompletion D) (base D) ^ 2 = x.toFlag.sqDist Flag.zeroFlag D := by
  rw [base, Completion.dist_eq, FlagSpace.dist_def, Real.sq_sqrt (Flag.sqDist_nonneg _ _)]
  rfl

theorem pair_coe (x y : FlagSpace K J D) :
    pair D (x : FlagCompletion D) (y : FlagCompletion D) = x.toFlag.pairing y.toFlag D := by
  rw [pair, ins_coe, dist_coe_base_sq, dist_coe_base_sq, dist_coe_base_sq]
  change ((x.toFlag.ins y.toFlag).sqDist Flag.zeroFlag D - _ - _) / 2 = _
  rw [Flag.sqDist_ins_zero]
  ring

private theorem base_ins (x : FlagCompletion D) : ins D (base D) x = x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a =>
    rw [base, ins_coe]
    refine eq_of_dist_eq_zero ?_
    rw [Completion.dist_eq, FlagSpace.dist_def]
    change √((Flag.zeroFlag.ins a.toFlag).sqDist a.toFlag D) = 0
    rw [Flag.sqDist_zeroFlag_ins, Real.sqrt_zero]

private theorem extend_nonexpansive (f : FlagCompletion D → FlagCompletion D → FlagCompletion D)
    (hf : Continuous fun p : FlagCompletion D × FlagCompletion D => f p.1 p.2)
    (h : ∀ a b c : FlagSpace K J D, dist (f a c) (f b c) ≤ dist a b)
    (x y z : FlagCompletion D) : dist (f x z) (f y z) ≤ dist x y := by
  induction x, y, z using Completion.induction_on₃ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b c => exact (h a b c).trans_eq (Completion.dist_eq a b).symm

private theorem abs_pair_sub_le (x y z : FlagCompletion D) :
    |pair D x z - pair D y z| ≤ dist z (base D) * dist x y := by
  induction x, y, z using Completion.induction_on₃ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b c =>
    rw [pair_coe, pair_coe, Completion.dist_eq, base, Completion.dist_eq, FlagSpace.dist_def,
      FlagSpace.dist_def]
    exact Flag.abs_pairing_sub_le a.toFlag b.toFlag c.toFlag

variable (D) in
/-- **The flag completion is an insertion space** [OpenAI2026HamiltonianPermanent,
Proposition 9.3]. -/
@[expose] noncomputable def insertionSpace : InsertionSpace (FlagCompletion D) where
  base := base D
  ins := ins D
  pair := pair D
  base_ins := by exact base_ins
  dist_ins_left := by
    refine extend_nonexpansive _ continuous_ins fun a b c => ?_
    rw [ins_coe, ins_coe, Completion.dist_eq]
    exact FlagSpace.dist_ins_left_le a b c
  dist_ins_right := by
    refine extend_nonexpansive (fun a b => ins D b a) (by fun_prop) fun a b c => ?_
    rw [ins_coe, ins_coe, Completion.dist_eq]
    exact FlagSpace.dist_ins_right_le c a b
  dist_ins_base_sq x y := by
    unfold pair
    ring
  abs_pair_sub_le := by exact abs_pair_sub_le

end FlagCompletion

end Cslib.SubspaceExpr
