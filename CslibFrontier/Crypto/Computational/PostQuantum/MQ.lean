/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.PostQuantum.SyndromeDecoding
public import CslibFrontier.Foundations.LinearAlgebra.MultivariateQuadratic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Multivariate Quadratic (MQ) search and distinguishing games

This module defines the canonical search and key-distinguishing Multivariate Quadratic (MQ) games
directly on top of `Cslib.MultivariateQuadraticMap` over any finite field `F` (including
characteristic two, without symmetrization or division by two).

A uniform homogeneous MQ map `P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)` is sampled by
drawing coefficient matrices `A ← $ᵗ (Fin m → Matrix (Fin n) (Fin n) F)` and forming
`Cslib.MultivariateQuadraticMap.ofMatrices A` (`sampleUniformMQ`). Because matrix evaluation at any
fixed nonzero vector `o ≠ 0` is a surjective additive homomorphism onto `Fin m → F` in every
characteristic (`eval_sampleUniformMQ_apply_eq_uniform`), `P o` is exactly uniform on `Fin m → F`.

## Main definitions

* `Cslib.Crypto.PostQuantum.MQ.MQParams`: MQ parameter record `(vars, equations)`.
* `Cslib.Crypto.PostQuantum.MQ.MQInstance`: concrete MQ search instance `(map, target)` with
  `IsSolution`.
* `Cslib.Crypto.PostQuantum.MQ.sampleUniformMQ`: uniform homogeneous MQ map sampler via
  `Cslib.MultivariateQuadraticMap.ofMatrices`.
* `Cslib.Crypto.PostQuantum.MQ.mqSearchExperimentOf`,
  `Cslib.Crypto.PostQuantum.MQ.mqSearchGameOf`,
  `Cslib.Crypto.PostQuantum.MQ.mqSearchExperiment`,
  `Cslib.Crypto.PostQuantum.MQ.mqSearchGame`,
  `Cslib.Crypto.PostQuantum.MQ.mqDistinguishRealExperiment`,
  `Cslib.Crypto.PostQuantum.MQ.mqDistinguishRealGame`,
  `Cslib.Crypto.PostQuantum.MQ.mqDistinguishUniformExperiment`,
  `Cslib.Crypto.PostQuantum.MQ.mqDistinguishUniformGame`: search and distinguishing MQ games.
* `Cslib.Crypto.PostQuantum.MQ.MQSearchHard`, `Cslib.Crypto.PostQuantum.MQ.MQDistinguishHard`:
  asymptotic MQ hardness predicates (novel to this library).
* `Cslib.Crypto.PostQuantum.MQ.mqZeroSolver`, `Cslib.Crypto.PostQuantum.MQ.gf2IdentityMQ`,
  `Cslib.Crypto.PostQuantum.MQ.mqIdentitySolver`,
  `Cslib.Crypto.PostQuantum.MQ.mqOilVanishingDistinguisher`,
  `Cslib.Crypto.PostQuantum.MQ.mqDummyDistinguisher`: explicit attack and non-vacuity adversaries.

## Main results

* `Cslib.Crypto.PostQuantum.MQ.eval_sampleUniformMQ_apply_eq_uniform`: for every `o ≠ 0`,
  evaluating a uniform MQ map at `o` yields the exact uniform distribution on `Fin m → F` in every
  characteristic.
* `Cslib.Crypto.PostQuantum.MQ.succProbability_mqSearchGameOf_zeroMap`,
  `Cslib.Crypto.PostQuantum.MQ.succProbability_mqSearchGameOf_zeroInput`,
  `Cslib.Crypto.PostQuantum.MQ.succProbability_mqSearchGameOf_gf2Identity`: negative search attacks
  achieving `succProbability = 1` on zero-map, zero-target, and linearized `GF(2)` instances.
* `Cslib.Crypto.PostQuantum.MQ.advantage_mqOilVanishingDistinguisher`,
  `Cslib.Crypto.PostQuantum.MQ.half_le_advantage_mqOilVanishingDistinguisher`: exact oil-vanishing
  distinguisher advantage `1 - |F|^{-m} ≥ 1/2`.
* `Cslib.Crypto.PostQuantum.MQ.succProbability_mqSearchGame_zeroSolver`,
  `Cslib.Crypto.PostQuantum.MQ.succProbability_mqSearchGame_zeroSolver_lt_one`,
  `Cslib.Crypto.PostQuantum.MQ.advantage_mqDummyDistinguisher`: exact non-vacuity bounds (`≤ 3/4
  < 1` and `= 0`).
* `Cslib.Crypto.PostQuantum.MQ.not_mqSearchHard_zeroMap`,
  `Cslib.Crypto.PostQuantum.MQ.not_mqDistinguishHard_oilVanishing`: asymptotic refutations on
  broken map families.

## References

* J. Patarin, *Hidden Fields Equations (HFE) and Isomorphisms of Polynomials (IP): Two New
  Families of Asymmetric Algorithms*, EUROCRYPT 1996 ([Patarin1996]).
-/

public section

namespace Cslib.Crypto.PostQuantum.MQ

open Matrix Cslib.Probability
open scoped NNReal

/-! ### 1. Parameters, instances, and 4-tier `simp` / `grind` API -/

/-- Fixed-parameter specification for Multivariate Quadratic (MQ) systems: `vars` input variables
and `equations` quadratic output equations. -/
structure MQParams where
  /-- Number of input variables `n`. -/
  vars : ℕ
  /-- Number of quadratic equations `m`. -/
  equations : ℕ

/-- A concrete Multivariate Quadratic search instance `(P, y)` directly over
`Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)`. -/
structure MQInstance (F : Type*) [CommRing F] (n m : ℕ) where
  /-- Homogeneous multivariate quadratic map `P : F^n → F^m`. -/
  map : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)
  /-- Target output vector `y : Fin m → F`. -/
  target : Fin m → F

/-- Solution predicate for an MQ instance: `inst.map x = inst.target`. -/
@[expose] def MQInstance.IsSolution {F : Type*} [CommRing F] {n m : ℕ}
    (inst : MQInstance F n m) (x : Fin n → F) : Prop :=
  inst.map x = inst.target

instance {F : Type*} [CommRing F] [DecidableEq F] {n m : ℕ}
    (inst : MQInstance F n m) (x : Fin n → F) : Decidable (inst.IsSolution x) :=
  inferInstanceAs (Decidable (inst.map x = inst.target))

/-- Unfolding lemma for `MQInstance.IsSolution`. -/
@[simp, scoped grind =]
theorem MQInstance.isSolution_iff {F : Type*} [CommRing F] {n m : ℕ}
    (inst : MQInstance F n m) (x : Fin n → F) :
    inst.IsSolution x ↔ inst.map x = inst.target :=
  Iff.rfl

/-- Since `inst.map` is homogeneous quadratic (`inst.map 0 = 0`), `0` solves `inst` iff
`inst.target = 0`. -/
@[scoped grind =]
theorem MQInstance.isSolution_zero_iff {F : Type*} [CommRing F] {n m : ℕ}
    (inst : MQInstance F n m) :
    inst.IsSolution 0 ↔ inst.target = 0 := by
  simp [MQInstance.IsSolution, eq_comm]

/-! ### 2. Uniform MQ sampler and exact point-evaluation uniformity -/

/-- Sample a uniform homogeneous multivariate quadratic map `P : F^n → F^m` by drawing one
coefficient matrix per output equation uniformly and applying
`Cslib.MultivariateQuadraticMap.ofMatrices`. -/
@[expose] noncomputable def sampleUniformMQ (F : Type) [Field F] [Fintype F] (n m : ℕ) :
    ProbComp (Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)) := do
  let A ← $ᵗ (Fin m → Matrix (Fin n) (Fin n) F)
  return Cslib.MultivariateQuadraticMap.ofMatrices A

/-- Characteristic-independent point-evaluation uniformity: for every nonzero vector
`o : Fin n → F`, evaluating a uniform MQ map `P ← sampleUniformMQ F n m` at `o` yields
`PMF.uniformOfFintype (Fin m → F)`. -/
theorem eval_sampleUniformMQ_apply_eq_uniform (F : Type) [Field F] [Fintype F] {n m : ℕ}
    {o : Fin n → F} (ho : o ≠ 0) :
    (ProbComp.eval (sampleUniformMQ F n m)).map (fun P => P o) =
      PMF.uniformOfFintype (Fin m → F) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ho
  let ev : (Fin m → Matrix (Fin n) (Fin n) F) →+ (Fin m → F) :=
    { toFun := fun A => Cslib.MultivariateQuadraticMap.ofMatrices A o
      map_zero' := funext fun k => by
        simp [Cslib.MultivariateQuadraticMap.ofMatrices_apply]
      map_add' := fun A B => funext fun k => by
        simp [Cslib.MultivariateQuadraticMap.ofMatrices_apply, Matrix.add_mulVec, dotProduct_add] }
  have hsurj : Function.Surjective ev := fun y => by
    refine ⟨fun k => Matrix.of fun i j =>
        if i = i₀ ∧ j = i₀ then (o i₀ * o i₀)⁻¹ * y k else 0, funext fun k => ?_⟩
    simp only [ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Cslib.MultivariateQuadraticMap.ofMatrices_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single i₀]
      · simp only [and_self, ↓reduceIte]
        have hsq : o i₀ * o i₀ ≠ 0 := mul_ne_zero hi₀ hi₀
        calc o i₀ * ((o i₀ * o i₀)⁻¹ * y k * o i₀)
            = (o i₀ * o i₀) * (o i₀ * o i₀)⁻¹ * y k := by ring
          _ = y k := by rw [mul_inv_cancel₀ hsq, one_mul]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      have h0 : ∑ j : Fin n, (if i = i₀ ∧ j = i₀ then (o i₀ * o i₀)⁻¹ * y k else 0) * o j = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hi]
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmap : (ProbComp.eval (sampleUniformMQ F n m)).map (fun P => P o) =
      (PMF.uniformOfFintype (Fin m → Matrix (Fin n) (Fin n) F)).map ev := by
    simp only [sampleUniformMQ, pmf_norm, ProbComp.eval_uniform]
    rfl
  rw [hmap]
  exact PMF.uniformOfFintype_map_addHom ev hsurj

/-! ### 3. Canonical MQ search & distinguishing games and hardness predicates -/

/-- A probabilistic MQ search solver. -/
abbrev MQSolver (F : Type) [CommRing F] (n m : ℕ) : Type :=
  MQInstance F n m → ProbComp (Fin n → F)

/-- A probabilistic MQ map distinguisher. -/
abbrev MQDistinguisher (F : Type) [CommRing F] (n m : ℕ) : Type :=
  Cslib.MultivariateQuadraticMap F (Fin n) (Fin m) → ProbComp Bool

/-- Parameterized MQ search experiment for a given map distribution `mapLaw` and preimage
distribution `inputLaw`. -/
@[expose] noncomputable def mqSearchExperimentOf {F : Type} [CommRing F] [DecidableEq F]
    {n m : ℕ} (mapLaw : ProbComp (Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)))
    (inputLaw : ProbComp (Fin n → F)) (A : MQSolver F n m) : Experiment := do
  let P ← mapLaw
  let x ← inputLaw
  let inst : MQInstance F n m := ⟨P, P x⟩
  let x' ← A inst
  return decide (inst.IsSolution x')

/-- Parameterized MQ search game (`Game := PMF Bool`). -/
@[expose] noncomputable def mqSearchGameOf {F : Type} [CommRing F] [DecidableEq F] {n m : ℕ}
    (mapLaw : ProbComp (Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)))
    (inputLaw : ProbComp (Fin n → F)) (A : MQSolver F n m) : Game :=
  ProbComp.eval (mqSearchExperimentOf mapLaw inputLaw A)

/-- Canonical MQ search experiment: sample uniform `P ← sampleUniformMQ F p.vars p.equations` and
uniform `x ← $ᵗ (Fin p.vars → F)`, then ask `A` to invert `P` at `P x`. -/
@[expose] noncomputable def mqSearchExperiment (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : MQParams) (A : MQSolver F p.vars p.equations) : Experiment :=
  mqSearchExperimentOf (sampleUniformMQ F p.vars p.equations) ($ᵗ (Fin p.vars → F)) A

/-- Canonical MQ search game (`Game := PMF Bool`). -/
@[expose] noncomputable def mqSearchGame (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : MQParams) (A : MQSolver F p.vars p.equations) : Game :=
  ProbComp.eval (mqSearchExperiment F p A)

/-- Real MQ distinguishing experiment: run `D` on a map drawn from `structuredLaw`. -/
@[expose] noncomputable def mqDistinguishRealExperiment {F : Type} [CommRing F] {n m : ℕ}
    (structuredLaw : ProbComp (Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)))
    (D : MQDistinguisher F n m) : Experiment := do
  let P ← structuredLaw
  D P

/-- Real MQ distinguishing game (`Game := PMF Bool`). -/
@[expose] noncomputable def mqDistinguishRealGame {F : Type} [CommRing F] {n m : ℕ}
    (structuredLaw : ProbComp (Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)))
    (D : MQDistinguisher F n m) : Game :=
  ProbComp.eval (mqDistinguishRealExperiment structuredLaw D)

/-- Uniform MQ distinguishing experiment: run `D` on `sampleUniformMQ F n m`. -/
@[expose] noncomputable def mqDistinguishUniformExperiment (F : Type) [Field F] [Fintype F]
    (n m : ℕ) (D : MQDistinguisher F n m) : Experiment := do
  let P ← sampleUniformMQ F n m
  D P

/-- Uniform MQ distinguishing game (`Game := PMF Bool`). -/
@[expose] noncomputable def mqDistinguishUniformGame (F : Type) [Field F] [Fintype F]
    (n m : ℕ) (D : MQDistinguisher F n m) : Game :=
  ProbComp.eval (mqDistinguishUniformExperiment F n m D)

/-- Asymptotic MQ search hardness for a map-law family `mapLaw` and arbitrary input-law family
`inputLaw` against adversary class `Admissible`: novel to this library. Parameterized by arbitrary
finite fields, dimension schedules, homogeneous map/input distributions (via `mqSearchGameOf`), and
adversary class; homogeneous average-case counterpart to textbook MQ inversion ([Patarin1996],
[UOV2026], [BeullensCamposCeliHessKannwischer2026]) with arbitrary map and input laws and abstract
`Admissible`. Plausible for uniform or cryptographically indistinguishable growing MQ families with
high-entropy inputs under efficient solver classes, and fails on zero maps, zero targets, or
linearized `GF(2)` diagonal maps. -/
@[expose] def MQSearchHard (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (P : ℕ → MQParams)
    (mapLaw : ∀ κ, ProbComp (Cslib.MultivariateQuadraticMap (F κ) (Fin (P κ).vars)
      (Fin (P κ).equations)))
    (inputLaw : ∀ κ, ProbComp (Fin (P κ).vars → F κ))
    (Admissible : (∀ κ, MQSolver (F κ) (P κ).vars (P κ).equations) → Prop) : Prop :=
  Game.Indistinguishable (fun A κ => mqSearchGameOf (mapLaw κ) (inputLaw κ) (A κ))
    (fun _ _ => PMF.pure false) Admissible

/-- Asymptotic MQ key-distinguishing hardness between `structuredLaw` and `sampleUniformMQ`:
novel to this library. Parameterized by arbitrary finite fields, dimension schedules, structured
key distribution, and adversary class; models public-key pseudorandomness for trapdoor multivariate
schemes ([Patarin1996], [UOV2026], [BeullensCamposCeliHessKannwischer2026]) against abstract
distinguisher classes `Admissible`. Plausible for hidden-oil-subspace key distributions (such as
UOV and MAYO public keys) when the oil subspace is secret, and fails whenever `structuredLaw`
vanishes on a known nonzero oil vector `o ≠ 0`. -/
@[expose] def MQDistinguishHard (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    (P : ℕ → MQParams)
    (structuredLaw : ∀ κ, ProbComp (Cslib.MultivariateQuadraticMap (F κ) (Fin (P κ).vars)
      (Fin (P κ).equations)))
    (Admissible : (∀ κ, MQDistinguisher (F κ) (P κ).vars (P κ).equations) → Prop) : Prop :=
  Game.Indistinguishable
    (fun D κ => mqDistinguishRealGame (structuredLaw κ) (D κ))
    (fun D κ => mqDistinguishUniformGame (F κ) (P κ).vars (P κ).equations (D κ))
    Admissible

/-! ### 4. Negative attack witnesses (zero-map, zero-target, linearized GF(2), oil-vanishing) -/

/-- The trivial zero-vector MQ solver returning `0 : Fin n → F`. -/
@[expose] def mqZeroSolver {F : Type} [CommRing F] {n m : ℕ} : MQSolver F n m :=
  fun _ => pure 0

/-- **Negative search attack (zero quadratic map):** for `mapLaw = pure 0`, `mqZeroSolver`
succeeds with probability `1`. -/
theorem succProbability_mqSearchGameOf_zeroMap {F : Type} [CommRing F] [DecidableEq F] {n m : ℕ}
    (inputLaw : ProbComp (Fin n → F)) :
    Game.succProbability
      (mqSearchGameOf (pure (0 : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)))
        inputLaw mqZeroSolver) = 1 := by
  have heval : mqSearchGameOf (pure (0 : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)))
      inputLaw mqZeroSolver = PMF.pure true := by
    simp only [mqSearchGameOf, mqSearchExperimentOf, mqZeroSolver, pmf_norm, MQInstance.IsSolution,
      zero_apply, decide_true]
    exact PMF.bind_const _ _
  simp [heval, Game.succProbability]

/-- **Negative search attack (zero target):** when `inputLaw = pure 0`, `mqZeroSolver` succeeds
with probability `1` for every homogeneous MQ map distribution `mapLaw`. -/
theorem succProbability_mqSearchGameOf_zeroInput {F : Type} [CommRing F] [DecidableEq F] {n m : ℕ}
    (mapLaw : ProbComp (Cslib.MultivariateQuadraticMap F (Fin n) (Fin m))) :
    Game.succProbability (mqSearchGameOf mapLaw (pure 0) mqZeroSolver) = 1 := by
  have heval : mqSearchGameOf mapLaw (pure 0) mqZeroSolver = PMF.pure true := by
    simp only [mqSearchGameOf, mqSearchExperimentOf, mqZeroSolver, pmf_norm]
    have hconst : ∀ P : Cslib.MultivariateQuadraticMap F (Fin n) (Fin m),
        decide (MQInstance.IsSolution ⟨P, P 0⟩ 0) = true := fun P => by
      simp [MQInstance.IsSolution]
    simp only [hconst, PMF.bind_const]
  simp [heval, Game.succProbability]

/-- The linearized diagonal MQ map over `ZMod 2`: `(gf2IdentityMQ n x) k = (x k)^2 = x k`. -/
@[expose] def gf2IdentityMQ (n : ℕ) :
    Cslib.MultivariateQuadraticMap (ZMod 2) (Fin n) (Fin n) :=
  Cslib.MultivariateQuadraticMap.ofMatrices fun k =>
    Matrix.of fun i j => if i = k ∧ j = k then 1 else 0

/-- Over `ZMod 2`, `gf2IdentityMQ n` is the identity map because `a * a = a` for `a : ZMod 2`. -/
@[simp, scoped grind =]
theorem gf2IdentityMQ_apply (n : ℕ) (x : Fin n → ZMod 2) :
    gf2IdentityMQ n x = x := by
  ext k
  simp only [gf2IdentityMQ, Cslib.MultivariateQuadraticMap.ofMatrices_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp only [and_self, ↓reduceIte, one_mul]
      have hsq : ∀ a : ZMod 2, a * a = a := by decide
      exact hsq (x k)
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    have h0 : ∑ j : Fin n, (if i = k ∧ j = k then (1 : ZMod 2) else 0) * x j = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hi]
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Direct target-echo solver for the linearized `GF(2)` identity map. -/
@[expose] def mqIdentitySolver {n : ℕ} : MQSolver (ZMod 2) n n :=
  fun inst => pure inst.target

/-- **Negative search attack (linearized `GF(2)` MQ):** `mqIdentitySolver` inverts
`gf2IdentityMQ n` with `Game.succProbability = 1` for every input distribution. -/
theorem succProbability_mqSearchGameOf_gf2Identity (n : ℕ)
    (inputLaw : ProbComp (Fin n → ZMod 2)) :
    Game.succProbability (mqSearchGameOf (pure (gf2IdentityMQ n)) inputLaw mqIdentitySolver) =
      1 := by
  have heval : mqSearchGameOf (pure (gf2IdentityMQ n)) inputLaw mqIdentitySolver =
      PMF.pure true := by
    simp only [mqSearchGameOf, mqSearchExperimentOf, mqIdentitySolver, pmf_norm,
      MQInstance.IsSolution, gf2IdentityMQ_apply, decide_true, PMF.bind_const]
  simp [heval, Game.succProbability]

/-- Oil-vector vanishing distinguisher: outputs `true` iff `P o = 0`. -/
@[expose] def mqOilVanishingDistinguisher {F : Type} [CommRing F] [DecidableEq F] {n m : ℕ}
    (o : Fin n → F) : MQDistinguisher F n m :=
  fun P => pure (decide (P o = 0))

/-- Exact acceptance probability of `mqOilVanishingDistinguisher o` on `sampleUniformMQ`: `|F|^{-m}`
whenever `o ≠ 0`. -/
theorem succProbability_mqDistinguishUniformGame_oilVanishing (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {n m : ℕ} {o : Fin n → F} (ho : o ≠ 0) :
    Game.succProbability
      (mqDistinguishUniformGame F n m (mqOilVanishingDistinguisher o)) =
      (Fintype.card F : ℝ≥0)⁻¹ ^ m := by
  have hlaw : mqDistinguishUniformGame F n m (mqOilVanishingDistinguisher o) =
      (PMF.uniformOfFintype (Fin m → F)).bind (fun y => PMF.pure (decide (y = 0))) := by
    simp only [mqDistinguishUniformGame, mqDistinguishUniformExperiment,
      mqOilVanishingDistinguisher, pmf_norm]
    rw [← eval_sampleUniformMQ_apply_eq_uniform F ho, PMF.bind_map]
    rfl
  rw [hlaw, succProbability_uniform_decide_eq_zero]

/-- **Negative decision attack (oil-vector vanishing):** any MQ map distribution `structuredLaw`
supported on maps vanishing at a known nonzero vector `o ≠ 0` is distinguished from uniform MQ with
exact advantage `1 - |F|^{-m}`. -/
theorem advantage_mqOilVanishingDistinguisher (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {n m : ℕ} (structuredLaw : ProbComp (Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)))
    {o : Fin n → F} (ho : o ≠ 0)
    (hvan : ∀ P ∈ (ProbComp.eval structuredLaw).support, P o = 0) :
    Game.advantage
      (mqDistinguishRealGame structuredLaw (mqOilVanishingDistinguisher o))
      (mqDistinguishUniformGame F n m (mqOilVanishingDistinguisher o)) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ ^ m := by
  have hreal : mqDistinguishRealGame structuredLaw (mqOilVanishingDistinguisher o) =
      PMF.pure true := by
    simp only [mqDistinguishRealGame, mqDistinguishRealExperiment, mqOilVanishingDistinguisher,
      pmf_norm]
    have hmap : ((ProbComp.eval structuredLaw).map fun P => decide (P o = 0)) = PMF.pure true :=
      Probability.PMF.map_eq_pure_iff.mpr fun P hP => decide_eq_true (hvan P hP)
    simpa only [PMF.map, Function.comp_def] using hmap
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq,
    succProbability_mqDistinguishUniformGame_oilVanishing F ho]

/-- **Quantitative oil-vanishing attack:** for `1 ≤ m`,
`mqOilVanishingDistinguisher o` achieves advantage at least `1 / 2`. -/
theorem half_le_advantage_mqOilVanishingDistinguisher (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {n m : ℕ}
    (structuredLaw : ProbComp (Cslib.MultivariateQuadraticMap F (Fin n) (Fin m)))
    {o : Fin n → F} (ho : o ≠ 0)
    (hvan : ∀ P ∈ (ProbComp.eval structuredLaw).support, P o = 0)
    (hm : 1 ≤ m) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (mqDistinguishRealGame structuredLaw (mqOilVanishingDistinguisher o))
        (mqDistinguishUniformGame F n m (mqOilVanishingDistinguisher o)) := by
  rw [advantage_mqOilVanishingDistinguisher F structuredLaw ho hvan]
  exact half_le_one_sub_inv_pow_nnreal hm (Nat.succ_le_of_lt Fintype.one_lt_card)

/-! ### 5. Non-vacuity witnesses (`succProbability < 1` and `advantage = 0 < 1`) -/

/-- Exact success probability of `mqZeroSolver` on uniform homogeneous MQ:
`|F|^{-n} + (1 - |F|^{-n}) * |F|^{-m}`. -/
theorem succProbability_mqSearchGame_zeroSolver (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : MQParams) :
    Game.succProbability (mqSearchGame F p mqZeroSolver) =
      (Fintype.card F : ℝ≥0)⁻¹ ^ p.vars +
        (1 - (Fintype.card F : ℝ≥0)⁻¹ ^ p.vars) * (Fintype.card F : ℝ≥0)⁻¹ ^ p.equations := by
  have hterm : ∀ x : Fin p.vars → F,
      ((ProbComp.eval (sampleUniformMQ F p.vars p.equations)).bind
        (fun P => PMF.pure (decide (P 0 = P x)))) true =
      if x = 0 then 1 else (Fintype.card F : ENNReal)⁻¹ ^ p.equations := by
    intro x
    split_ifs with hx
    · subst hx
      simp [PMF.bind_const]
    · have hpred : ∀ P : Cslib.MultivariateQuadraticMap F (Fin p.vars) (Fin p.equations),
          decide (P 0 = P x) = decide (P x = 0) := fun P => by simp [eq_comm]
      simp_rw [hpred]
      have hbind : ((ProbComp.eval (sampleUniformMQ F p.vars p.equations)).bind
          (fun P => PMF.pure (decide (P x = 0)))) =
          (PMF.uniformOfFintype (Fin p.equations → F)).bind
            (fun y => PMF.pure (decide (y = 0))) := by
        rw [← eval_sampleUniformMQ_apply_eq_uniform F hx, PMF.bind_map]
        rfl
      rw [hbind, Probability.PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
  have heval : (mqSearchGame F p mqZeroSolver) true =
      (Fintype.card F : ENNReal)⁻¹ ^ p.vars +
        ((Fintype.card F ^ p.vars - 1 : ℕ) : ENNReal) *
          (Fintype.card F : ENNReal)⁻¹ ^ p.vars *
          (Fintype.card F : ENNReal)⁻¹ ^ p.equations := by
    have hcomm : mqSearchGame F p mqZeroSolver =
        (PMF.uniformOfFintype (Fin p.vars → F)).bind fun x =>
          (ProbComp.eval (sampleUniformMQ F p.vars p.equations)).bind fun P =>
            PMF.pure (decide (P 0 = P x)) := by
      simp only [mqSearchGame, mqSearchExperiment, mqSearchExperimentOf, mqZeroSolver,
        MQInstance.IsSolution, pmf_norm, ProbComp.eval_uniform]
      rw [PMF.bind_comm]
      rfl
    rw [hcomm, PMF.bind_apply, tsum_fintype]
    simp_rw [hterm, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ENNReal.inv_pow]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin p.vars → F))]
    simp only [↓reduceIte, mul_one]
    congr 1
    rw [Finset.sum_congr rfl
      (g := fun _ => (Fintype.card F : ENNReal)⁻¹ ^ p.vars *
        (Fintype.card F : ENNReal)⁻¹ ^ p.equations)
      fun x hx => by simp [Finset.ne_of_mem_erase hx]]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [Game.succProbability, heval]
  ennreal_to_nnreal
  have hpos : 1 ≤ Fintype.card F ^ p.vars := Nat.one_le_pow _ _ Fintype.card_pos
  have hsub : ((Fintype.card F ^ p.vars - 1 : ℕ) : ℝ≥0) * (Fintype.card F : ℝ≥0)⁻¹ ^ p.vars =
      1 - (Fintype.card F : ℝ≥0)⁻¹ ^ p.vars := by
    apply NNReal.eq
    have hq0 : ((Fintype.card F : ℝ) ^ p.vars) ≠ 0 := by positivity
    have hle1 : (Fintype.card F : ℝ≥0)⁻¹ ^ p.vars ≤ 1 := by
      have h1 : (1 : ℝ≥0) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
      exact pow_le_one₀ zero_le (inv_le_one_of_one_le₀ h1)
    rw [NNReal.coe_sub hle1, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hpos]
    push_cast
    rw [inv_pow, sub_mul, mul_inv_cancel₀ hq0, one_mul]
  rw [hsub]

/-- **Non-vacuity bound (`< 1`):** for `1 ≤ p.vars` and `1 ≤ p.equations`,
`mqZeroSolver` has `Game.succProbability < 1` (in fact `≤ 3 / 4`). -/
theorem succProbability_mqSearchGame_zeroSolver_lt_one (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : MQParams) (hn : 1 ≤ p.vars) (hm : 1 ≤ p.equations) :
    Game.succProbability (mqSearchGame F p mqZeroSolver) < 1 := by
  rw [succProbability_mqSearchGame_zeroSolver]
  have hF : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  set a : ℝ≥0 := (Fintype.card F : ℝ≥0)⁻¹ ^ p.vars
  set b : ℝ≥0 := (Fintype.card F : ℝ≥0)⁻¹ ^ p.equations
  have ha : a ≤ 1 / 2 := inv_pow_le_half_nnreal hn hF
  have hb : b ≤ 1 / 2 := inv_pow_le_half_nnreal hm hF
  have ha1 : a ≤ 1 := ha.trans (by norm_num)
  rw [← NNReal.coe_lt_coe]
  have haR : (a : ℝ) ≤ 1 / 2 := by exact_mod_cast ha
  have hbR : (b : ℝ) ≤ 1 / 2 := by exact_mod_cast hb
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := NNReal.coe_nonneg a
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := NNReal.coe_nonneg b
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub ha1, NNReal.coe_one]
  nlinarith

/-- Constant-`false` dummy distinguisher for MQ. -/
@[expose] def mqDummyDistinguisher {F : Type} [CommRing F] {n m : ℕ} : MQDistinguisher F n m :=
  fun _ => pure false

/-- **Decision non-vacuity (`= 0 < 1`):** `mqDummyDistinguisher` achieves advantage `0`. -/
theorem advantage_mqDummyDistinguisher (F : Type) [Field F] [Fintype F] {n m : ℕ}
    (structuredLaw : ProbComp (Cslib.MultivariateQuadraticMap F (Fin n) (Fin m))) :
    Game.advantage
      (mqDistinguishRealGame structuredLaw mqDummyDistinguisher)
      (mqDistinguishUniformGame F n m mqDummyDistinguisher) = 0 := by
  have h1 : mqDistinguishRealGame structuredLaw mqDummyDistinguisher = PMF.pure false := by
    simp only [mqDistinguishRealGame, mqDistinguishRealExperiment, mqDummyDistinguisher, pmf_norm]
    exact PMF.bind_const _ _
  have h2 : mqDistinguishUniformGame F n m mqDummyDistinguisher = PMF.pure false := by
    simp only [mqDistinguishUniformGame, mqDistinguishUniformExperiment, mqDummyDistinguisher,
      pmf_norm]
    exact PMF.bind_const _ _
  rw [h1, h2, Game.advantage_self]

/-! ### 6. Asymptotic refutations on broken MQ families -/

/-- `MQSearchHard` fails for the all-zero quadratic map family whenever `mqZeroSolver` is
admissible. -/
theorem not_mqSearchHard_zeroMap (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (P : ℕ → MQParams) (inputLaw : ∀ κ, ProbComp (Fin (P κ).vars → F κ))
    (Admissible : (∀ κ, MQSolver (F κ) (P κ).vars (P κ).equations) → Prop)
    (hadm : Admissible (fun _ => mqZeroSolver)) :
    ¬ MQSearchHard F P (fun _ => pure 0) inputLaw Admissible := fun hhard =>
  not_negligible_of_eventually_eq_one
    (Filter.Eventually.of_forall fun κ => succProbability_mqSearchGameOf_zeroMap (inputLaw κ))
    ((Game.indistinguishable_pure_false_iff _ _).mp hhard (fun _ => mqZeroSolver) hadm)

/-- `MQDistinguishHard` fails whenever `structuredLaw κ` vanishes on a known nonzero vector
`o κ ≠ 0`, `1 ≤ (P κ).equations`, and the oil-vanishing distinguisher is admissible. -/
theorem not_mqDistinguishHard_oilVanishing (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → MQParams)
    (structuredLaw : ∀ κ, ProbComp (Cslib.MultivariateQuadraticMap (F κ) (Fin (P κ).vars)
      (Fin (P κ).equations)))
    (o : ∀ κ, Fin (P κ).vars → F κ) (ho : ∀ κ, o κ ≠ 0)
    (hvan : ∀ κ, ∀ Q ∈ (ProbComp.eval (structuredLaw κ)).support, Q (o κ) = 0)
    (hm : ∀ κ, 1 ≤ (P κ).equations)
    (Admissible : (∀ κ, MQDistinguisher (F κ) (P κ).vars (P κ).equations) → Prop)
    (hadm : Admissible (fun κ => mqOilVanishingDistinguisher (o κ))) :
    ¬ MQDistinguishHard F P structuredLaw Admissible := fun hhard =>
  not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (Filter.Eventually.of_forall fun κ =>
      half_le_advantage_mqOilVanishingDistinguisher (F κ) (structuredLaw κ) (ho κ)
        (hvan κ) (hm κ))
    (hhard (fun κ => mqOilVanishingDistinguisher (o κ)) hadm)

/-- Concrete binary (`ZMod 2`) MQ non-vacuity and attack witnesses on `(n = 2, m = 2)`. -/
private example :
    let p : MQParams := ⟨2, 2⟩
    Game.succProbability (mqSearchGame (ZMod 2) p mqZeroSolver) < 1 ∧
      Game.succProbability
        (mqSearchGameOf (pure (gf2IdentityMQ 2)) ($ᵗ (Fin 2 → ZMod 2)) mqIdentitySolver) = 1 ∧
      Game.advantage
        (mqDistinguishRealGame (sampleUniformMQ (ZMod 2) 2 2) mqDummyDistinguisher)
        (mqDistinguishUniformGame (ZMod 2) 2 2 mqDummyDistinguisher) < 1 := by
  dsimp only
  refine ⟨succProbability_mqSearchGame_zeroSolver_lt_one (ZMod 2) ⟨2, 2⟩
      (by decide) (by decide),
    succProbability_mqSearchGameOf_gf2Identity 2 _, ?_⟩
  rw [advantage_mqDummyDistinguisher]
  norm_num

end Cslib.Crypto.PostQuantum.MQ
