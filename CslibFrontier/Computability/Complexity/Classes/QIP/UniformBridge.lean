/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
public import CslibFrontier.Computability.Complexity.Classes.QIP.Purification
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Families
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ClosedSubgroup.LieAlgebra

/-!
# Bridge Between Uniform `QIP` Verifiers and Finite-Dimensional `QIPVerifier`

This module connects the uniform complexity classes `Cslib.Complexity.PromiseQIP` and
`Cslib.Complexity.QIP` (defined in `CslibFrontier.Computability.Complexity.Classes.QIP` over
polynomial-time uniform circuit families `Cslib.Quantum.UniformInteractiveVerifier`) to the
single-instance, finite-dimensional verifier model `Cslib.Quantum.QIPVerifier`
(`CslibFrontier.Computability.Complexity.Classes.QIP.Basic`) and its purification and
bounded-workspace theorems (`CslibFrontier.Computability.Complexity.Classes.QIP.Purification`),
following [KitaevWatrous2000] and [Watrous2008, §VI.1].

**Scope.** This is a per-instance model bridge together with CPTP-channel equivalence,
explicit polynomial-qubit workspace bounds, and optimal-value attainment — an intermediate step
toward `QIP = PSPACE`. It does not formalize imperfect-to-perfect completeness, uniform
`QIP(3) = QIP` gate compilation, or `QIP ⊆ PSPACE`.

## Main definitions

* `Cslib.Quantum.UniformInteractiveVerifier.toQIPVerifier`: fixes an input word `x` and compiles
  the `r` exchange turns and final turn of a `UniformInteractiveVerifier` into an even-message
  `QIPVerifier (2 * r)` on `Fin (V.privateWidth x.length) → Bool` and
  `Fin (V.messageWidth x.length) → Bool`.
* `Cslib.Quantum.UniformInteractiveVerifier.toUnitaryProver`: translates a `p`-qubit strategy
  `V.Strategy x.length p` into a `UnitaryProver (V.toQIPVerifier x) (Fin p → Bool)`.
* `Cslib.Quantum.UniformInteractiveVerifier.boundedProverQubits`: explicit qubit count
  `V.privateWidth n + V.messageWidth n + Nat.clog 2 ((V.exchangeTurns n).length + 1) + 2`
  sufficient to simulate every finite-dimensional unitary or CPTP prover strategy.

## Main results

* `Cslib.Quantum.exists_optimal_unitaryProver`: for every finite-dimensional `QIPVerifier`, some
  bounded-workspace unitary prover attains `qipUnitaryValue`.
* `Cslib.Quantum.UniformInteractiveVerifier.acceptProb_toUnitaryProver` and
  `Cslib.Quantum.UniformInteractiveVerifier.exists_strategy_of_unitaryProver`: exact bidirectional
  simulation between `V.Strategy` and `UnitaryProver (V.toQIPVerifier x)` for every turn count
  (including `0` exchanges) and any finite private register `PReg` with `Fintype.card PReg ≤ 2 ^ p`.
* `Cslib.Quantum.UniformInteractiveVerifier.unitaryAcceptProbs_toQIPVerifier`,
  `Cslib.Quantum.UniformInteractiveVerifier.channelAcceptProbs_toQIPVerifier`,
  `Cslib.Quantum.UniformInteractiveVerifier.qipUnitaryValue_toQIPVerifier`, and
  `Cslib.Quantum.UniformInteractiveVerifier.qipChannelValue_toQIPVerifier`: exact equality of
  achievable acceptance-probability sets and optimal values across uniform strategies, arbitrary
  unitary provers, and general CPTP-channel provers.
* `Cslib.Quantum.UniformInteractiveVerifier.exists_bounded_strategy`,
  `Cslib.Quantum.UniformInteractiveVerifier.exists_bounded_strategy_of_channelProver`,
  `Cslib.Quantum.UniformInteractiveVerifier.polynomiallyBounded_boundedProverQubits`, and
  `Cslib.Quantum.UniformInteractiveVerifier.exists_optimal_strategy`: exact simulation of every
  unitary or CPTP prover by a strategy on a polynomially bounded qubit workspace, and attainment of
  `qipUnitaryValue (V.toQIPVerifier x)` on that workspace.
* `Cslib.Complexity.mem_PromiseQIP_iff_boundedProverQubits`,
  `Cslib.Complexity.mem_PromiseQIP_iff_qipUnitaryValue`,
  `Cslib.Complexity.mem_PromiseQIP_iff_qipChannelValue`, and their `Cslib.Complexity.QIP`
  corollaries: exact characterizations of `PromiseQIP` and `QIP` via bounded-qubit strategies,
  `qipUnitaryValue`, and `qipChannelValue`.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
-/

public section

namespace Cslib.Quantum

open Finset _root_.Matrix
open scoped Kronecker Matrix

/-- Coordinates of `unitaryLeft U ψ`: `U` acts on each private-register slice. -/
private theorem unitaryLeft_ofLp {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype τ] [DecidableEq τ] (U : unitaryGroup (ι × κ) ℂ)
    (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) (vm : ι × κ) (q : τ) :
    (unitaryEquiv (unitaryLeft (τ := τ) U) ψ).ofLp (vm, q) =
      ((U : Matrix (ι × κ) (ι × κ) ℂ) *ᵥ fun i => ψ.ofLp (i, q)) vm :=
  Matrix.kronecker_one_mulVec_apply _ ψ.ofLp (vm, q)

/-- Coordinates of `unitaryRight U ψ`: `U` acts on each verifier-register slice. -/
private theorem unitaryRight_ofLp {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype τ] [DecidableEq τ] (U : unitaryGroup (κ × τ) ℂ)
    (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) (v : ι) (k : κ) (q : τ) :
    (unitaryEquiv (unitaryRight (ι := ι) U) ψ).ofLp ((v, k), q) =
      ((U : Matrix (κ × τ) (κ × τ) ℂ) *ᵥ fun j => ψ.ofLp ((v, j.1), j.2)) (k, q) := by
  rw [unitaryRight, unitaryEquiv_reindexUnitary, reindexVec_apply, unitaryEquiv_apply,
    kronUnitary_coe, OneMemClass.coe_one, Cslib.ForMathlib.Matrix.one_kronecker_mulVec_apply]
  rfl

/-! ### Optimal prover attainment for finite-dimensional verifiers -/

section Attainment

variable {m : ℕ} {VReg MReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- The unitary prover on `Fin (D + 1)` with `p0 = 0`, the given unit initial state, and the given
turn unitaries. -/
private noncomputable def proverOfData (V : QIPVerifier m VReg MReg) (D : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℂ (MReg × Fin (D + 1))) 1 ×
      (Fin (m / 2) → unitaryGroup (MReg × Fin (D + 1)) ℂ)) :
    UnitaryProver V (Fin (D + 1)) where
  p0 := 0
  initState := x.1
  norm_initState := norm_eq_of_mem_sphere x.1
  turn := x.2

private theorem proverOfData_eq {V : QIPVerifier m VReg MReg} {D : ℕ}
    (P : UnitaryProver V (Fin (D + 1))) (hp0 : P.p0 = 0) :
    proverOfData V D (⟨P.initState, mem_sphere_zero_iff_norm.mpr P.norm_initState⟩, P.turn) =
      P := by
  obtain ⟨p0, init, hinit, turn⟩ := P
  dsimp only at hp0
  subst hp0
  rfl

private theorem continuous_unitaryEquiv_coord {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι] (U : unitaryGroup ι ℂ) {f : X → EuclideanSpace ℂ ι}
    (hf : ∀ j, Continuous fun x => (f x).ofLp j) (i : ι) :
    Continuous fun x => (unitaryEquiv U (f x)).ofLp i := by
  have h : (fun x => (unitaryEquiv U (f x)).ofLp i) =
      fun x => ∑ j : ι, (U : Matrix ι ι ℂ) i j * (f x).ofLp j :=
    funext fun _ => rfl
  rw [h]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (hf j)

private theorem continuous_stateAfter_proverOfData (V : QIPVerifier m VReg MReg) (D : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ m / 2) (idx : (VReg × MReg) × Fin (D + 1)),
      Continuous fun x => ((proverOfData V D x).stateAfter t ht).ofLp idx
  | 0, _, idx => by
      simp only [UnitaryProver.stateAfter]
      refine continuous_unitaryEquiv_coord _ (fun j => ?_) idx
      by_cases hm : m % 2 = 1
      · simp only [UnitaryProver.initVec, hm, ↓reduceIte, reindexVec_apply, Equiv.symm_symm,
          Equiv.prodAssoc_apply, prodState_apply]
        have hS : Continuous fun s : Metric.sphere (0 : EuclideanSpace ℂ (MReg × Fin (D + 1))) 1 =>
            (s : EuclideanSpace ℂ (MReg × Fin (D + 1))) := continuous_subtypeVal
        exact continuous_const.mul ((continuous_apply (j.1.2, j.2)).comp
          ((PiLp.continuous_ofLp 2 _).comp (hS.comp continuous_fst)))
      · simp only [UnitaryProver.initVec, hm, ↓reduceIte, proverOfData]
        exact continuous_const
  | t + 1, ht, idx => by
      simp only [UnitaryProver.stateAfter]
      refine continuous_unitaryEquiv_coord _ (fun ⟨⟨v, m₁⟩, q⟩ => ?_) idx
      simp only [unitaryRight_ofLp, mulVec, dotProduct, proverOfData]
      refine continuous_finsetSum _ fun k _ => Continuous.mul ?_
        (continuous_stateAfter_proverOfData V D t (Nat.le_of_succ_le ht) _)
      have hT : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℂ (MReg × Fin (D + 1))) 1 ×
          (Fin (m / 2) → unitaryGroup (MReg × Fin (D + 1)) ℂ) => x.2 ⟨t, ht⟩ :=
        (continuous_apply _).comp continuous_snd
      exact (continuous_subtypeVal.comp hT).matrix_elem (m₁, q) k

/-- **Attainment of the optimal QIP value** ([KitaevWatrous2000], [Watrous2008]): every
finite-dimensional verifier `V` admits a bounded-workspace unitary prover on
`Fin (boundedProverDim V + 1)` attaining `qipUnitaryValue V`. -/
theorem exists_optimal_unitaryProver (V : QIPVerifier m VReg MReg) :
    ∃ P : UnitaryProver V (Fin (boundedProverDim V + 1)), P.acceptProb = qipUnitaryValue V := by
  let D := boundedProverDim V
  have : CompactSpace (unitaryGroup (MReg × Fin (D + 1)) ℂ) :=
    Cslib.Matrix.ClosedSubgroup.compactSpace_unitaryGroup _
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℂ (MReg × Fin (D + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let f (x : Metric.sphere (0 : EuclideanSpace ℂ (MReg × Fin (D + 1))) 1 ×
      (Fin (m / 2) → unitaryGroup (MReg × Fin (D + 1)) ℂ)) : ℝ :=
    (proverOfData V D x).acceptProb
  have hf_cont : Continuous f := by
    unfold f UnitaryProver.acceptProb UnitaryProver.finalState acceptProbVec measureProb
    exact continuous_finsetSum _ fun idx _ =>
      ((continuous_stateAfter_proverOfData V D (m / 2) le_rfl idx).norm).pow 2
  obtain ⟨x, -, hmax⟩ := isCompact_univ.exists_isMaxOn
    ⟨(⟨ket (V.m0, 0), mem_sphere_zero_iff_norm.mpr (norm_ket _)⟩, fun _ => 1), trivial⟩
    hf_cont.continuousOn
  refine ⟨proverOfData V D x, le_antisymm (acceptProb_le_qipUnitaryValue V _) ?_⟩
  rw [qipUnitaryValue, unitaryAcceptProbs_eq_bounded V]
  refine csSup_le ⟨_, proverOfData V D x, rfl⟩ ?_
  rintro _ ⟨Q, rfl⟩
  rw [← Q.acceptProb_reindex (Equiv.swap Q.p0 0),
    ← proverOfData_eq (Q.reindex (Equiv.swap Q.p0 0)) (Equiv.swap_apply_left Q.p0 0)]
  exact hmax (Set.mem_univ _)

end Attainment

/-! ### Extending a unitary prover along a private-register embedding -/

section EmbedUnitaryProver

/-- Equivalence splitting `κ` into `ι` (via `f`) and the complement of `Set.range f`. -/
private noncomputable def rangeComplEquiv {ι κ : Type*} (f : ι ↪ κ) :
    ι ⊕ {y : κ // y ∉ Set.range f} ≃ κ :=
  open scoped Classical in
  ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range f))

private theorem rangeComplEquiv_symm_apply {ι κ : Type*} (f : ι ↪ κ) (i : ι) :
    (rangeComplEquiv f).symm (f i) = Sum.inl i :=
  (rangeComplEquiv f).symm_apply_eq.mpr (by classical simp [rangeComplEquiv])

private theorem rangeComplEquiv_symm_of_not_mem {ι κ : Type*} (f : ι ↪ κ)
    {y : κ} (hy : y ∉ Set.range f) :
    (rangeComplEquiv f).symm y = Sum.inr ⟨y, hy⟩ :=
  (rangeComplEquiv f).symm_apply_eq.mpr (by classical simp [rangeComplEquiv])

/-- Extend a unitary on `ι` to `κ` along `f : ι ↪ κ` by acting as the identity off `Set.range f`. -/
private noncomputable def embedUnitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : ι ↪ κ) (U : unitaryGroup ι ℂ) : unitaryGroup κ ℂ :=
  open scoped Classical in
  embedBlockUnitary (rangeComplEquiv f) U

private theorem embedUnitary_apply_emb {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : ι ↪ κ) (U : unitaryGroup ι ℂ) (i j : ι) :
    (embedUnitary f U : Matrix κ κ ℂ) (f i) (f j) = (U : Matrix ι ι ℂ) i j := by
  classical
  rw [embedUnitary, embedBlockUnitary_coe]
  simp [rangeComplEquiv_symm_apply]

private theorem embedUnitary_apply_not_mem_left {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : ι ↪ κ) (U : unitaryGroup ι ℂ)
    {y : κ} (hy : y ∉ Set.range f) (j : ι) :
    (embedUnitary f U : Matrix κ κ ℂ) y (f j) = 0 := by
  classical
  rw [embedUnitary, embedBlockUnitary_coe]
  simp [rangeComplEquiv_symm_apply, rangeComplEquiv_symm_of_not_mem f hy]

/-- Zero-pad a vector along an embedding on the second coordinate. -/
private noncomputable def extendVec {α PReg PReg' : Type*} (e : PReg ↪ PReg')
    (ψ : EuclideanSpace ℂ (α × PReg)) : EuclideanSpace ℂ (α × PReg') :=
  WithLp.toLp 2 fun x => Function.extend e (fun a => ψ.ofLp (x.1, a)) (fun _ => 0) x.2

private theorem extendVec_apply_emb {α PReg PReg' : Type*} (e : PReg ↪ PReg')
    (ψ : EuclideanSpace ℂ (α × PReg)) (x : α) (a : PReg) :
    (extendVec e ψ).ofLp (x, e a) = ψ.ofLp (x, a) :=
  e.injective.extend_apply (fun a => ψ.ofLp (x, a)) (fun _ => 0) a

private theorem extendVec_apply_not_mem {α PReg PReg' : Type*} (e : PReg ↪ PReg')
    (ψ : EuclideanSpace ℂ (α × PReg)) (x : α) {q : PReg'} (hq : q ∉ Set.range e) :
    (extendVec e ψ).ofLp (x, q) = 0 :=
  Function.extend_apply' (fun a => ψ.ofLp (x, a)) (fun _ => 0) q hq

private theorem norm_extendVec {α PReg PReg' : Type*} [Fintype α] [Fintype PReg] [Fintype PReg']
    (e : PReg ↪ PReg') (ψ : EuclideanSpace ℂ (α × PReg)) : ‖extendVec e ψ‖ = ‖ψ‖ := by
  have hsq : ‖extendVec e ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_of_injective e e.injective _ _ (h := fun _ => rfl) fun q hq => by
      simp [extendVec_apply_not_mem e ψ x hq]]
    exact sum_congr rfl fun a _ => by simp [extendVec_apply_emb]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

variable {m : ℕ} {VReg MReg PReg PReg' : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg] [Fintype PReg'] [DecidableEq PReg']

private theorem unitaryLeft_extendVec (e : PReg ↪ PReg')
    (U : unitaryGroup (VReg × MReg) ℂ) (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv (unitaryLeft (τ := PReg') U) (extendVec e ψ) =
      extendVec e (unitaryEquiv (unitaryLeft (τ := PReg) U) ψ) := by
  ext ⟨vm, q⟩
  rw [unitaryLeft_ofLp]
  by_cases hq : q ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hq
    simp only [extendVec_apply_emb, unitaryLeft_ofLp]
  · simp [extendVec_apply_not_mem e _ _ hq, mulVec, dotProduct]

private theorem unitaryRight_embedUnitary_extendVec (e : PReg ↪ PReg')
    (U : unitaryGroup (MReg × PReg) ℂ) (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv
        (unitaryRight (ι := VReg) (embedUnitary (Function.Embedding.prodMap (.refl MReg) e) U))
        (extendVec e ψ) =
      extendVec e (unitaryEquiv (unitaryRight (ι := VReg) U) ψ) := by
  let f : MReg × PReg ↪ MReg × PReg' := Function.Embedding.prodMap (.refl MReg) e
  ext ⟨⟨v, m₁⟩, q⟩
  rw [unitaryRight_ofLp, mulVec, dotProduct,
    ← Fintype.sum_of_injective f f.injective _ _ (h := fun _ => rfl) fun k hk => by
      rw [extendVec_apply_not_mem e ψ _ fun ⟨a, ha⟩ => hk ⟨(k.1, a), Prod.ext rfl ha⟩, mul_zero]]
  by_cases hq : q ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hq
    rw [extendVec_apply_emb, unitaryRight_ofLp, mulVec, dotProduct]
    exact sum_congr rfl fun k _ => by
      rw [show (m₁, e a) = f (m₁, a) from rfl, embedUnitary_apply_emb]
      exact congrArg _ (extendVec_apply_emb e ψ (v, k.1) k.2)
  · rw [extendVec_apply_not_mem e _ (v, m₁) hq]
    have hnot : (m₁, q) ∉ Set.range f := fun ⟨⟨_, a⟩, h⟩ => hq ⟨a, congrArg Prod.snd h⟩
    exact sum_eq_zero fun k _ => by rw [embedUnitary_apply_not_mem_left f U hnot k, zero_mul]

/-- Embed a unitary prover into a larger private register `PReg'` along `e : PReg ↪ PReg'`. -/
private noncomputable def embedUnitaryProver {V : QIPVerifier m VReg MReg}
    (e : PReg ↪ PReg') (P : UnitaryProver V PReg) : UnitaryProver V PReg' where
  p0 := e P.p0
  initState := extendVec e P.initState
  norm_initState := (norm_extendVec e P.initState).trans P.norm_initState
  turn t := embedUnitary (Function.Embedding.prodMap (.refl MReg) e) (P.turn t)

private theorem stateAfter_embedUnitaryProver {V : QIPVerifier m VReg MReg}
    (e : PReg ↪ PReg') (P : UnitaryProver V PReg) :
    ∀ (t : ℕ) (ht : t ≤ m / 2),
      (embedUnitaryProver e P).stateAfter t ht = extendVec e (P.stateAfter t ht)
  | 0, _ => by
      have hinit : (embedUnitaryProver e P).initVec = extendVec e P.initVec := by
        unfold UnitaryProver.initVec embedUnitaryProver
        split_ifs
        · ext ⟨⟨v, m₁⟩, q⟩
          by_cases hq : q ∈ Set.range e
          · obtain ⟨a, rfl⟩ := hq
            simp [reindexVec_apply, prodState_apply, extendVec_apply_emb]
          · simp [reindexVec_apply, prodState_apply, extendVec_apply_not_mem e _ _ hq]
        · ext ⟨vm, q⟩
          by_cases hq : q ∈ Set.range e
          · obtain ⟨a, rfl⟩ := hq
            simp [ket_apply, extendVec_apply_emb, e.injective.eq_iff]
          · have hne : q ≠ e P.p0 := fun h => hq ⟨P.p0, h.symm⟩
            simp [ket_apply, extendVec_apply_not_mem e _ _ hq, hne]
      rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter, hinit, unitaryLeft_extendVec]
  | t + 1, ht => by
      rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter,
        stateAfter_embedUnitaryProver e P t (Nat.le_of_succ_le ht)]
      change unitaryEquiv (unitaryLeft (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩))
          (unitaryEquiv (unitaryRight
            (embedUnitary (Function.Embedding.prodMap (.refl MReg) e) (P.turn ⟨t, ht⟩)))
            (extendVec e (P.stateAfter t (Nat.le_of_succ_le ht)))) = _
      rw [unitaryRight_embedUnitary_extendVec, unitaryLeft_extendVec]

private theorem acceptProb_embedUnitaryProver {V : QIPVerifier m VReg MReg}
    (e : PReg ↪ PReg') (P : UnitaryProver V PReg) :
    (embedUnitaryProver e P).acceptProb = P.acceptProb := by
  unfold UnitaryProver.acceptProb UnitaryProver.finalState acceptProbVec measureProb
  rw [stateAfter_embedUnitaryProver, Finset.sum_filter, Finset.sum_filter]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun vm _ => ?_
  rw [← Fintype.sum_of_injective (M := ℝ) e e.injective _ _ (h := fun _ => rfl) fun q hq => by
    simp [extendVec_apply_not_mem e _ vm hq]]
  exact sum_congr rfl fun a _ => by simp [extendVec_apply_emb]

end EmbedUnitaryProver

/-! ### Bridging `UniformInteractiveVerifier` to `QIPVerifier` -/

namespace UniformInteractiveVerifier

/-- Equivalence identifying `((Fin v → Bool) × (Fin w → Bool)) × (Fin p → Bool)` with
`Fin (v + w + p) → Bool` by concatenating private, message, and prover registers. -/
private def jointEquiv (v w p : ℕ) :
    ((Fin v → Bool) × (Fin w → Bool)) × (Fin p → Bool) ≃ (Fin (v + w + p) → Bool) :=
  (Equiv.prodCongr (Fin.appendEquiv v w) (Equiv.refl (Fin p → Bool))).trans
    (Fin.appendEquiv (v + w) p)

private theorem jointEquiv_apply (v w p : ℕ)
    (a : Fin v → Bool) (b : Fin w → Bool) (c : Fin p → Bool) :
    jointEquiv v w p ((a, b), c) = Fin.append (Fin.append a b) c :=
  rfl

private theorem jointEquiv_comp_castAdd (v w p : ℕ)
    (a : Fin v → Bool) (b : Fin w → Bool) (c : Fin p → Bool) :
    jointEquiv v w p ((a, b), c) ∘ Fin.castAddEmb p = Fin.append a b := by
  funext i
  exact Fin.append_left (Fin.append a b) c i

private theorem jointEquiv_comp_blockEmb (v w p : ℕ)
    (a : Fin v → Bool) (b : Fin w → Bool) (c : Fin p → Bool) :
    jointEquiv v w p ((a, b), c) ∘ blockEmb v (Nat.add_assoc v w p).ge = Fin.append b c := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · have hidx : blockEmb v (Nat.add_assoc v w p).ge (Fin.castAdd p j) =
        Fin.castAdd p (Fin.natAdd v j) :=
      Fin.ext (by simp [blockEmb_apply_val, Fin.natAdd]; omega)
    simp only [Function.comp_apply, hidx, jointEquiv_apply, Fin.append_left, Fin.append_right]
  · have hidx : blockEmb v (Nat.add_assoc v w p).ge (Fin.natAdd w k) =
        Fin.natAdd (v + w) k :=
      Fin.ext (by simp [blockEmb_apply_val, Fin.natAdd]; omega)
    simp only [Function.comp_apply, hidx, jointEquiv_apply, Fin.append_right]

private theorem agreeOff_castAdd_jointEquiv (v w p : ℕ)
    (a₁ a₂ : Fin v → Bool) (b₁ b₂ : Fin w → Bool) (c₁ c₂ : Fin p → Bool) :
    AgreeOff (Fin.castAddEmb p) (jointEquiv v w p ((a₁, b₁), c₁))
      (jointEquiv v w p ((a₂, b₂), c₂)) ↔ c₁ = c₂ := by
  constructor
  · intro h
    funext k
    have hk := h (Fin.natAdd (v + w) k) fun i hi =>
      absurd (congrArg Fin.val hi) (by simp; omega)
    simpa [jointEquiv_apply, Fin.append_right] using hk
  · rintro rfl j
    refine Fin.addCases (fun i hj => ?_) (fun k _ => ?_) j
    · exact absurd rfl (hj i)
    · simp [jointEquiv_apply, Fin.append_right]

private theorem agreeOff_blockEmb_jointEquiv (v w p : ℕ)
    (a₁ a₂ : Fin v → Bool) (b₁ b₂ : Fin w → Bool) (c₁ c₂ : Fin p → Bool) :
    (∀ j, (¬ ∃ i, blockEmb v (Nat.add_assoc v w p).ge i = j) →
      jointEquiv v w p ((a₁, b₁), c₁) j = jointEquiv v w p ((a₂, b₂), c₂) j) ↔ a₁ = a₂ := by
  constructor
  · intro h
    funext i
    have hi := h (Fin.castAdd p (Fin.castAdd w i)) fun ⟨k, hk⟩ => by
      have hv : (k : ℕ) + v = (i : ℕ) := by simpa [blockEmb_apply_val] using congrArg Fin.val hk
      omega
    simpa [jointEquiv_apply, Fin.append_left] using hi
  · rintro rfl j hj
    have hjv : j.val < v := by
      by_contra hge
      have hlt : j.val - v < w + p := by omega
      exact hj ⟨⟨j.val - v, hlt⟩, Fin.ext (by simp [blockEmb_apply_val]; omega)⟩
    rw [show j = Fin.castAdd p (Fin.castAdd w ⟨j.val, hjv⟩) from Fin.ext (by simp)]
    simp only [jointEquiv_apply, Fin.append_left]

private theorem reindexVec_unitaryLeft_circuit {v w p : ℕ} (C : Circuit (v + w))
    (ψ : EuclideanSpace ℂ (((Fin v → Bool) × (Fin w → Bool)) × (Fin p → Bool))) :
    reindexVec (jointEquiv v w p)
        (unitaryEquiv (unitaryLeft (τ := Fin p → Bool)
          (reindexUnitary (Fin.appendEquiv v w).symm C.matrix)) ψ) =
      (C.mapWires (Fin.castAddEmb p)).eval (reindexVec (jointEquiv v w p) ψ) := by
  have hmat :
      reindexUnitary (jointEquiv v w p)
          (unitaryLeft (τ := Fin p → Bool) (reindexUnitary (Fin.appendEquiv v w).symm C.matrix)) =
        (C.mapWires (Fin.castAddEmb p)).matrix := by
    apply Subtype.ext
    ext y z
    obtain ⟨⟨⟨a₁, b₁⟩, c₁⟩, rfl⟩ := (jointEquiv v w p).surjective y
    obtain ⟨⟨⟨a₂, b₂⟩, c₂⟩, rfl⟩ := (jointEquiv v w p).surjective z
    rw [reindexUnitary_coe, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      unitaryLeft, kronUnitary_coe, kroneckerMap_apply, reindexUnitary_coe, Matrix.submatrix_apply,
      Equiv.symm_symm, OneMemClass.coe_one, Matrix.one_apply, Circuit.matrix_mapWires,
      if_congr (agreeOff_castAdd_jointEquiv v w p a₁ a₂ b₁ b₂ c₁ c₂) rfl rfl,
      jointEquiv_comp_castAdd, jointEquiv_comp_castAdd]
    by_cases hc : c₁ = c₂ <;> simp [hc, Fin.appendEquiv]
  rw [Circuit.eval, ← hmat, unitaryEquiv_reindexUnitary, LinearIsometryEquiv.symm_apply_apply]

private theorem reindexVec_unitaryRight_gate {v w p : ℕ} (G : Gate (w + p))
    (ψ : EuclideanSpace ℂ (((Fin v → Bool) × (Fin w → Bool)) × (Fin p → Bool))) :
    reindexVec (jointEquiv v w p)
        (unitaryEquiv (unitaryRight (ι := Fin v → Bool)
          (reindexUnitary (Fin.appendEquiv w p).symm G)) ψ) =
      (PlacedGate.mk (w + p) G (blockEmb v (Nat.add_assoc v w p).ge)).eval
        (reindexVec (jointEquiv v w p) ψ) := by
  have hmat :
      reindexUnitary (jointEquiv v w p)
          (unitaryRight (ι := Fin v → Bool) (reindexUnitary (Fin.appendEquiv w p).symm G)) =
        (PlacedGate.mk (w + p) G (blockEmb v (Nat.add_assoc v w p).ge)).matrix := by
    apply Subtype.ext
    ext y z
    obtain ⟨⟨⟨a₁, b₁⟩, c₁⟩, rfl⟩ := (jointEquiv v w p).surjective y
    obtain ⟨⟨⟨a₂, b₂⟩, c₂⟩, rfl⟩ := (jointEquiv v w p).surjective z
    rw [reindexUnitary_coe, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      unitaryRight, reindexUnitary_coe, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply, kronUnitary_coe, kroneckerMap_apply, OneMemClass.coe_one,
      Matrix.one_apply, reindexUnitary_coe, Matrix.submatrix_apply, Equiv.symm_symm,
      PlacedGate.matrix_apply,
      if_congr (agreeOff_blockEmb_jointEquiv v w p a₁ a₂ b₁ b₂ c₁ c₂) rfl rfl,
      jointEquiv_comp_blockEmb, jointEquiv_comp_blockEmb]
    by_cases ha : a₁ = a₂ <;> simp [ha, Fin.appendEquiv]
  rw [PlacedGate.eval, ← hmat, unitaryEquiv_reindexUnitary, LinearIsometryEquiv.symm_apply_apply]

/-- Compile a uniform interactive verifier `V` on a fixed input word `x` into an even-message
finite-dimensional `QIPVerifier (2 * (V.exchangeTurns x.length).length)` over qubit basis states. -/
noncomputable def toQIPVerifier (V : UniformInteractiveVerifier) (x : List Bool) :
    QIPVerifier (2 * (V.exchangeTurns x.length).length)
      (Fin (V.privateWidth x.length) → Bool) (Fin (V.messageWidth x.length) → Bool) where
  v0 := inputState (V.privateWidth x.length) x
  m0 := fun _ => false
  acc := accepting (V.privateWidth x.length)
  step i :=
    reindexUnitary (Fin.appendEquiv (V.privateWidth x.length) (V.messageWidth x.length)).symm
      (Circuit.ofPhaseCodes (V.privateWidth x.length + V.messageWidth x.length)
        (if h : i.val < (V.exchangeTurns x.length).length then
          (V.exchangeTurns x.length)[i.val]'h
        else
          V.finalTurn x.length)).matrix

@[simp] theorem toQIPVerifier_v0 (V : UniformInteractiveVerifier) (x : List Bool) :
    (V.toQIPVerifier x).v0 = inputState (V.privateWidth x.length) x := by rfl

@[simp] theorem toQIPVerifier_m0 (V : UniformInteractiveVerifier) (x : List Bool) :
    (V.toQIPVerifier x).m0 = fun _ => false := by rfl

@[simp] theorem toQIPVerifier_acc (V : UniformInteractiveVerifier) (x : List Bool) :
    (V.toQIPVerifier x).acc = accepting (V.privateWidth x.length) := by rfl

theorem toQIPVerifier_step_lt (V : UniformInteractiveVerifier) (x : List Bool)
    (i : Fin (2 * (V.exchangeTurns x.length).length / 2 + 1))
    (hi : i.val < (V.exchangeTurns x.length).length) :
    (V.toQIPVerifier x).step i =
      reindexUnitary (Fin.appendEquiv (V.privateWidth x.length) (V.messageWidth x.length)).symm
        (Circuit.ofPhaseCodes (V.privateWidth x.length + V.messageWidth x.length)
          ((V.exchangeTurns x.length)[i.val]'hi)).matrix := by
  simp only [toQIPVerifier, hi, ↓reduceDIte]

theorem toQIPVerifier_step_last (V : UniformInteractiveVerifier) (x : List Bool) :
    (V.toQIPVerifier x).step
        ⟨(V.exchangeTurns x.length).length,
          by rw [Nat.mul_div_right _ two_pos]; exact lt_add_one _⟩ =
      reindexUnitary (Fin.appendEquiv (V.privateWidth x.length) (V.messageWidth x.length)).symm
        (Circuit.ofPhaseCodes (V.privateWidth x.length + V.messageWidth x.length)
          (V.finalTurn x.length)).matrix := by
  simp only [toQIPVerifier, lt_irrefl, ↓reduceDIte]

/-- Translate a `p`-qubit prover strategy `strategy : V.Strategy x.length p` into a
`UnitaryProver` for `V.toQIPVerifier x` on private register `Fin p → Bool`. -/
noncomputable def toUnitaryProver (V : UniformInteractiveVerifier) (x : List Bool) {p : ℕ}
    (strategy : V.Strategy x.length p) :
    UnitaryProver (V.toQIPVerifier x) (Fin p → Bool) where
  p0 := fun _ => false
  initState := ket (fun _ => false, fun _ => false)
  norm_initState := norm_ket _
  turn t :=
    reindexUnitary (Fin.appendEquiv (V.messageWidth x.length) p).symm
      (strategy (t.cast (Nat.mul_div_right _ two_pos)))

@[simp] theorem toUnitaryProver_p0 (V : UniformInteractiveVerifier) (x : List Bool) {p : ℕ}
    (strategy : V.Strategy x.length p) :
    (V.toUnitaryProver x strategy).p0 = fun _ => false := by rfl

@[simp] theorem toUnitaryProver_turn (V : UniformInteractiveVerifier) (x : List Bool) {p : ℕ}
    (strategy : V.Strategy x.length p)
    (t : Fin (2 * (V.exchangeTurns x.length).length / 2)) :
    (V.toUnitaryProver x strategy).turn t =
      reindexUnitary (Fin.appendEquiv (V.messageWidth x.length) p).symm
        (strategy (t.cast (Nat.mul_div_right _ two_pos))) := by rfl

private theorem jointEquiv_inputState (V : UniformInteractiveVerifier) (x : List Bool) (p : ℕ) :
    jointEquiv (V.privateWidth x.length) (V.messageWidth x.length) p
        ((inputState (V.privateWidth x.length) x, fun _ => false), fun _ => false) =
      inputState (V.privateWidth x.length + V.messageWidth x.length + p) x := by
  have hle : x.length ≤ V.privateWidth x.length := V.le_privateWidth x.length
  funext j
  refine Fin.addCases (fun a => ?_) (fun c => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun b => ?_) a
    · simp [jointEquiv_apply, Fin.append_left, inputState]
    · simp [jointEquiv_apply, Fin.append_left, Fin.append_right, inputState,
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : x.length ≤ V.privateWidth x.length + b.val)]
  · simp [jointEquiv_apply, Fin.append_right, inputState, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : x.length ≤ V.privateWidth x.length +
        V.messageWidth x.length + c.val)]

private theorem toQIPVerifier_step_eq (V : UniformInteractiveVerifier) (x : List Bool)
    (i : Fin (2 * (V.exchangeTurns x.length).length / 2 + 1)) :
    (V.toQIPVerifier x).step i =
      reindexUnitary (Fin.appendEquiv (V.privateWidth x.length) (V.messageWidth x.length)).symm
        (Circuit.ofPhaseCodes (V.privateWidth x.length + V.messageWidth x.length)
          (if h : i.val < (V.exchangeTurns x.length).length then
            (V.exchangeTurns x.length)[i.val]'h
          else
            V.finalTurn x.length)).matrix := rfl

private theorem stateAfter_toUnitaryProver (V : UniformInteractiveVerifier) (x : List Bool)
    {p : ℕ} (strategy : V.Strategy x.length p) :
    let n := x.length
    let r := (V.exchangeTurns n).length
    let vTurn : List PhaseGateCode → Circuit (V.privateWidth n + V.messageWidth n + p) :=
      fun gs => (Circuit.ofPhaseCodes _ gs).mapWires (V.verifierWires n p)
    let rounds : List (Circuit (V.privateWidth n + V.messageWidth n + p)) :=
      List.ofFn fun i : Fin r =>
        vTurn (V.exchangeTurns n)[i] ++ [⟨_, strategy i, V.proverWires n p⟩]
    ∀ (t : ℕ) (ht : t ≤ 2 * r / 2),
      reindexVec (jointEquiv (V.privateWidth n) (V.messageWidth n) p)
          ((V.toUnitaryProver x strategy).stateAfter t ht) =
        Circuit.run
          ((rounds.take t).flatten ++
            vTurn (if h : t < r then (V.exchangeTurns n)[t]'h else V.finalTurn n))
          (inputState (V.privateWidth n + V.messageWidth n + p) x) := by
  intro n r vTurn rounds t ht
  have hr : 2 * r / 2 = r := Nat.mul_div_right r two_pos
  have hinit :
      reindexVec (jointEquiv (V.privateWidth n) (V.messageWidth n) p)
          (V.toUnitaryProver x strategy).initVec =
        ket (inputState (V.privateWidth n + V.messageWidth n + p) x) := by
    have hmod : (2 * (V.exchangeTurns x.length).length) % 2 ≠ 1 := by omega
    rw [UnitaryProver.initVec, ite_eq_right hmod, toQIPVerifier_v0, toQIPVerifier_m0,
      toUnitaryProver_p0, reindexVec_ket, jointEquiv_inputState]
  induction t with
  | zero =>
    rw [UnitaryProver.stateAfter, toQIPVerifier_step_eq, List.take_zero, List.flatten_nil,
      List.nil_append, Circuit.run, ← hinit]
    exact reindexVec_unitaryLeft_circuit _ _
  | succ t ih =>
    have ht_lt : t < r := by omega
    have htake : (rounds.take (t + 1)).flatten =
        (rounds.take t).flatten ++ vTurn (V.exchangeTurns n)[t] ++
          [⟨_, strategy ⟨t, ht_lt⟩, V.proverWires n p⟩] := by
      have ht_len : t < rounds.length := by simp [rounds, ht_lt]
      rw [List.take_succ_eq_append_getElem ht_len, List.flatten_append, List.flatten_singleton]
      simp [rounds, List.append_assoc]
    rw [UnitaryProver.stateAfter, toQIPVerifier_step_eq, reindexVec_unitaryLeft_circuit,
      toUnitaryProver_turn, reindexVec_unitaryRight_gate, ih (Nat.le_of_succ_le ht), htake]
    simp only [ht_lt, ↓reduceDIte, Circuit.run, Circuit.eval_append, Circuit.eval_cons,
      Circuit.eval_nil]
    rfl

/-- **Exact simulation (uniform strategy → finite-dimensional unitary prover)**:
`V.toUnitaryProver x strategy` achieves the exact same acceptance probability as `strategy`. -/
theorem acceptProb_toUnitaryProver (V : UniformInteractiveVerifier) (x : List Bool) {p : ℕ}
    (strategy : V.Strategy x.length p) :
    (V.toUnitaryProver x strategy).acceptProb = V.acceptProb x strategy := by
  have hfinal := stateAfter_toUnitaryProver V x strategy _ le_rfl
  dsimp only at hfinal
  rw [List.take_of_length_le (List.length_ofFn.trans_le (by omega)), dite_eq_right (by omega)]
    at hfinal
  change reindexVec _ (V.toUnitaryProver x strategy).finalState =
    (V.interaction x.length strategy).run _ at hfinal
  rw [UnitaryProver.acceptProb, acceptProbVec, acceptProb_eq_measureProb, ← hfinal,
    ← filter_univ_mem (accepting _), measureProb_reindexVec]
  refine congrArg _ (filter_congr fun ⟨⟨a, b⟩, c⟩ _ => ?_)
  have hv : 0 < V.privateWidth x.length := V.privateWidth_pos x.length
  rw [toQIPVerifier_acc]
  change a ∈ accepting _ ↔ _
  rw [mem_accepting hv, mem_accepting (by omega),
    show (⟨0, by omega⟩ : Fin (V.privateWidth x.length + V.messageWidth x.length + p)) =
      Fin.castAdd p (Fin.castAdd (V.messageWidth x.length) ⟨0, hv⟩) from rfl,
    jointEquiv_apply, Fin.append_left, Fin.append_left]

/-- Two unitary provers for an even-message verifier with identical `p0` and `turn`s have the
exact same acceptance probability. -/
private theorem acceptProb_eq_of_even {r : ℕ} {VReg MReg PReg : Type*}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    [Fintype PReg] [DecidableEq PReg] {W : QIPVerifier (2 * r) VReg MReg}
    {P₁ P₂ : UnitaryProver W PReg} (hp0 : P₁.p0 = P₂.p0) (hturn : P₁.turn = P₂.turn) :
    P₁.acceptProb = P₂.acceptProb := by
  have hmod : (2 * r) % 2 ≠ 1 := by omega
  have hstate : ∀ (t : ℕ) (ht : t ≤ 2 * r / 2), P₁.stateAfter t ht = P₂.stateAfter t ht :=
    Nat.rec (fun _ => by
        simp only [UnitaryProver.stateAfter, UnitaryProver.initVec, hmod, ↓reduceIte, hp0])
      fun t ih ht => by
        rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter,
          ih (Nat.le_of_succ_le ht), hturn]
  simp only [UnitaryProver.acceptProb, UnitaryProver.finalState, hstate]

/-- **Exact simulation (finite-dimensional unitary prover → uniform strategy)**: every
`UnitaryProver (V.toQIPVerifier x) PReg` on any finite private register `PReg` with
`Fintype.card PReg ≤ 2 ^ p` is matched in exact acceptance probability by a `p`-qubit strategy
`V.Strategy x.length p`. -/
theorem exists_strategy_of_unitaryProver (V : UniformInteractiveVerifier) (x : List Bool)
    {PReg : Type*} [Fintype PReg] [DecidableEq PReg]
    (P : UnitaryProver (V.toQIPVerifier x) PReg) {p : ℕ} (hp : Fintype.card PReg ≤ 2 ^ p) :
    ∃ strategy : V.Strategy x.length p, V.acceptProb x strategy = P.acceptProb := by
  have hcard : Fintype.card PReg ≤ Fintype.card (Fin p → Bool) := by
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hp
  let e₀ : PReg ↪ (Fin p → Bool) :=
    (Fintype.equivFin PReg).toEmbedding.trans
      ((Fin.castLEEmb hcard).trans (Fintype.equivFin (Fin p → Bool)).symm.toEmbedding)
  let e : PReg ↪ (Fin p → Bool) :=
    e₀.trans (Equiv.swap (e₀ P.p0) (fun _ => false)).toEmbedding
  have hep0 : e P.p0 = fun _ => false := Equiv.swap_apply_left (e₀ P.p0) (fun _ => false)
  let P' : UnitaryProver (V.toQIPVerifier x) (Fin p → Bool) := embedUnitaryProver e P
  let strategy : V.Strategy x.length p := fun i =>
    reindexUnitary (Fin.appendEquiv (V.messageWidth x.length) p)
      (P'.turn (i.cast (Nat.mul_div_right _ two_pos).symm))
  refine ⟨strategy, ?_⟩
  rw [← acceptProb_toUnitaryProver V x strategy]
  refine (acceptProb_eq_of_even ?_ ?_).trans (acceptProb_embedUnitaryProver e P)
  · simp [embedUnitaryProver, hep0]
  · funext t
    apply Subtype.ext
    ext ⟨m₁, q₁⟩ ⟨m₂, q₂⟩
    simp only [toUnitaryProver_turn, strategy, reindexUnitary_coe, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.symm_apply_apply]
    rfl

/-! ### Bounded qubit workspace, CPTP equivalence, and optimal values -/

/-- Explicit qubit count sufficient for a prover private register to simulate every arbitrary
finite-dimensional unitary or CPTP prover strategy against `V` on inputs of length `n`. -/
@[expose] def boundedProverQubits (V : UniformInteractiveVerifier) (n : ℕ) : ℕ :=
  V.privateWidth n + V.messageWidth n + Nat.clog 2 ((V.exchangeTurns n).length + 1) + 2

/-- `2 ^ V.boundedProverQubits x.length` dominates `boundedProverDim (V.toQIPVerifier x) + 1`. -/
theorem boundedProverDim_toQIPVerifier_succ_le (V : UniformInteractiveVerifier) (x : List Bool) :
    boundedProverDim (V.toQIPVerifier x) + 1 ≤ 2 ^ V.boundedProverQubits x.length := by
  let n := x.length
  let v := V.privateWidth n
  let w := V.messageWidth n
  let r := (V.exchangeTurns n).length
  let c := Nat.clog 2 (r + 1)
  have hclog : r + 1 ≤ 2 ^ c := Nat.le_pow_clog (by decide) (r + 1)
  have h1 : 2 * (r + 1) * 2 ^ v * 2 ^ w ≤ 2 ^ (v + w + c + 1) := by
    calc 2 * (r + 1) * 2 ^ v * 2 ^ w
        ≤ 2 * 2 ^ c * 2 ^ v * 2 ^ w := by gcongr
      _ = 2 ^ (v + w + c + 1) := by
          rw [pow_succ', pow_add, pow_add]
          ring
  have h2 : 2 ≤ 2 ^ (v + w + c + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (v + w + c + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcard_v : Fintype.card (Fin v → Bool) = 2 ^ v := by simp
  have hcard_w : Fintype.card (Fin w → Bool) = 2 ^ w := by simp
  change 2 * (2 * r / 2 + 1) * Fintype.card (Fin v → Bool) * Fintype.card (Fin w → Bool) + 1 + 1 ≤
    2 ^ (v + w + c + 2)
  rw [Nat.mul_div_right r two_pos, hcard_v, hcard_w]
  calc 2 * (r + 1) * 2 ^ v * 2 ^ w + 1 + 1
      = 2 * (r + 1) * 2 ^ v * 2 ^ w + 2 := by omega
    _ ≤ 2 ^ (v + w + c + 1) + 2 ^ (v + w + c + 1) := Nat.add_le_add h1 h2
    _ = 2 ^ (v + w + c + 2) := by rw [← two_mul, mul_comm, ← pow_succ]

/-- The explicit bounded prover qubit count `V.boundedProverQubits` is polynomially bounded in the
input length. -/
theorem polynomiallyBounded_boundedProverQubits (V : UniformInteractiveVerifier) :
    Cslib.PolynomiallyBounded V.boundedProverQubits := by
  have hv : Cslib.PolynomiallyBounded V.privateWidth := by
    simpa [Turing.MultiTapeTM.encUnary_apply] using
      V.computableInPolyTime_privateWidth.polynomiallyBounded_length_unary
  have hw : Cslib.PolynomiallyBounded V.messageWidth := by
    simpa [Turing.MultiTapeTM.encUnary_apply] using
      V.computableInPolyTime_messageWidth.polynomiallyBounded_length_unary
  have hr_enc : Cslib.PolynomiallyBounded fun n =>
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList encPhaseGateCode)
        (V.exchangeTurns n)).length :=
    V.computableInPolyTime_exchangeTurns.polynomiallyBounded_length_unary
  have hle (n : ℕ) : V.boundedProverQubits n ≤
      V.privateWidth n + V.messageWidth n +
        (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList encPhaseGateCode)
          (V.exchangeTurns n)).length + 3 := by
    have hlen : (V.exchangeTurns n).length ≤
        (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList encPhaseGateCode)
          (V.exchangeTurns n)).length :=
      Cslib.Encoding.length_le_length_encList _ _
    have hclog : Nat.clog 2 ((V.exchangeTurns n).length + 1) ≤ (V.exchangeTurns n).length + 1 :=
      Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold boundedProverQubits
    omega
  have hpoly : Turing.MultiTapeTM.PolyBounded id V.boundedProverQubits := by growth_poly
  exact hpoly.polynomiallyBounded

/-- The set of acceptance probabilities achievable by finite-dimensional unitary provers against
`V.toQIPVerifier x` coincides with the set achievable by `V.Strategy`. -/
theorem unitaryAcceptProbs_toQIPVerifier (V : UniformInteractiveVerifier) (x : List Bool) :
    unitaryAcceptProbs (V.toQIPVerifier x) =
      {q | ∃ (p : ℕ) (strategy : V.Strategy x.length p), V.acceptProb x strategy = q} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro q ⟨d, P, rfl⟩
    have hcard : Fintype.card (Fin (d + 1)) ≤ 2 ^ Nat.clog 2 (d + 1) := by
      simpa using Nat.le_pow_clog (by decide) (d + 1)
    obtain ⟨strategy, hacc⟩ := exists_strategy_of_unitaryProver V x P hcard
    exact ⟨Nat.clog 2 (d + 1), strategy, hacc⟩
  · rintro q ⟨p, strategy, rfl⟩
    rw [← acceptProb_toUnitaryProver V x strategy]
    exact acceptProb_mem_unitaryAcceptProbs (V.toQIPVerifier x) (V.toUnitaryProver x strategy)

/-- The set of acceptance probabilities achievable by general CPTP-channel provers against
`V.toQIPVerifier x` coincides with the set achievable by `V.Strategy`. -/
theorem channelAcceptProbs_toQIPVerifier (V : UniformInteractiveVerifier) (x : List Bool) :
    channelAcceptProbs (V.toQIPVerifier x) =
      {q | ∃ (p : ℕ) (strategy : V.Strategy x.length p), V.acceptProb x strategy = q} :=
  (channelAcceptProbs_eq_unitaryAcceptProbs (V.toQIPVerifier x)).trans
    (unitaryAcceptProbs_toQIPVerifier V x)

/-- `qipUnitaryValue (V.toQIPVerifier x)` equals the supremum of `V.acceptProb x strategy` over all
finite-width prover strategies. -/
theorem qipUnitaryValue_toQIPVerifier (V : UniformInteractiveVerifier) (x : List Bool) :
    qipUnitaryValue (V.toQIPVerifier x) =
      sSup {q | ∃ (p : ℕ) (strategy : V.Strategy x.length p), V.acceptProb x strategy = q} :=
  congrArg sSup (unitaryAcceptProbs_toQIPVerifier V x)

/-- `qipChannelValue (V.toQIPVerifier x)` equals the supremum of `V.acceptProb x strategy` over all
finite-width prover strategies. -/
theorem qipChannelValue_toQIPVerifier (V : UniformInteractiveVerifier) (x : List Bool) :
    qipChannelValue (V.toQIPVerifier x) =
      sSup {q | ∃ (p : ℕ) (strategy : V.Strategy x.length p), V.acceptProb x strategy = q} :=
  (qipValue_channel_eq_unitary (V.toQIPVerifier x)).trans (qipUnitaryValue_toQIPVerifier V x)

/-- Every prover strategy is bounded above in acceptance probability by
`qipUnitaryValue (V.toQIPVerifier x)`. -/
theorem acceptProb_le_qipUnitaryValue_toQIPVerifier (V : UniformInteractiveVerifier)
    (x : List Bool) {p : ℕ} (strategy : V.Strategy x.length p) :
    V.acceptProb x strategy ≤ qipUnitaryValue (V.toQIPVerifier x) := by
  rw [← acceptProb_toUnitaryProver V x strategy]
  exact acceptProb_le_qipUnitaryValue (V.toQIPVerifier x) (V.toUnitaryProver x strategy)

/-- Soundness threshold equivalence: `qipUnitaryValue (V.toQIPVerifier x) ≤ s` iff every prover
strategy on every finite private-qubit width is accepted with probability at most `s`. -/
theorem qipUnitaryValue_toQIPVerifier_le_iff (V : UniformInteractiveVerifier) (x : List Bool)
    {s : ℝ} :
    qipUnitaryValue (V.toQIPVerifier x) ≤ s ↔
      ∀ (p : ℕ) (strategy : V.Strategy x.length p), V.acceptProb x strategy ≤ s := by
  constructor
  · intro h p strategy
    exact (acceptProb_le_qipUnitaryValue_toQIPVerifier V x strategy).trans h
  · intro h
    rw [qipUnitaryValue_le_iff]
    intro d P
    have hcard : Fintype.card (Fin (d + 1)) ≤ 2 ^ Nat.clog 2 (d + 1) := by
      simpa using Nat.le_pow_clog (by decide) (d + 1)
    obtain ⟨strategy, hacc⟩ := exists_strategy_of_unitaryProver V x P hcard
    exact hacc ▸ h (Nat.clog 2 (d + 1)) strategy

/-- **Bounded-qubit workspace simulation for strategies** ([KitaevWatrous2000], [Watrous2008]):
every prover strategy on an arbitrary private width `p` is matched in exact acceptance probability
by a strategy on `V.boundedProverQubits x.length` private qubits. -/
theorem exists_bounded_strategy (V : UniformInteractiveVerifier) (x : List Bool) {p : ℕ}
    (strategy : V.Strategy x.length p) :
    ∃ strategy' : V.Strategy x.length (V.boundedProverQubits x.length),
      V.acceptProb x strategy' = V.acceptProb x strategy := by
  obtain ⟨P, hP⟩ := exists_bounded_unitaryProver (V.toQIPVerifier x) (V.toUnitaryProver x strategy)
  obtain ⟨strategy', hs'⟩ := exists_strategy_of_unitaryProver V x P
    (by simpa using boundedProverDim_toQIPVerifier_succ_le V x)
  exact ⟨strategy', hs'.trans (hP.trans (acceptProb_toUnitaryProver V x strategy))⟩

/-- **Bounded-qubit simulation of general CPTP-channel provers** ([KitaevWatrous2000],
[Watrous2008]): every `ChannelProver (V.toQIPVerifier x) PReg` is matched in exact acceptance
probability by a strategy on `V.boundedProverQubits x.length` private qubits. -/
theorem exists_bounded_strategy_of_channelProver (V : UniformInteractiveVerifier) (x : List Bool)
    {PReg : Type*} [Fintype PReg] [DecidableEq PReg]
    (P : ChannelProver (V.toQIPVerifier x) PReg) :
    ∃ strategy : V.Strategy x.length (V.boundedProverQubits x.length),
      V.acceptProb x strategy = P.acceptProb := by
  obtain ⟨_, _, _, _, P₁, hP₁⟩ := exists_unitaryProver_of_channelProver (V.toQIPVerifier x) P
  obtain ⟨P₂, hP₂⟩ := exists_bounded_unitaryProver (V.toQIPVerifier x) P₁
  obtain ⟨strategy, hs⟩ := exists_strategy_of_unitaryProver V x P₂
    (by simpa using boundedProverDim_toQIPVerifier_succ_le V x)
  exact ⟨strategy, hs.trans (hP₂.trans hP₁)⟩

/-- **Optimal-strategy attainment**: some strategy on `V.boundedProverQubits x.length` private
qubits attains `qipUnitaryValue (V.toQIPVerifier x)` exactly. -/
theorem exists_optimal_strategy (V : UniformInteractiveVerifier) (x : List Bool) :
    ∃ strategy : V.Strategy x.length (V.boundedProverQubits x.length),
      V.acceptProb x strategy = qipUnitaryValue (V.toQIPVerifier x) := by
  obtain ⟨P, hP⟩ := exists_optimal_unitaryProver (V.toQIPVerifier x)
  obtain ⟨strategy, hs⟩ := exists_strategy_of_unitaryProver V x P
    (by simpa using boundedProverDim_toQIPVerifier_succ_le V x)
  exact ⟨strategy, hs.trans hP⟩

end UniformInteractiveVerifier

end Cslib.Quantum

/-! ### Characterizations of `PromiseQIP` and `QIP` -/

namespace Cslib.Complexity

open Cslib.Quantum

variable {α : Type} {enc : α ↪ List Bool}

/-- `PromiseQIP` is unchanged when prover private workspaces are restricted to the explicit
polynomially bounded width `V.boundedProverQubits (enc a).length`. -/
theorem mem_PromiseQIP_iff_boundedProverQubits {X : PromiseProblem α} :
    X ∈ PromiseQIP enc ↔
      ∃ V : UniformInteractiveVerifier,
        (∀ a ∈ X.yes, ∃ strategy : V.Strategy (enc a).length (V.boundedProverQubits (enc a).length),
          2 / 3 ≤ V.acceptProb (enc a) strategy) ∧
        (∀ a ∈ X.no, ∀ strategy : V.Strategy (enc a).length (V.boundedProverQubits (enc a).length),
          V.acceptProb (enc a) strategy ≤ 1 / 3) := by
  constructor
  · rintro ⟨V, hyes, hno⟩
    refine ⟨V, fun a ha => ?_, fun a ha s => hno a ha _ s⟩
    obtain ⟨_, s, hs⟩ := hyes a ha
    obtain ⟨s', hs'⟩ := V.exists_bounded_strategy (enc a) s
    exact ⟨s', hs'.symm ▸ hs⟩
  · rintro ⟨V, hyes, hno⟩
    refine ⟨V, fun a ha => ?_, fun a ha _ s => ?_⟩
    · obtain ⟨s, hs⟩ := hyes a ha
      exact ⟨V.boundedProverQubits (enc a).length, s, hs⟩
    · obtain ⟨s', hs'⟩ := V.exists_bounded_strategy (enc a) s
      exact hs' ▸ hno a ha s'

/-- Exact characterization of `PromiseQIP` in terms of `qipUnitaryValue (V.toQIPVerifier (enc a))`
(using optimal-strategy attainment on yes-instances). -/
theorem mem_PromiseQIP_iff_qipUnitaryValue {X : PromiseProblem α} :
    X ∈ PromiseQIP enc ↔
      ∃ V : UniformInteractiveVerifier,
        (∀ a ∈ X.yes, 2 / 3 ≤ qipUnitaryValue (V.toQIPVerifier (enc a))) ∧
        (∀ a ∈ X.no, qipUnitaryValue (V.toQIPVerifier (enc a)) ≤ 1 / 3) := by
  constructor
  · rintro ⟨V, hyes, hno⟩
    refine ⟨V, fun a ha => ?_, fun a ha =>
      (V.qipUnitaryValue_toQIPVerifier_le_iff (enc a)).mpr (hno a ha)⟩
    obtain ⟨_, s, hs⟩ := hyes a ha
    exact hs.trans (V.acceptProb_le_qipUnitaryValue_toQIPVerifier (enc a) s)
  · rintro ⟨V, hyes, hno⟩
    refine ⟨V, fun a ha => ?_, fun a ha =>
      (V.qipUnitaryValue_toQIPVerifier_le_iff (enc a)).mp (hno a ha)⟩
    obtain ⟨s, hs⟩ := V.exists_optimal_strategy (enc a)
    exact ⟨V.boundedProverQubits (enc a).length, s, hs.symm ▸ hyes a ha⟩

/-- Exact characterization of `PromiseQIP` in terms of general CPTP-channel prover optimal values
`qipChannelValue (V.toQIPVerifier (enc a))`. -/
theorem mem_PromiseQIP_iff_qipChannelValue {X : PromiseProblem α} :
    X ∈ PromiseQIP enc ↔
      ∃ V : UniformInteractiveVerifier,
        (∀ a ∈ X.yes, 2 / 3 ≤ qipChannelValue (V.toQIPVerifier (enc a))) ∧
        (∀ a ∈ X.no, qipChannelValue (V.toQIPVerifier (enc a)) ≤ 1 / 3) := by
  rw [mem_PromiseQIP_iff_qipUnitaryValue]
  simp_rw [qipValue_channel_eq_unitary]

/-- Language-level bounded-qubit characterization of `QIP`. -/
theorem mem_QIP_iff_boundedProverQubits {A : Set α} :
    A ∈ QIP enc ↔
      ∃ V : UniformInteractiveVerifier,
        (∀ a ∈ A, ∃ strategy : V.Strategy (enc a).length (V.boundedProverQubits (enc a).length),
          2 / 3 ≤ V.acceptProb (enc a) strategy) ∧
        (∀ a ∉ A, ∀ strategy : V.Strategy (enc a).length (V.boundedProverQubits (enc a).length),
          V.acceptProb (enc a) strategy ≤ 1 / 3) :=
  mem_PromiseQIP_iff_boundedProverQubits

/-- Language-level `qipUnitaryValue` characterization of `QIP`. -/
theorem mem_QIP_iff_qipUnitaryValue {A : Set α} :
    A ∈ QIP enc ↔
      ∃ V : UniformInteractiveVerifier,
        (∀ a ∈ A, 2 / 3 ≤ qipUnitaryValue (V.toQIPVerifier (enc a))) ∧
        (∀ a ∉ A, qipUnitaryValue (V.toQIPVerifier (enc a)) ≤ 1 / 3) :=
  mem_PromiseQIP_iff_qipUnitaryValue

/-- Language-level `qipChannelValue` characterization of `QIP`. -/
theorem mem_QIP_iff_qipChannelValue {A : Set α} :
    A ∈ QIP enc ↔
      ∃ V : UniformInteractiveVerifier,
        (∀ a ∈ A, 2 / 3 ≤ qipChannelValue (V.toQIPVerifier (enc a))) ∧
        (∀ a ∉ A, qipChannelValue (V.toQIPVerifier (enc a)) ≤ 1 / 3) :=
  mem_PromiseQIP_iff_qipChannelValue

end Cslib.Complexity
