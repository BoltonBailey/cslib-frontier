/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Polar
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Tactic.SumRing

/-!
# Purification of QIP Provers and Bounded Workspace Reduction

This module proves that general completely-positive trace-preserving (`CPTP`) prover strategies in
an `m`-message quantum interactive proof (`QIP`) protocol can be purified to unitary provers with
identical acceptance probability, and that the prover's private workspace can be compressed to an
explicit finite dimension depending only on the verifier ([KitaevWatrous2000], [Watrous2008],
[Watrous2018], [Naimark1940]).

## Main definitions

* `Cslib.Quantum.boundedProverDim`: explicit upper bound on the prover private register dimension
  needed to simulate any unitary prover interacting with a fixed verifier `V`.

## Main results

* `Cslib.Quantum.CPTPChannel.krausCount_pos`: every CPTP channel on a nonempty space has at least
  one Kraus operator.
* `Cslib.Quantum.stinespring_dilation`: every CPTP channel admits a unitary Stinespring dilation
  with an ancilla of size `Φ.krausCount` initialized in `|0⟩`.
* `Cslib.Quantum.exists_unitaryProver_of_channelProver`: every CPTP-channel prover is simulated
  with exact acceptance probability by a finite-dimensional unitary prover.
* `Cslib.Quantum.exists_bounded_unitaryProver`: every unitary prover is simulated with exact
  acceptance probability by a unitary prover on `Fin (boundedProverDim V + 1)`.
* `Cslib.Quantum.channelAcceptProbs_eq_unitaryAcceptProbs`,
  `Cslib.Quantum.unitaryAcceptProbs_eq_bounded`,
  `Cslib.Quantum.qipValue_channel_eq_unitary`,
  `Cslib.Quantum.qipValue_channel_eq_unitary_bounded`: equality of achievable acceptance sets and
  optimal `QIP` values across general CPTP, arbitrary unitary, and bounded-workspace unitary
  provers.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
* [M. A. Naimark, *Spectral functions of a symmetric operator*][Naimark1940]
-/

public section

namespace Cslib.Quantum

open Finset Matrix
open Cslib.ForMathlib.Matrix (exists_unitary_extension)
open scoped Kronecker InnerProductSpace ComplexOrder

/-! ### Stinespring dilation of CPTP channels -/

section Stinespring

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

namespace CPTPChannel

/-- Every CPTP channel on a nonempty input space has at least one Kraus operator. -/
theorem krausCount_pos [Nonempty ι₁] (Φ : CPTPChannel ι₁ ι₂) : 0 < Φ.krausCount := by
  by_contra h
  obtain ⟨i⟩ := ‹Nonempty ι₁›
  have htp := congrFun (congrFun Φ.isTracePreserving i) i
  have : IsEmpty (Fin Φ.krausCount) := Nat.eq_zero_of_not_pos h ▸ Fin.isEmpty
  simp at htp

end CPTPChannel

/-- Construction of a Stinespring unitary extending the Kraus isometry
`W (i, j) i' = Φ.kraus j i i'` at ancilla index `0`. -/
private theorem exists_stinespring_unitary [Nonempty ι₁] (Φ : CPTPChannel ι₁ ι₁) :
    ∃ U : unitaryGroup (ι₁ × Fin Φ.krausCount) ℂ,
      ∀ (p : ι₁ × Fin Φ.krausCount) (i' : ι₁),
        (U : Matrix (ι₁ × Fin Φ.krausCount) (ι₁ × Fin Φ.krausCount) ℂ)
          p (i', (⟨0, Φ.krausCount_pos⟩ : Fin Φ.krausCount)) = Φ.kraus p.snd p.fst i' := by
  let W : Matrix (ι₁ × Fin Φ.krausCount) ι₁ ℂ := fun p i' => Φ.kraus p.snd p.fst i'
  have hW : Wᴴ * W = 1 := by
    ext i₁' i₂'
    have htp := congrFun (congrFun Φ.isTracePreserving i₁') i₂'
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply] at htp ⊢
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← htp]
  obtain ⟨U, hU, hUcol⟩ := exists_unitary_extension W hW
    (j := fun i : ι₁ => (i, (⟨0, Φ.krausCount_pos⟩ : Fin Φ.krausCount)))
    fun _ _ h => congrArg Prod.fst h
  exact ⟨⟨U, hU⟩, hUcol⟩

/-- **Stinespring dilation** ([Watrous2018], [Naimark1940]): every CPTP channel
`Φ` on a nonempty finite-dimensional space `ℂ^ι₁` is realized by tensoring with a fixed ancilla
state `|0⟩`, applying a unitary `U` on `ℂ^{ι₁ × Fin Φ.krausCount}`, and tracing out the
ancilla. -/
theorem stinespring_dilation [Nonempty ι₁] (Φ : CPTPChannel ι₁ ι₁) :
    ∃ U : unitaryGroup (ι₁ × Fin Φ.krausCount) ℂ,
      ∀ ρ : Matrix ι₁ ι₁ ℂ,
        partialTraceRight
          ((U : Matrix (ι₁ × Fin Φ.krausCount) (ι₁ × Fin Φ.krausCount) ℂ) *
            (ρ ⊗ₖ pureState (ket (⟨0, Φ.krausCount_pos⟩ : Fin Φ.krausCount))) *
            (U : Matrix (ι₁ × Fin Φ.krausCount) (ι₁ × Fin Φ.krausCount) ℂ)ᴴ) = Φ.apply ρ := by
  obtain ⟨U, hUcol⟩ := exists_stinespring_unitary Φ
  refine ⟨U, fun ρ => ?_⟩
  ext i₁' i₂'
  simp only [partialTraceRight_apply, CPTPChannel.apply, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, pureState_apply, ket_apply, conjTranspose_apply,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    sum_ite_irrel, sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hUcol]

end Stinespring

/-! ### Purification of density matrices and CPTP-channel provers -/

section PurifyChannelProver

variable {m : ℕ} {VReg MReg PReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg]

/-- Reduced density matrix on `(VReg × MReg) × PReg` obtained by tracing out an environment
register `Env` from a pure state on `(VReg × MReg) × (PReg × Env)`. -/
private noncomputable def reducedSystemDensity {Env : Type*} [Fintype Env]
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × Env))) :
    Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ :=
  partialTraceRight (pureState (reindexVec (Equiv.prodAssoc (VReg × MReg) PReg Env).symm ψ))

omit [DecidableEq VReg] [DecidableEq MReg] [DecidableEq PReg] in
private theorem reducedSystemDensity_apply {Env : Type*} [Fintype Env]
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × Env)))
    (x y : (VReg × MReg) × PReg) :
    reducedSystemDensity ψ x y =
      ∑ env : Env, ψ.ofLp (x.fst, (x.snd, env)) * star (ψ.ofLp (y.fst, (y.snd, env))) := by
  simp only [reducedSystemDensity, partialTraceRight_apply, pureState_apply, reindexVec_apply,
    Equiv.symm_symm, Equiv.prodAssoc_apply]

private theorem acceptProbVec_eq_acceptProbDensity_reduced {Env : Type*} [Fintype Env]
    (acc : Finset VReg)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × Env))) :
    acceptProbVec acc ψ = acceptProbDensity acc (reducedSystemDensity ψ) := by
  classical
  have hptr : partialTraceRight (reducedSystemDensity ψ) = partialTraceRight (pureState ψ) := by
    ext vm₁ vm₂
    simp [partialTraceRight_apply, reducedSystemDensity_apply, Fintype.sum_prod_type]
  rw [← acceptProbDensity_pureState, acceptProbDensity_eq_partialTrace,
    acceptProbDensity_eq_partialTrace, hptr]

private theorem reducedSystemDensity_unitaryLeft {Env : Type*} [Fintype Env] [DecidableEq Env]
    (U : unitaryGroup (VReg × MReg) ℂ)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × Env))) :
    reducedSystemDensity (unitaryEquiv (unitaryLeft (τ := PReg × Env) U) ψ) =
      (unitaryLeft (τ := PReg) U : Matrix _ _ ℂ) * reducedSystemDensity ψ *
        (unitaryLeft (τ := PReg) U : Matrix _ _ ℂ)ᴴ := by
  ext ⟨vm₁, p₁⟩ ⟨vm₂, p₂⟩
  simp only [reducedSystemDensity_apply, unitaryEquiv_apply, unitaryLeft, kronUnitary_coe,
    OneMemClass.coe_one, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, apply_ite star, star_zero,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    star_sum, star_mul']
  sum_ring

/-- Split a dependent tuple `g : (s : α) → β s` into its value at `t` and its restriction to
`{s // s ≠ t}`. -/
private def piSplitEquiv {α : Type*} [DecidableEq α] (β : α → Type*) (t : α) :
    β t × ((s : {s : α // s ≠ t}) → β s.val) ≃ ((s : α) → β s) where
  toFun p s := if hs : s = t then hs ▸ p.fst else p.snd ⟨s, hs⟩
  invFun g := (g t, fun s => g s.val)
  left_inv p := by
    rcases p with ⟨a, rest⟩
    apply Prod.ext
    · simp only [↓reduceDIte]
    · funext s
      simp only [s.property, ↓reduceDIte]
  right_inv g := by
    funext s
    by_cases hs : s = t
    · subst hs
      simp only [↓reduceDIte]
    · simp only [hs, ↓reduceDIte]

/-- Ancilla tuple storing the Stinespring environment register for every prover turn. -/
private abbrev PurifyTurnAnc {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg) : Type :=
  (t : Fin (m / 2)) → Fin (P.turn t).krausCount

/-- Combined purification environment: initial-state purification ancilla paired with turn
ancillas. -/
private abbrev PurifyEnv (V : QIPVerifier m VReg MReg) (P : ChannelProver V PReg) :=
  (MReg × PReg) × PurifyTurnAnc P

/-- All-zero reference state of the turn ancilla registers. -/
private def purifyTurnZero {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg) :
    PurifyTurnAnc P :=
  have : Nonempty (MReg × PReg) := ⟨(V.m0, P.p0)⟩
  fun t => ⟨0, (P.turn t).krausCount_pos⟩

/-- Equivalence isolating `(MReg × PReg) × Fin (P.turn t).krausCount` inside
`MReg × (PReg × PurifyEnv V P)`. -/
private def purifyTurnEquiv {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg)
    (t : Fin (m / 2)) :
    (((MReg × PReg) × Fin (P.turn t).krausCount) ×
      ((MReg × PReg) × ((s : {s : Fin (m / 2) // s ≠ t}) → Fin (P.turn s.val).krausCount))) ≃
    (MReg × (PReg × PurifyEnv V P)) where
  toFun x :=
    (x.fst.fst.fst, (x.fst.fst.snd, (x.snd.fst,
      piSplitEquiv (fun s : Fin (m / 2) => Fin (P.turn s).krausCount) t
        (x.fst.snd, x.snd.snd))))
  invFun y :=
    (((y.fst, y.snd.fst), y.snd.snd.snd t),
      (y.snd.snd.fst, fun s => y.snd.snd.snd s.val))
  left_inv x := by
    rcases x with ⟨⟨⟨m₁, p⟩, a⟩, ⟨eInit, rest⟩⟩
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
    · simp only [piSplitEquiv, Equiv.coe_fn_mk, ↓reduceDIte]
    · funext s
      simp only [piSplitEquiv, Equiv.coe_fn_mk, s.property, ↓reduceDIte]
  right_inv y := by
    rcases y with ⟨m₁, p, eInit, g⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    exact (piSplitEquiv (fun s : Fin (m / 2) => Fin (P.turn s).krausCount) t).right_inv g

/-- Fresh-ancilla support condition: turn ancillas `s ≥ k` are still in `|0⟩`. -/
private def FreshAnc {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg) (k : ℕ)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × PurifyEnv V P))) : Prop :=
  ∀ (vm : VReg × MReg) (p : PReg) (eInit : MReg × PReg) (g : PurifyTurnAnc P),
    (∃ s : Fin (m / 2), k ≤ s.val ∧ g s ≠ purifyTurnZero P s) →
      ψ.ofLp (vm, (p, (eInit, g))) = 0

private theorem freshAnc_unitaryLeft {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg)
    (k : ℕ) (U : unitaryGroup (VReg × MReg) ℂ)
    {ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × PurifyEnv V P))}
    (hF : FreshAnc P k ψ) :
    FreshAnc P k (unitaryEquiv (unitaryLeft (τ := PReg × PurifyEnv V P) U) ψ) := by
  intro vm p eInit g hne
  simp only [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact Finset.sum_eq_zero fun v' _ => Finset.sum_eq_zero fun m' _ => by
    rw [hF (v', m') p eInit g hne, mul_zero]

/-- Initial purified prover state embedding `ψInit` with fresh turn ancillas. -/
private noncomputable def purifyInitState {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg)
    (ψInit : EuclideanSpace ℂ ((MReg × PReg) × (MReg × PReg))) :
    EuclideanSpace ℂ (MReg × (PReg × PurifyEnv V P)) :=
  WithLp.toLp 2 fun x =>
    if x.snd.snd.snd = purifyTurnZero P then ψInit.ofLp ((x.fst, x.snd.fst), x.snd.snd.fst) else 0

private theorem norm_purifyInitState {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg)
    {ψInit : EuclideanSpace ℂ ((MReg × PReg) × (MReg × PReg))} (hnorm : ‖ψInit‖ = 1) :
    ‖purifyInitState P ψInit‖ = 1 := by
  have hsq : ‖purifyInitState P ψInit‖ ^ 2 = 1 ^ 2 := by
    rw [← hnorm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [purifyInitState, Fintype.sum_prod_type, apply_ite norm, norm_zero,
      apply_ite (· ^ 2), zero_pow two_ne_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp hsq

/-- Explicit coordinate formula for a Stinespring-dilated prover turn acting on a `FreshAnc P t`
state. -/
private theorem stinespringTurn_apply {V : QIPVerifier m VReg MReg} (P : ChannelProver V PReg)
    (t : Fin (m / 2))
    (U : unitaryGroup ((MReg × PReg) × Fin (P.turn t).krausCount) ℂ)
    (hU : ∀ (p : (MReg × PReg) × Fin (P.turn t).krausCount) (x : MReg × PReg),
      (U : Matrix _ _ ℂ) p (x, purifyTurnZero P t) = (P.turn t).kraus p.snd p.fst x)
    {ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × PurifyEnv V P))} (hF : FreshAnc P t.val ψ)
    (v : VReg) (m₁ : MReg) (p : PReg) (eInit : MReg × PReg) (g : PurifyTurnAnc P) :
    (unitaryEquiv
        (unitaryRight (ι := VReg) (reindexUnitary (purifyTurnEquiv P t) (kronUnitary U 1))) ψ).ofLp
        ((v, m₁), (p, (eInit, g))) =
      ∑ m' : MReg, ∑ p' : PReg,
        (P.turn t).kraus (g t) (m₁, p) (m', p') *
          ψ.ofLp ((v, m'), (p', (eInit,
            piSplitEquiv (fun s : Fin (m / 2) => Fin (P.turn s).krausCount) t
              (purifyTurnZero P t, fun s => g s.val)))) := by
  let eSplit := piSplitEquiv (fun s : Fin (m / 2) => Fin (P.turn s).krausCount) t
  let rest : (s : {s : Fin (m / 2) // s ≠ t}) → Fin (P.turn s.val).krausCount := fun s => g s.val
  have hsplit_eq (a : Fin (P.turn t).krausCount)
      (rest' : (s : {s : Fin (m / 2) // s ≠ t}) → Fin (P.turn s.val).krausCount) :
      eSplit (a, rest') t = a ∧
        (fun s : {s : Fin (m / 2) // s ≠ t} => eSplit (a, rest') s.val) = rest' :=
    ⟨congrArg Prod.fst (eSplit.left_inv _), congrArg Prod.snd (eSplit.left_inv _)⟩
  simp only [unitaryEquiv_apply, unitaryRight, reindexUnitary_coe, kronUnitary_coe,
    OneMemClass.coe_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, submatrix_apply,
    kroneckerMap_apply, Matrix.one_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
    purifyTurnEquiv, Equiv.coe_fn_symm_mk, ite_mul, one_mul, zero_mul, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun m' _ => sum_congr rfl fun p' _ => ?_
  rw [Finset.sum_eq_single_of_mem eInit.1 (mem_univ _) fun e1' _ h =>
      Finset.sum_eq_zero fun e2' _ => Finset.sum_eq_zero fun g' _ => by
        simp [show eInit ≠ (e1', e2') from fun he => h (congrArg Prod.fst he).symm],
    Finset.sum_eq_single_of_mem eInit.2 (mem_univ _) fun e2' _ h =>
      Finset.sum_eq_zero fun g' _ => by
        simp [show eInit ≠ (eInit.1, e2') from fun he => h (congrArg Prod.snd he).symm],
    ← eSplit.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem (purifyTurnZero P t) (mem_univ _) fun a _ ha =>
      Finset.sum_eq_zero fun rest' _ => by
        rw [hF (v, m') p' eInit _ ⟨t, le_rfl, (hsplit_eq a rest').1.symm ▸ ha⟩, mul_zero],
    Finset.sum_eq_single_of_mem rest (mem_univ _) fun rest' _ h => by
      simp [hsplit_eq, rest, h.symm]]
  simp [hsplit_eq, rest, hU, eSplit]

/-- Initial purified state has fresh ancillas and reproduces `P.initMatrix` after tracing out the
environment. -/
private theorem freshAnc_and_reduced_purifyInit {V : QIPVerifier m VReg MReg}
    (P : ChannelProver V PReg)
    {ψInit : EuclideanSpace ℂ ((MReg × PReg) × (MReg × PReg))}
    (hψInit_norm : ‖ψInit‖ = 1) (hψInit_ptr : partialTraceRight (pureState ψInit) = P.initDensity)
    (turnU : Fin (m / 2) → unitaryGroup (MReg × (PReg × PurifyEnv V P)) ℂ) :
    let P_pur : UnitaryProver V (PReg × PurifyEnv V P) :=
      { p0 := (P.p0, ((V.m0, P.p0), purifyTurnZero P))
        initState := purifyInitState P ψInit
        norm_initState := norm_purifyInitState P hψInit_norm
        turn := turnU }
    FreshAnc P 0 P_pur.initVec ∧ reducedSystemDensity P_pur.initVec = P.initMatrix := by
  intro P_pur
  constructor
  · intro ⟨v, m₁⟩ p eInit g ⟨s, _, hs⟩
    have hgne : g ≠ purifyTurnZero P := fun h => hs (congrFun h s)
    unfold UnitaryProver.initVec
    split_ifs
    · simp [reindexVec_apply, prodState_apply, P_pur, purifyInitState, hgne]
    · simp [ket_apply, P_pur, hgne]
  · ext ⟨⟨v₁, m₁⟩, p₁⟩ ⟨⟨v₂, m₂⟩, p₂⟩
    rw [reducedSystemDensity_apply]
    unfold UnitaryProver.initVec ChannelProver.initMatrix
    split_ifs
    · have hptr_ij := congrFun (congrFun hψInit_ptr (m₁, p₁)) (m₂, p₂)
      simp only [partialTraceRight_apply, pureState_apply] at hptr_ij
      simp only [reindexVec_apply, prodState_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
        P_pur, purifyInitState, submatrix_apply, kroneckerMap_apply, pureState_apply,
        Fintype.sum_prod_type, apply_ite star, star_zero, mul_ite, ite_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← hptr_ij, star_mul']
      sum_ring
    · simp only [ket_apply, pureState_apply, P_pur, Prod.mk.injEq, ite_and, apply_ite star,
        star_one, star_zero, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Rearrangement of the environment sum for one Kraus operator acting on a purified pure state. -/
private theorem sum_kraus_env_rearrange {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (K₁ K₂ : α → ℂ) (a₁ a₂ : α → β → γ → ℂ) :
    (∑ e : β, ∑ r : γ, (∑ x : α, K₁ x * a₁ x e r) * star (∑ y : α, K₂ y * a₂ y e r)) =
      ∑ y : α, (∑ x : α, K₁ x * (∑ e : β, ∑ r : γ, a₁ x e r * star (a₂ y e r))) * star (K₂ y) := by
  simp only [star_sum, star_mul']
  sum_ring

/-- A Stinespring-dilated prover turn advances `FreshAnc` from `t` to `t + 1` and induces the
lifted CPTP channel `P.turn t` on the reduced density matrix. -/
private theorem reducedSystemDensity_stinespringTurn {V : QIPVerifier m VReg MReg}
    (P : ChannelProver V PReg) (t : Fin (m / 2))
    (U : unitaryGroup ((MReg × PReg) × Fin (P.turn t).krausCount) ℂ)
    (hU : ∀ (p : (MReg × PReg) × Fin (P.turn t).krausCount) (x : MReg × PReg),
      (U : Matrix _ _ ℂ) p (x, purifyTurnZero P t) = (P.turn t).kraus p.snd p.fst x)
    {ψ : EuclideanSpace ℂ ((VReg × MReg) × (PReg × PurifyEnv V P))} (hF : FreshAnc P t.val ψ) :
    let ψ' := unitaryEquiv
      (unitaryRight (ι := VReg) (reindexUnitary (purifyTurnEquiv P t) (kronUnitary U 1))) ψ
    FreshAnc P (t.val + 1) ψ' ∧
      reducedSystemDensity ψ' =
        (CPTPChannel.liftRight VReg MReg PReg (P.turn t)).apply (reducedSystemDensity ψ) := by
  intro ψ'
  let eSplit := piSplitEquiv (fun s : Fin (m / 2) => Fin (P.turn s).krausCount) t
  let Rest := (s : {s : Fin (m / 2) // s ≠ t}) → Fin (P.turn s.val).krausCount
  constructor
  · intro ⟨v, m₁⟩ p eInit g ⟨s, hs_ge, hs_ne⟩
    rw [stinespringTurn_apply P t U hU hF v m₁ p eInit g]
    exact Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun p' _ => by
      rw [hF (v, m') p' eInit _ ⟨s, Nat.le_of_succ_le hs_ge, by
        simpa only [eSplit, piSplitEquiv, Equiv.coe_fn_mk, show s ≠ t from fun h => by omega,
          ↓reduceDIte] using hs_ne⟩, mul_zero]
  · ext ⟨⟨v₁, m₁⟩, p₁⟩ ⟨⟨v₂, m₂⟩, p₂⟩
    have hinner_eq (mp₁ mp₂ : MReg × PReg) :
        (∑ eInit : MReg × PReg, ∑ rest : Rest,
          ψ.ofLp ((v₁, mp₁.fst), (mp₁.snd, (eInit, eSplit (purifyTurnZero P t, rest)))) *
            star (ψ.ofLp ((v₂, mp₂.fst), (mp₂.snd, (eInit, eSplit (purifyTurnZero P t, rest)))))) =
        reducedSystemDensity ψ ((v₁, mp₁.fst), mp₁.snd) ((v₂, mp₂.fst), mp₂.snd) := by
      symm
      rw [reducedSystemDensity_apply, Fintype.sum_prod_type]
      refine sum_congr rfl fun eInit _ => ?_
      rw [← eSplit.sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single_of_mem (purifyTurnZero P t) (mem_univ _) fun j' _ hj' =>
          Finset.sum_eq_zero fun rest _ => by
            rw [hF (v₁, mp₁.fst) mp₁.snd eInit _ ⟨t, le_rfl, by
              simpa only [eSplit, piSplitEquiv, Equiv.coe_fn_mk, ↓reduceDIte] using hj'⟩,
              zero_mul]]
    have hstep (v : VReg) (m₁ : MReg) (p : PReg) (eInit : MReg × PReg) (j) (rest : Rest) :
        ψ'.ofLp ((v, m₁), (p, (eInit, eSplit (j, rest)))) =
          ∑ mp : MReg × PReg, (P.turn t).kraus j (m₁, p) mp *
            ψ.ofLp ((v, mp.fst), (mp.snd, (eInit, eSplit (purifyTurnZero P t, rest)))) := by
      rw [stinespringTurn_apply P t U hU hF v m₁ p eInit (eSplit (j, rest)),
        show eSplit (j, rest) t = j from congrArg Prod.fst (eSplit.left_inv (j, rest)),
        show (fun s : {s : Fin (m / 2) // s ≠ t} => eSplit (j, rest) s.val) = rest from
          congrArg Prod.snd (eSplit.left_inv (j, rest)), Fintype.sum_prod_type]
    rw [reducedSystemDensity_apply, Fintype.sum_prod_type]
    conv_lhs =>
      arg 2
      ext eInit
      rw [← eSplit.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs =>
      simp only [CPTPChannel.apply, CPTPChannel.liftRight, CPTPChannel.reindex,
        CPTPChannel.tensorIdLeft, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, kroneckerMap_apply,
        Matrix.one_apply, conjTranspose_apply, ite_mul, one_mul, zero_mul, apply_ite star,
        star_zero, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
        ↓reduceIte]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [hstep]
    rw [sum_kraus_env_rearrange]
    refine (sum_congr rfl fun mp₂ _ => congrArg (· * _)
      (sum_congr rfl fun mp₁ _ => congrArg (_ * ·) (hinner_eq mp₁ mp₂))).trans ?_
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      congrArg (· * _) (Fintype.sum_prod_type _)

/-- **Purification of CPTP-channel provers** ([KitaevWatrous2000], [Watrous2008]): every
general CPTP-channel prover `P` interacting with `V` is simulated with identical acceptance
probability by a finite-dimensional unitary prover `P'`. -/
theorem exists_unitaryProver_of_channelProver
    (V : QIPVerifier m VReg MReg) (P : ChannelProver V PReg) :
    ∃ (PReg' : Type) (_ : Fintype PReg') (_ : DecidableEq PReg') (_ : Nonempty PReg')
      (P' : UnitaryProver V PReg'), P'.acceptProb = P.acceptProb := by
  classical
  have : Nonempty (MReg × PReg) := ⟨(V.m0, P.p0)⟩
  obtain ⟨ψInit, hψInit_norm, hψInit_ptr⟩ := exists_purification P.isDensity_init
  choose Uturn hUturn using fun t : Fin (m / 2) => exists_stinespring_unitary (P.turn t)
  let turnU (t : Fin (m / 2)) : unitaryGroup (MReg × (PReg × PurifyEnv V P)) ℂ :=
    reindexUnitary (purifyTurnEquiv P t) (kronUnitary (Uturn t) 1)
  let P_pur : UnitaryProver V (PReg × PurifyEnv V P) :=
    { p0 := (P.p0, ((V.m0, P.p0), purifyTurnZero P))
      initState := purifyInitState P ψInit
      norm_initState := norm_purifyInitState P hψInit_norm
      turn := turnU }
  have hInv : ∀ (k : ℕ) (hk : k ≤ m / 2),
      FreshAnc P k (P_pur.stateAfter k hk) ∧
        reducedSystemDensity (P_pur.stateAfter k hk) = P.densityAfter k hk :=
    Nat.rec (fun _ => by
      obtain ⟨hF0, hR0⟩ := freshAnc_and_reduced_purifyInit P hψInit_norm hψInit_ptr turnU
      exact ⟨freshAnc_unitaryLeft P 0 _ hF0, by
        rw [UnitaryProver.stateAfter, ChannelProver.densityAfter,
          reducedSystemDensity_unitaryLeft, hR0]⟩)
      fun t ih ht => by
        obtain ⟨hFt, hRt⟩ := ih (Nat.le_of_succ_le ht)
        obtain ⟨hFt', hRt'⟩ :=
          reducedSystemDensity_stinespringTurn P ⟨t, ht⟩ (Uturn ⟨t, ht⟩) (hUturn ⟨t, ht⟩) hFt
        exact ⟨freshAnc_unitaryLeft P (t + 1) _ hFt', by
          rw [UnitaryProver.stateAfter, ChannelProver.densityAfter,
            reducedSystemDensity_unitaryLeft]
          exact congrArg (fun ρ => _ * ρ * _) (hRt'.trans (congrArg _ hRt))⟩
  let e := Fintype.equivFin (PReg × PurifyEnv V P)
  refine ⟨Fin (Fintype.card (PReg × PurifyEnv V P)), inferInstance, inferInstance,
    ⟨e P_pur.p0⟩, P_pur.reindex e, (P_pur.acceptProb_reindex e).trans ?_⟩
  unfold UnitaryProver.acceptProb UnitaryProver.finalState
    ChannelProver.acceptProb ChannelProver.finalDensity
  rw [acceptProbVec_eq_acceptProbDensity_reduced, (hInv (m / 2) le_rfl).right]

end PurifyChannelProver

/-! ### Dimension bound on unitary prover private registers -/

section BoundedWorkspace

variable {m : ℕ} {VReg MReg PReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg]

/-- Explicit upper bound on the prover private register dimension needed to simulate any unitary
prover interacting with `V`: one dimension for `|p0⟩` plus one slice per verifier-message basis
state across the initial state and every intermediate verifier/prover step. -/
@[expose] def boundedProverDim (_V : QIPVerifier m VReg MReg) : ℕ :=
  2 * (m / 2 + 1) * Fintype.card VReg * Fintype.card MReg + 1

/-- Prover-register slice of a joint state `ψ` on `(VReg × MReg) × PReg` at verifier-message
basis index `vm`. -/
private noncomputable def proverSlice (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg))
    (vm : VReg × MReg) : EuclideanSpace ℂ PReg :=
  WithLp.toLp 2 fun p => ψ.ofLp (vm, p)

private theorem proverSlice_unitaryLeft (U : unitaryGroup (VReg × MReg) ℂ)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) (vm : VReg × MReg) :
    proverSlice (unitaryEquiv (unitaryLeft (τ := PReg) U) ψ) vm =
      ∑ vm' : VReg × MReg, (U : Matrix _ _ ℂ) vm vm' • proverSlice ψ vm' := by
  ext p
  simp only [proverSlice, unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq MReg] in
private theorem sum_filter_acc_eq {α : Type*} [Fintype α]
    (acc : Finset VReg) (φ : EuclideanSpace ℂ ((VReg × MReg) × α)) :
    (∑ x ∈ univ.filter (fun x : (VReg × MReg) × α => x.fst.fst ∈ acc), ‖φ.ofLp x‖ ^ 2) =
      ∑ v ∈ acc, ∑ m₁ : MReg, ∑ a : α, ‖φ.ofLp ((v, m₁), a)‖ ^ 2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_rhs => rw [← Finset.univ_inter acc, ← Finset.sum_ite_mem]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

omit [DecidableEq PReg] in
/-- Any submodule `S ⊆ ℂ^PReg` of dimension `≤ D + 1` containing a unit vector `v0` admits a
linear isometry `J : S →ₗᵢ[ℂ] ℂ^{Fin (D + 1)}` mapping `v0` to `|0⟩`. -/
private theorem exists_isometry_mapping_unit_to_ket0
    (S : Submodule ℂ (EuclideanSpace ℂ PReg)) {D : ℕ}
    (hdS : Module.finrank ℂ S ≤ D + 1)
    {v0 : EuclideanSpace ℂ PReg} (hv0_mem : v0 ∈ S) (hv0_norm : ‖v0‖ = 1) :
    ∃ J : S →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (D + 1)), J ⟨v0, hv0_mem⟩ = ket (0 : Fin (D + 1)) := by
  classical
  let QReg := Fin (D + 1)
  let dS : ℕ := Module.finrank ℂ S
  let b := stdOrthonormalBasis ℂ S
  let J0_fun (v : S) : EuclideanSpace ℂ QReg :=
    WithLp.toLp 2 fun k : QReg => if hk : k.val < dS then (b.repr v).ofLp ⟨k.val, hk⟩ else 0
  have hJ0_norm (v : S) : ‖J0_fun v‖ = ‖v‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp <| by
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let emb : Fin dS ↪ QReg := ⟨Fin.castLE hdS, Fin.castLE_injective hdS⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) fun k _ hk => by
          have hnot : ¬ k.val < dS := fun h =>
            hk (Finset.mem_map.mpr ⟨⟨k.val, h⟩, mem_univ _, Fin.ext rfl⟩)
          simp [J0_fun, hnot],
        Finset.sum_map]
      exact sum_congr rfl fun k _ => by simp [J0_fun, emb, k.isLt]
  let J0 : S →ₗᵢ[ℂ] EuclideanSpace ℂ QReg :=
    { toFun := J0_fun
      map_add' := fun u v => PiLp.ext fun k => by
        simp only [J0_fun, PiLp.add_apply, map_add]
        split_ifs <;> simp
      map_smul' := fun c v => PiLp.ext fun k => by
        simp only [J0_fun, PiLp.smul_apply, map_smul, RingHom.id_apply]
        split_ifs <;> simp
      norm_map' := hJ0_norm }
  obtain ⟨U0, hU0⟩ := exists_unitary_of_inner_eq (fun _ : Unit => J0 ⟨v0, hv0_mem⟩)
    (fun _ : Unit => ket (0 : QReg)) fun _ _ => by
      simp [inner_self_eq_norm_sq_to_K, J0.norm_map, hv0_norm, norm_ket]
  exact ⟨(unitaryEquiv U0).toLinearIsometry.comp J0, hU0 ()⟩

/-- Compress a joint state on `(VReg × MReg) × PReg` whose prover slices lie in `S` via a linear
isometry `J : S →ₗᵢ[ℂ] ℂ^QReg`. -/
private noncomputable def compressState {QReg : Type*} [Fintype QReg]
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ QReg)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) (hψ : ∀ vm : VReg × MReg, proverSlice ψ vm ∈ S) :
    EuclideanSpace ℂ ((VReg × MReg) × QReg) :=
  WithLp.toLp 2 fun x => (J ⟨proverSlice ψ x.fst, hψ x.fst⟩).ofLp x.snd

private theorem compressState_unitaryLeft {QReg : Type*} [Fintype QReg] [DecidableEq QReg]
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ QReg)
    (U : unitaryGroup (VReg × MReg) ℂ) (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg))
    (hψ : ∀ vm : VReg × MReg, proverSlice ψ vm ∈ S)
    (hUψ : ∀ vm : VReg × MReg,
      proverSlice (unitaryEquiv (unitaryLeft (τ := PReg) U) ψ) vm ∈ S) :
    compressState J (unitaryEquiv (unitaryLeft (τ := PReg) U) ψ) hUψ =
      unitaryEquiv (unitaryLeft (τ := QReg) U) (compressState J ψ hψ) := by
  ext ⟨vm, q⟩
  have hsub : (⟨proverSlice (unitaryEquiv (unitaryLeft (τ := PReg) U) ψ) vm, hUψ vm⟩ : S) =
      ∑ vm' : VReg × MReg, (U : Matrix _ _ ℂ) vm vm' • (⟨proverSlice ψ vm', hψ vm'⟩ : S) :=
    Subtype.ext (by simpa only [Submodule.coe_sum, SetLike.val_smul] using
      proverSlice_unitaryLeft U ψ vm)
  change (J ⟨proverSlice (unitaryEquiv (unitaryLeft (τ := PReg) U) ψ) vm, hUψ vm⟩).ofLp q = _
  rw [hsub, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte,
    compressState]

omit [Fintype VReg] [DecidableEq VReg] [DecidableEq MReg] [DecidableEq PReg] in
private theorem inner_compressSlice {QReg : Type*} [Fintype QReg]
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ QReg)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) (hψ : ∀ vm : VReg × MReg, proverSlice ψ vm ∈ S)
    (v₁ v₂ : VReg) :
    ⟪(WithLp.toLp 2 fun mq : MReg × QReg =>
        (compressState J ψ hψ).ofLp ((v₁, mq.fst), mq.snd)),
      (WithLp.toLp 2 fun mq : MReg × QReg =>
        (compressState J ψ hψ).ofLp ((v₂, mq.fst), mq.snd))⟫_ℂ =
    ⟪(WithLp.toLp 2 fun mp : MReg × PReg => ψ.ofLp ((v₁, mp.fst), mp.snd)),
      (WithLp.toLp 2 fun mp : MReg × PReg => ψ.ofLp ((v₂, mp.fst), mp.snd))⟫_ℂ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, compressState]
  refine sum_congr rfl fun m₁ _ => ?_
  have hinner (u v : S) :
      ⟪J u, J v⟫_ℂ = ⟪(u : EuclideanSpace ℂ PReg), (v : EuclideanSpace ℂ PReg)⟫_ℂ := by
    simp only [inner_eq_sum_norm_sq_div_four, ← map_add, ← map_sub, ← map_smul, J.norm_map]
    rfl
  simpa only [PiLp.inner_apply, proverSlice] using
    hinner ⟨proverSlice ψ (v₁, m₁), hψ (v₁, m₁)⟩ ⟨proverSlice ψ (v₂, m₁), hψ (v₂, m₁)⟩

/-- A prover turn `U_P` between states with prover slices in `S` lifts to a unitary turn on the
compressed workspace `QReg`. -/
private theorem exists_compressed_turn {QReg : Type*} [Fintype QReg] [DecidableEq QReg]
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ QReg)
    (U_P : unitaryGroup (MReg × PReg) ℂ)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg))
    (hψ : ∀ vm : VReg × MReg, proverSlice ψ vm ∈ S)
    (hφ : ∀ vm : VReg × MReg,
      proverSlice (unitaryEquiv (unitaryRight (ι := VReg) U_P) ψ) vm ∈ S) :
    ∃ U : unitaryGroup (MReg × QReg) ℂ,
      unitaryEquiv (unitaryRight (ι := VReg) U) (compressState J ψ hψ) =
        compressState J (unitaryEquiv (unitaryRight (ι := VReg) U_P) ψ) hφ := by
  let φ := unitaryEquiv (unitaryRight (ι := VReg) U_P) ψ
  have hwP_eq (v : VReg) :
      (WithLp.toLp 2 fun mp : MReg × PReg => φ.ofLp ((v, mp.fst), mp.snd)) =
        unitaryEquiv U_P (WithLp.toLp 2 fun mp : MReg × PReg => ψ.ofLp ((v, mp.fst), mp.snd)) :=
    PiLp.ext fun ⟨m₁, p⟩ => by
      simp only [φ, unitaryEquiv_apply, unitaryRight, reindexUnitary_coe, kronUnitary_coe,
        OneMemClass.coe_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, submatrix_apply,
        kroneckerMap_apply, Matrix.one_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, ite_mul,
        one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  obtain ⟨U, hU⟩ := exists_unitary_of_inner_eq
    (fun v : VReg => WithLp.toLp 2 fun mq : MReg × QReg =>
      (compressState J ψ hψ).ofLp ((v, mq.fst), mq.snd))
    (fun v : VReg => WithLp.toLp 2 fun mq : MReg × QReg =>
      (compressState J φ hφ).ofLp ((v, mq.fst), mq.snd))
    fun v₁ v₂ => by
      rw [inner_compressSlice J ψ hψ, inner_compressSlice J φ hφ, hwP_eq v₁, hwP_eq v₂,
        LinearIsometryEquiv.inner_map_map]
  exact ⟨U, PiLp.ext fun ⟨⟨v, m₁⟩, q⟩ => by
    simpa only [φ, unitaryEquiv_apply, unitaryRight, reindexUnitary_coe, kronUnitary_coe,
      OneMemClass.coe_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, submatrix_apply,
      kroneckerMap_apply, Matrix.one_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, ite_mul,
      one_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte] using
      congrArg (fun x : EuclideanSpace ℂ (MReg × QReg) => x.ofLp (m₁, q)) (hU v)⟩

omit [DecidableEq MReg] [DecidableEq PReg] in
private theorem acceptProbVec_compressState {QReg : Type*} [Fintype QReg]
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ QReg)
    (acc : Finset VReg) (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg))
    (hψ : ∀ vm : VReg × MReg, proverSlice ψ vm ∈ S) :
    acceptProbVec acc (compressState J ψ hψ) = acceptProbVec acc ψ := by
  unfold acceptProbVec measureProb
  rw [sum_filter_acc_eq acc (compressState J ψ hψ), sum_filter_acc_eq acc ψ]
  refine sum_congr rfl fun v _ => sum_congr rfl fun m₁ _ => ?_
  change ∑ q : QReg, ‖(J ⟨proverSlice ψ (v, m₁), hψ (v, m₁)⟩).ofLp q‖ ^ 2 =
    ∑ p : PReg, ‖(proverSlice ψ (v, m₁)).ofLp p‖ ^ 2
  rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, J.norm_map]
  rfl

/-- Compressed initial prover state for a bounded-workspace simulation. -/
private noncomputable def compressInitState {V : QIPVerifier m VReg MReg}
    (P : UnitaryProver V PReg) {D : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (D + 1)))
    (hinit_mem : ∀ vm : VReg × MReg, proverSlice P.initVec vm ∈ S) :
    EuclideanSpace ℂ (MReg × Fin (D + 1)) :=
  if m % 2 = 1 then
    WithLp.toLp 2 fun x =>
      (J ⟨proverSlice P.initVec (V.v0, x.fst), hinit_mem (V.v0, x.fst)⟩).ofLp x.snd
  else
    ket (V.m0, (0 : Fin (D + 1)))

private theorem norm_compressInitState {V : QIPVerifier m VReg MReg}
    (P : UnitaryProver V PReg) {D : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (D + 1)))
    (hinit_mem : ∀ vm : VReg × MReg, proverSlice P.initVec vm ∈ S) :
    ‖compressInitState P J hinit_mem‖ = 1 := by
  unfold compressInitState
  split_ifs with hm
  · exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp <| by
      rw [← P.norm_initState, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_congr rfl fun m₁ _ => ?_
      change ∑ q : Fin (D + 1),
        ‖(J ⟨proverSlice P.initVec (V.v0, m₁), hinit_mem (V.v0, m₁)⟩).ofLp q‖ ^ 2 = _
      rw [← EuclideanSpace.norm_sq_eq, J.norm_map]
      change ‖proverSlice P.initVec (V.v0, m₁)‖ ^ 2 = _
      rw [EuclideanSpace.norm_sq_eq]
      simp [proverSlice, UnitaryProver.initVec, hm, reindexVec_apply, prodState_apply, ket_apply]
  · exact norm_ket _

private theorem initVec_compressProver {V : QIPVerifier m VReg MReg}
    (P : UnitaryProver V PReg) {D : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ PReg)} (J : S →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (D + 1)))
    {hp0_mem : ket P.p0 ∈ S} (hJp0 : J ⟨ket P.p0, hp0_mem⟩ = ket (0 : Fin (D + 1)))
    (hinit_mem : ∀ vm : VReg × MReg, proverSlice P.initVec vm ∈ S)
    (turnQ : Fin (m / 2) → unitaryGroup (MReg × Fin (D + 1)) ℂ) :
    let P' : UnitaryProver V (Fin (D + 1)) :=
      { p0 := (0 : Fin (D + 1))
        initState := compressInitState P J hinit_mem
        norm_initState := norm_compressInitState P J hinit_mem
        turn := turnQ }
    P'.initVec = compressState J P.initVec hinit_mem := by
  intro P'
  ext ⟨⟨v, m₁⟩, q⟩
  change P'.initVec.ofLp ((v, m₁), q) =
    (J ⟨proverSlice P.initVec (v, m₁), hinit_mem (v, m₁)⟩).ofLp q
  have hzero (h : ∀ p, P.initVec.ofLp ((v, m₁), p) = 0) :
      (J ⟨proverSlice P.initVec (v, m₁), hinit_mem (v, m₁)⟩).ofLp q = 0 := by
    rw [show (⟨proverSlice P.initVec (v, m₁), hinit_mem (v, m₁)⟩ : S) = 0 from
      Subtype.ext (PiLp.ext h), map_zero, PiLp.zero_apply]
  by_cases hm : m % 2 = 1
  · by_cases hv : v = V.v0
    · subst hv
      simp [UnitaryProver.initVec, hm, reindexVec_apply, prodState_apply, P', compressInitState,
        ket_apply]
    · rw [hzero fun p => by
        simp [UnitaryProver.initVec, hm, reindexVec_apply, prodState_apply, ket_apply, hv]]
      simp [UnitaryProver.initVec, hm, reindexVec_apply, prodState_apply, P', ket_apply, hv]
  · by_cases hvm : (v, m₁) = (V.v0, V.m0)
    · rw [show (⟨proverSlice P.initVec (v, m₁), hinit_mem (v, m₁)⟩ : S) = ⟨ket P.p0, hp0_mem⟩ from
        Subtype.ext (PiLp.ext fun p => by
          simp [proverSlice, UnitaryProver.initVec, hm, ket_apply, hvm]), hJp0]
      simp [UnitaryProver.initVec, hm, P', ket_apply, hvm]
    · rw [hzero fun p => by simp [UnitaryProver.initVec, hm, ket_apply, hvm]]
      simp [UnitaryProver.initVec, hm, P', ket_apply, hvm]

/-- **Bounded prover workspace** ([KitaevWatrous2000], [Watrous2008]): every unitary prover
interacting with `V` on an arbitrary finite private register `PReg` is simulated with identical
acceptance probability by a unitary prover on `Fin (boundedProverDim V + 1)`. -/
theorem exists_bounded_unitaryProver
    (V : QIPVerifier m VReg MReg) (P : UnitaryProver V PReg) :
    ∃ P' : UnitaryProver V (Fin (boundedProverDim V + 1)), P'.acceptProb = P.acceptProb := by
  classical
  let afterTurn (t : Fin (m / 2)) :=
    unitaryEquiv (unitaryRight (ι := VReg) (P.turn t)) (P.stateAfter t.val (Nat.le_of_lt t.isLt))
  let Idx := Unit ⊕ (VReg × MReg) ⊕ (Fin (m / 2 + 1) × (VReg × MReg)) ⊕
    (Fin (m / 2) × (VReg × MReg))
  let gen : Idx → EuclideanSpace ℂ PReg
    | Sum.inl () => ket P.p0
    | Sum.inr (Sum.inl vm) => proverSlice P.initVec vm
    | Sum.inr (Sum.inr (Sum.inl (t, vm))) =>
        proverSlice (P.stateAfter t.val (Nat.le_of_lt_succ t.isLt)) vm
    | Sum.inr (Sum.inr (Sum.inr (t, vm))) => proverSlice (afterTurn t) vm
  let S := Submodule.span ℂ (Set.range gen)
  have hgen (idx : Idx) : gen idx ∈ S := Submodule.subset_span (Set.mem_range_self idx)
  have hinit_mem (vm) : proverSlice P.initVec vm ∈ S := hgen (Sum.inr (Sum.inl vm))
  have hstate_mem (t : ℕ) (ht : t ≤ m / 2) (vm) : proverSlice (P.stateAfter t ht) vm ∈ S :=
    hgen (Sum.inr (Sum.inr (Sum.inl (⟨t, Nat.lt_succ_of_le ht⟩, vm))))
  have hafter_mem (t) (vm) : proverSlice (afterTurn t) vm ∈ S :=
    hgen (Sum.inr (Sum.inr (Sum.inr (t, vm))))
  have hdS_le : Module.finrank ℂ S ≤ boundedProverDim V + 1 := by
    have hfin := finrank_span_le_card (R := ℂ) (M := EuclideanSpace ℂ PReg) (s := Set.range gen)
    rw [Set.toFinset_range] at hfin
    exact hfin.trans ((Finset.card_image_le.trans_eq (by
      simp only [Idx, boundedProverDim, Finset.card_univ, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_prod, Fintype.card_fin]
      ring)).trans (Nat.le_succ _))
  obtain ⟨J, hJp0⟩ :=
    exists_isometry_mapping_unit_to_ket0 S hdS_le (hgen (Sum.inl ())) (norm_ket P.p0)
  choose turnQ hturnQ using fun t : Fin (m / 2) =>
    exists_compressed_turn J (P.turn t) (P.stateAfter t.val (Nat.le_of_lt t.isLt))
      (hstate_mem t.val (Nat.le_of_lt t.isLt)) (hafter_mem t)
  let P' : UnitaryProver V (Fin (boundedProverDim V + 1)) :=
    { p0 := 0
      initState := compressInitState P J hinit_mem
      norm_initState := norm_compressInitState P J hinit_mem
      turn := turnQ }
  have hstate_eq : ∀ (t : ℕ) (ht : t ≤ m / 2),
      P'.stateAfter t ht = compressState J (P.stateAfter t ht) (hstate_mem t ht) :=
    Nat.rec (fun ht => by
      rw [UnitaryProver.stateAfter, initVec_compressProver P J hJp0 hinit_mem turnQ,
        ← compressState_unitaryLeft J _ _ hinit_mem (hstate_mem 0 ht)]
      rfl)
      fun t ih ht => by
        rw [UnitaryProver.stateAfter, ih (Nat.le_of_succ_le ht),
          show unitaryEquiv (unitaryRight (ι := VReg) (P'.turn ⟨t, ht⟩)) _ = _ from hturnQ ⟨t, ht⟩,
          ← compressState_unitaryLeft J _ _ (hafter_mem ⟨t, ht⟩) (hstate_mem (t + 1) ht)]
        rfl
  exact ⟨P', by
    unfold UnitaryProver.acceptProb UnitaryProver.finalState
    rw [hstate_eq (m / 2) le_rfl, acceptProbVec_compressState]⟩

end BoundedWorkspace

/-! ### Equality of CPTP, unitary, and bounded-workspace QIP values -/

section ValueEquivalence

variable {m : ℕ} {VReg MReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- The set of acceptance probabilities achievable by general CPTP-channel provers coincides with
the set achievable by unitary provers ([KitaevWatrous2000], [Watrous2008]). -/
theorem channelAcceptProbs_eq_unitaryAcceptProbs (V : QIPVerifier m VReg MReg) :
    channelAcceptProbs V = unitaryAcceptProbs V := by
  refine Set.Subset.antisymm ?_ (unitaryAcceptProbs_subset_channelAcceptProbs V)
  rintro p ⟨d, P, rfl⟩
  obtain ⟨PReg', _, _, _, P', hP'⟩ := exists_unitaryProver_of_channelProver V P
  exact hP' ▸ acceptProb_mem_unitaryAcceptProbs V P'

/-- The set of acceptance probabilities achievable by arbitrary finite-dimensional unitary provers
coincides with the set achievable using private register `Fin (boundedProverDim V + 1)`. -/
theorem unitaryAcceptProbs_eq_bounded (V : QIPVerifier m VReg MReg) :
    unitaryAcceptProbs V = unitaryAcceptProbsBounded V (boundedProverDim V) :=
  Set.Subset.antisymm (fun _ ⟨_, P, h⟩ => h ▸ exists_bounded_unitaryProver V P)
    (unitaryAcceptProbsBounded_subset V (boundedProverDim V))

/-- Optimal `QIP` acceptance value over general CPTP-channel provers equals the optimal value over
unitary provers ([KitaevWatrous2000], [Watrous2008]). -/
theorem qipValue_channel_eq_unitary (V : QIPVerifier m VReg MReg) :
    qipChannelValue V = qipUnitaryValue V :=
  congrArg sSup (channelAcceptProbs_eq_unitaryAcceptProbs V)

/-- Optimal `QIP` acceptance value over general CPTP-channel provers equals the optimal value over
unitary provers with bounded private register `Fin (boundedProverDim V + 1)`
([KitaevWatrous2000], [Watrous2008]). -/
theorem qipValue_channel_eq_unitary_bounded (V : QIPVerifier m VReg MReg) :
    qipChannelValue V = qipUnitaryValueBounded V (boundedProverDim V) :=
  congrArg sSup
    ((channelAcceptProbs_eq_unitaryAcceptProbs V).trans (unitaryAcceptProbs_eq_bounded V))

end ValueEquivalence

end Cslib.Quantum
