/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ParallelRepetition.AnalyticalNorm.Basic
public import CslibFrontier.Computability.PCP.ParallelRepetition.AnalyticalNorm.Contraction
public import CslibFrontier.Computability.PCP.ParallelRepetition.Projection
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.Matrix.Spectrum

import CslibFrontier.Foundations.LinearAlgebra.Matrix.SingularValueWeyl
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytical `(2 → (2, ∞))` Norm Multiplicativity and Parallel Repetition

This module re-exports the core definitions, exact tensor multiplicativity, and unconditional
Dinur–Steurer contraction of
`CslibFrontier/Computability/PCP/ParallelRepetition/AnalyticalNorm/Basic.lean` and
`CslibFrontier/Computability/PCP/ParallelRepetition/AnalyticalNorm/Contraction.lean`, and adds
the exact spectral characterization `‖G‖² = max_σ (|V| / |U|) · λ_max(T_σ T_σᵀ)` together with
the canonical bridge to `Cslib.PCP.TwoProverGame` and
`Cslib.PCP.ParallelRepetition.IsProjectionGame`, following [Dinur and Steurer][DinurSteurer2014].

## Main definitions

* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.assignMatrix`: assignment matrix `T_σ` for a
  left assignment `σ : U → A`.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.toTwoProverGame`: canonical embedding into
  `Cslib.PCP.TwoProverGame`.

## Main results

* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.opNormSq_eq_sup_eigenvalue`: exact extremal
  spectral identity `‖G‖² = max_{σ : U → A} (|V| / |U|) · λ_max(T_σ T_σᵀ)`.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.isProjectionGame_toTwoProverGame_iff`,
  `.value_toTwoProverGame_eq`, `.value_pow_toTwoProverGame_le`: canonical bridge to
  `Cslib.PCP.TwoProverGame.pow` and `Cslib.PCP.ParallelRepetition.IsProjectionGame`.

## References

* [I. Dinur, D. Steurer, *Analytical Approach to Parallel Repetition*][DinurSteurer2014]
-/

public section

namespace Cslib.PCP.ParallelRepetition

open Finset
open scoped BigOperators Matrix

namespace BiRegularProjGame

noncomputable section

section SpectralAndBridgeDefs

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V]

/-- Canonical embedding into `Cslib.PCP.TwoProverGame` by sampling a uniformly random edge. -/
@[expose] def toTwoProverGame (G : BiRegularProjGame U V E A B) [Nonempty E] :
    Cslib.PCP.TwoProverGame U V A B where
  questions := (Cslib.Probability.PMF.uniformOfFintype E).map fun e => (G.src e, G.dst e)
  accepts u v a b := ∃ e : E, G.src e = u ∧ G.dst e = v ∧ G.π e a = b

/-- Assignment matrix `(T_σ)_{u, (v, b)}` for a left assignment `σ : U → A`. -/
@[expose] def assignMatrix (G : BiRegularProjGame U V E A B) [DecidableEq B] (σ : U → A) :
    Matrix U (V × B) ℝ :=
  fun u vb =>
    (#(univ.filter fun e : E => G.src e = u ∧ G.dst e = vb.1 ∧ G.π e (σ u) = vb.2) : ℝ) / G.dL

end SpectralAndBridgeDefs

/-! ### Exact Spectral Characterization (`‖G‖² = max_σ (|V| / |U|) λ_max(T_σ T_σᵀ)`) -/

section Spectral

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V]

private lemma assignMatrix_mulVec (G : BiRegularProjGame U V E A B) [Fintype V] [Fintype B]
    [DecidableEq B] (σ : U → A) (g : V × B → ℝ) (u : U) :
    (G.assignMatrix σ *ᵥ g) u = G.opT g u (σ u) := by
  simp only [Matrix.mulVec, dotProduct, assignMatrix, opT, div_mul_eq_mul_div, ← sum_div]
  congr 1
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := univ.filter (G.src · = u)) (t := univ)
    (g := fun e : E => (G.dst e, G.π e (σ u))) (fun _ _ => mem_univ _)
    (fun e => g (G.dst e, G.π e (σ u)))
  rw [← hfib]
  refine sum_congr rfl fun ⟨v, b⟩ _ => ?_
  have hfilt : (univ.filter (G.src · = u)).filter (fun e => (G.dst e, G.π e (σ u)) = (v, b)) =
      univ.filter (fun e => G.src e = u ∧ G.dst e = v ∧ G.π e (σ u) = b) := by
    ext e
    simp [Prod.ext_iff]
  rw [hfilt]
  have hconst : ∑ e ∈ univ.filter (fun e => G.src e = u ∧ G.dst e = v ∧ G.π e (σ u) = b),
      g (G.dst e, G.π e (σ u)) =
      ∑ _e ∈ univ.filter (fun e => G.src e = u ∧ G.dst e = v ∧ G.π e (σ u) = b), g (v, b) :=
    sum_congr rfl fun e he => by
      have h := (mem_filter.mp he).2
      rw [h.2.1, h.2.2]
  rw [hconst, sum_const, nsmul_eq_mul]

private lemma assignMatrix_nonneg (G : BiRegularProjGame U V E A B) [DecidableEq B] (σ : U → A)
    (u : U) (vb : V × B) : 0 ≤ G.assignMatrix σ u vb :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma opNormSq_le_sup_eigenvalue (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B] :
    G.opNormSq ≤
      univ.sup' univ_nonempty fun σ : U → A =>
        (Fintype.card V : ℝ) / Fintype.card U *
          univ.sup' univ_nonempty
            (Matrix.isHermitian_mul_conjTranspose_self (G.assignMatrix σ)).eigenvalues := by
  have : Nonempty V := G.nonempty_right
  have : Nonempty B := G.nonempty_alphabetB
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine csSup_le G.opNormSet_nonempty ?_
  rintro _ ⟨g, _, hn, rfl⟩
  choose σ _ hσ using fun u : U => exists_mem_eq_sup' univ_nonempty (G.opT g u)
  have hsumg : ∑ vb : V × B, g vb ^ 2 = Fintype.card V := by
    rw [Fintype.sum_prod_type]
    rw [norm22Sq, div_eq_iff hVpos.ne', one_mul] at hn
    exact hn
  have hle : norm2InfSq (G.opT g) ≤
      (Fintype.card V : ℝ) / Fintype.card U *
        univ.sup' univ_nonempty
          (Matrix.isHermitian_mul_conjTranspose_self (G.assignMatrix σ)).eigenvalues := by
    rw [norm2InfSq, Matrix.sup_eigenvalues_mul_conjTranspose_eq (G.assignMatrix σ)]
    have hrewrite : ∑ u : U, (univ.sup' univ_nonempty (G.opT g u)) ^ 2 =
        ∑ u : U, (G.assignMatrix σ *ᵥ g) u ^ 2 :=
      sum_congr rfl fun u _ => by rw [hσ u, G.assignMatrix_mulVec]
    rw [hrewrite, div_mul_eq_mul_div, mul_comm (Fintype.card V : ℝ)]
    refine div_le_div_of_nonneg_right ?_ hUpos.le
    simpa only [Real.norm_eq_abs, sq_abs, hsumg] using
      Matrix.sum_norm_sq_mulVec_le_sup_eigenvalues (G.assignMatrix σ) g
  exact hle.trans (le_sup' (fun σ : U → A => (Fintype.card V : ℝ) / Fintype.card U *
    univ.sup' univ_nonempty
      (Matrix.isHermitian_mul_conjTranspose_self (G.assignMatrix σ)).eigenvalues) (mem_univ σ))

private lemma sup_eigenvalue_le_opNormSq (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B] (σ : U → A) :
    (Fintype.card V : ℝ) / Fintype.card U *
      univ.sup' univ_nonempty
        (Matrix.isHermitian_mul_conjTranspose_self (G.assignMatrix σ)).eigenvalues ≤
      G.opNormSq := by
  have : Nonempty V := G.nonempty_right
  have : Nonempty B := G.nonempty_alphabetB
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [Matrix.sup_eigenvalues_mul_conjTranspose_eq (G.assignMatrix σ)]
  obtain ⟨x, hx1, hxeq⟩ :=
    Matrix.exists_unit_sum_norm_sq_mulVec_eq_sup_eigenvalues (G.assignMatrix σ)
  simp only [Real.norm_eq_abs, sq_abs] at hx1 hxeq
  let g : V × B → ℝ := fun vb => Real.sqrt (Fintype.card V) * |x vb|
  have hg : ∀ vb, 0 ≤ g vb := fun vb => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hn : norm22Sq g = 1 := by
    have hsum : ∑ v : V, ∑ b : B, x (v, b) ^ 2 = 1 := by
      simpa only [Fintype.sum_prod_type] using hx1
    simp only [norm22Sq, g, mul_pow, Real.sq_sqrt hVpos.le, sq_abs, ← mul_sum, hsum, mul_one,
      div_self hVpos.ne']
  have hpt : ∀ u : U, (Fintype.card V : ℝ) * (G.assignMatrix σ *ᵥ x) u ^ 2 ≤
      (univ.sup' univ_nonempty (G.opT g u)) ^ 2 := fun u => by
    have habs : |(G.assignMatrix σ *ᵥ x) u| ≤ (G.assignMatrix σ *ᵥ (fun vb => |x vb|)) u := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun vb _ => by
        rw [abs_mul, abs_of_nonneg (G.assignMatrix_nonneg σ u vb)])
    have hvec : (G.assignMatrix σ *ᵥ g) u =
        Real.sqrt (Fintype.card V) * (G.assignMatrix σ *ᵥ (fun vb => |x vb|)) u := by
      simp only [Matrix.mulVec, dotProduct, g, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have hmul : (Fintype.card V : ℝ) * (G.assignMatrix σ *ᵥ x) u ^ 2 ≤
        (G.assignMatrix σ *ᵥ g) u ^ 2 := by
      rw [hvec, mul_pow, Real.sq_sqrt hVpos.le, ← sq_abs ((G.assignMatrix σ *ᵥ x) u)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs 2) hVpos.le
    refine hmul.trans ?_
    rw [G.assignMatrix_mulVec]
    exact pow_le_pow_left₀ (G.opT_nonneg hg u (σ u)) (le_sup' (G.opT g u) (mem_univ (σ u))) 2
  have hle : (Fintype.card V : ℝ) / Fintype.card U *
      univ.sup' univ_nonempty
        (Matrix.isHermitian_conjTranspose_mul_self (G.assignMatrix σ)).eigenvalues ≤
      norm2InfSq (G.opT g) := by
    rw [← hxeq, div_mul_eq_mul_div, mul_sum, norm2InfSq]
    exact div_le_div_of_nonneg_right (sum_le_sum fun u _ => hpt u) hUpos.le
  exact hle.trans (le_csSup G.bddAbove_opNormSet ⟨g, hg, hn, rfl⟩)

/-- **Exact spectral identity**:
`‖G‖_{2 → (2, ∞)}^2 = max_{σ : U → A} (|V| / |U|) · λ_max(T_σ T_σᵀ)`. -/
theorem opNormSq_eq_sup_eigenvalue (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B] :
    G.opNormSq =
      univ.sup' univ_nonempty fun σ : U → A =>
        (Fintype.card V : ℝ) / Fintype.card U *
          univ.sup' univ_nonempty
            (Matrix.isHermitian_mul_conjTranspose_self (G.assignMatrix σ)).eigenvalues :=
  le_antisymm G.opNormSq_le_sup_eigenvalue
    (sup'_le univ_nonempty _ fun σ _ => G.sup_eigenvalue_le_opNormSq σ)

end Spectral

/-! ### Canonical Bridge to `Cslib.PCP.TwoProverGame` and `IsProjectionGame` -/

section TwoProverBridge

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V]

/-- `G.toTwoProverGame` is a projection game in the canonical sense of
`Cslib.PCP.ParallelRepetition.IsProjectionGame` if and only if parallel edges carry identical
projections. -/
theorem isProjectionGame_toTwoProverGame_iff (G : BiRegularProjGame U V E A B) [Nonempty E] :
    IsProjectionGame G.toTwoProverGame ↔
      ∀ e₁ e₂ : E, G.src e₁ = G.src e₂ → G.dst e₁ = G.dst e₂ → G.π e₁ = G.π e₂ := by
  constructor
  · intro hproj e₁ e₂ hs hd
    funext a
    exact hproj (G.src e₁) (G.dst e₁) a (G.π e₁ a) (G.π e₂ a)
      ⟨e₁, rfl, rfl, rfl⟩ ⟨e₂, hs.symm, hd.symm, rfl⟩
  · rintro hcons u v a b₁ b₂ ⟨e₁, hs₁, hd₁, hp₁⟩ ⟨e₂, hs₂, hd₂, hp₂⟩
    have hπ := hcons e₁ e₂ (hs₁.trans hs₂.symm) (hd₁.trans hd₂.symm)
    rw [← hp₁, hπ, hp₂]

private lemma winProb_toTwoProverGame_eq (G : BiRegularProjGame U V E A B) [Nonempty E]
    [DecidableEq B] (hproj : IsProjectionGame G.toTwoProverGame) (f : U → A) (g₀ : V → B) :
    G.toTwoProverGame.winProb f g₀ =
      (#(univ.filter fun e => G.π e (f (G.src e)) = g₀ (G.dst e)) : ℝ) / Fintype.card E := by
  have hcons := G.isProjectionGame_toTwoProverGame_iff.mp hproj
  rw [Cslib.PCP.TwoProverGame.winProb, toTwoProverGame, PMF.toOuterMeasure_map_apply]
  have hset : (fun e : E => (G.src e, G.dst e)) ⁻¹'
      {q | ∃ e : E, G.src e = q.1 ∧ G.dst e = q.2 ∧ G.π e (f q.1) = g₀ q.2} =
      {e : E | G.π e (f (G.src e)) = g₀ (G.dst e)} := by
    ext e
    constructor
    · rintro ⟨e', hs, hd, hp⟩
      rwa [hcons e' e hs hd] at hp
    · intro hp
      exact ⟨e, rfl, rfl, hp⟩
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  rfl

/-- When `G.toTwoProverGame` is a projection game (consistent projections on parallel edges),
`G.toTwoProverGame.value = 1 - unsatVal`. -/
theorem value_toTwoProverGame_eq (G : BiRegularProjGame U V E A B) [Nonempty E] [Nonempty A]
    (hproj : IsProjectionGame G.toTwoProverGame) :
    G.toTwoProverGame.value = 1 - G.toConstraintGraph.unsatVal := by
  classical
  have : Nonempty U := ⟨G.src (Classical.arbitrary E)⟩
  have : Nonempty B := G.nonempty_alphabetB
  have hbdd_in : ∀ ha : U → A, BddAbove (Set.range (G.toTwoProverGame.winProb ha)) := fun ha =>
    ⟨1, Set.forall_mem_range.mpr fun hb => G.toTwoProverGame.winProb_le_one ha hb⟩
  have hbdd_out : BddAbove (Set.range fun ha : U → A => ⨆ hb : V → B,
      G.toTwoProverGame.winProb ha hb) :=
    ⟨1, Set.forall_mem_range.mpr fun ha =>
      ciSup_le fun hb => G.toTwoProverGame.winProb_le_one ha hb⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun f => ciSup_le fun g₀ => ?_
    rw [G.winProb_toTwoProverGame_eq hproj]
    exact G.satFrac_le_one_sub_unsatVal f g₀
  · obtain ⟨f, g₀, hfg⟩ := G.exists_satFrac_eq_one_sub_unsatVal
    rw [← hfg, ← G.winProb_toTwoProverGame_eq hproj]
    exact (le_ciSup (hbdd_in f) g₀).trans (le_ciSup hbdd_out f)

private def powTEquivFin.{u} (α : Type u) : ∀ r : ℕ, PowT α r ≃ (Fin (r + 1) → α)
  | 0 =>
    { toFun := fun a _ => a
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by rw [Fin.eq_zero i] }
  | r + 1 =>
    { toFun := fun p => Fin.cons p.1 (powTEquivFin α r p.2)
      invFun := fun f => (f 0, (powTEquivFin α r).symm (Fin.tail f))
      left_inv := fun ⟨a, rest⟩ => by simp
      right_inv := fun f => by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          simp [Fin.tail] }

private lemma tensorPow_cons (G : BiRegularProjGame U V E A B)
    (hcons : ∀ e₁ e₂ : E, G.src e₁ = G.src e₂ → G.dst e₁ = G.dst e₂ → G.π e₁ = G.π e₂) :
    ∀ r : ℕ, ∀ e₁ e₂ : PowT E r,
      (G.tensorPow r).src e₁ = (G.tensorPow r).src e₂ →
      (G.tensorPow r).dst e₁ = (G.tensorPow r).dst e₂ →
      (G.tensorPow r).π e₁ = (G.tensorPow r).π e₂
  | 0, e₁, e₂, hs, hd => hcons e₁ e₂ hs hd
  | r + 1, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hs, hd => by
    simp only [tensorPow, tensor, Prod.mk.injEq] at hs hd ⊢
    ext ⟨x₁, x₂⟩
    · exact congrFun (hcons a₁ a₂ hs.1 hd.1) x₁
    · exact congrFun (tensorPow_cons G hcons r b₁ b₂ hs.2 hd.2) x₂

private lemma powTEquivFin_tensorPow_src (G : BiRegularProjGame U V E A B) (r : ℕ)
    (e : PowT E r) (i : Fin (r + 1)) :
    powTEquivFin U r ((G.tensorPow r).src e) i = G.src (powTEquivFin E r e i) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rcases e with ⟨e₀, er⟩
    refine Fin.cases rfl (fun j => ?_) i
    simpa [powTEquivFin, tensorPow, tensor] using ih er j

private lemma powTEquivFin_tensorPow_dst (G : BiRegularProjGame U V E A B) (r : ℕ)
    (e : PowT E r) (i : Fin (r + 1)) :
    powTEquivFin V r ((G.tensorPow r).dst e) i = G.dst (powTEquivFin E r e i) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rcases e with ⟨e₀, er⟩
    refine Fin.cases rfl (fun j => ?_) i
    simpa [powTEquivFin, tensorPow, tensor] using ih er j

private lemma powTEquivFin_tensorPow_π (G : BiRegularProjGame U V E A B) (r : ℕ)
    (e : PowT E r) (a : PowT A r) (i : Fin (r + 1)) :
    powTEquivFin B r ((G.tensorPow r).π e a) i =
      G.π (powTEquivFin E r e i) (powTEquivFin A r a i) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rcases e with ⟨e₀, er⟩
    rcases a with ⟨a₀, ar⟩
    refine Fin.cases rfl (fun j => ?_) i
    simpa [powTEquivFin, tensorPow, tensor] using ih er ar j

private lemma winProb_pow_succ_eq (G : BiRegularProjGame U V E A B) [Finite U] [Finite V]
    [Nonempty E] (hproj : IsProjectionGame G.toTwoProverGame) (r : ℕ)
    (ha : (Fin (r + 1) → U) → Fin (r + 1) → A) (hb : (Fin (r + 1) → V) → Fin (r + 1) → B) :
    (G.toTwoProverGame.pow (r + 1)).winProb ha hb =
      (G.tensorPow r).toTwoProverGame.winProb
        (fun u => (powTEquivFin A r).symm (ha (powTEquivFin U r u)))
        (fun v => (powTEquivFin B r).symm (hb (powTEquivFin V r v))) := by
  classical
  have hcons := G.isProjectionGame_toTwoProverGame_iff.mp hproj
  have hprojr : IsProjectionGame (G.tensorPow r).toTwoProverGame :=
    (G.tensorPow r).isProjectionGame_toTwoProverGame_iff.mpr (tensorPow_cons G hcons r)
  let eU := powTEquivFin U r
  let eV := powTEquivFin V r
  let eE := powTEquivFin E r
  let eA := powTEquivFin A r
  let eB := powTEquivFin B r
  have hq : (G.toTwoProverGame.pow (r + 1)).questions =
      (Cslib.Probability.PMF.uniformOfFintype (PowT E r)).map
        (fun e => (eU ((G.tensorPow r).src e), eV ((G.tensorPow r).dst e))) := by
    rw [Cslib.PCP.TwoProverGame.pow, toTwoProverGame, Cslib.Probability.PMF.pi_map,
      Cslib.Probability.PMF.pi_uniformOfFintype,
      ← Cslib.Probability.PMF.uniformOfFintype_map_equiv eE,
      PMF.map_comp, PMF.map_comp]
    dsimp only
    congr 1
    funext e
    refine Prod.ext (funext fun i => (G.powTEquivFin_tensorPow_src r e i).symm)
      (funext fun i => (G.powTEquivFin_tensorPow_dst r e i).symm)
  rw [Cslib.PCP.TwoProverGame.winProb, hq, PMF.toOuterMeasure_map_apply,
    (G.tensorPow r).winProb_toTwoProverGame_eq hprojr]
  have hset : (fun e : PowT E r => (eU ((G.tensorPow r).src e), eV ((G.tensorPow r).dst e))) ⁻¹'
      {q | (G.toTwoProverGame.pow (r + 1)).accepts q.1 q.2 (ha q.1) (hb q.2)} =
      {e : PowT E r | (G.tensorPow r).π e (eA.symm (ha (eU ((G.tensorPow r).src e)))) =
        eB.symm (hb (eV ((G.tensorPow r).dst e)))} := by
    ext e
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Cslib.PCP.TwoProverGame.pow, toTwoProverGame]
    constructor
    · intro hall
      apply eB.injective
      funext i
      obtain ⟨e', hs, hd, hp⟩ := hall i
      rw [G.powTEquivFin_tensorPow_src r e i] at hs
      rw [G.powTEquivFin_tensorPow_dst r e i] at hd
      rw [G.powTEquivFin_tensorPow_π r e, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        ← hcons e' (eE e i) hs hd, hp]
    · intro h i
      refine ⟨eE e i, (G.powTEquivFin_tensorPow_src r e i).symm,
        (G.powTEquivFin_tensorPow_dst r e i).symm, ?_⟩
      have hi := congrArg (fun b => eB b i) h
      simpa [eA, eB, G.powTEquivFin_tensorPow_π r e] using hi
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  rfl

private lemma value_pow_succ_toTwoProverGame_eq (G : BiRegularProjGame U V E A B) [Finite U]
    [Finite V] [Nonempty E] [Finite A] [Nonempty A] [Finite B]
    (hproj : IsProjectionGame G.toTwoProverGame) (r : ℕ) :
    (G.toTwoProverGame.pow (r + 1)).value = 1 - (G.tensorPow r).toConstraintGraph.unsatVal := by
  have : Nonempty U := ⟨G.src (Classical.arbitrary E)⟩
  have : Nonempty B := G.nonempty_alphabetB
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have hcons := G.isProjectionGame_toTwoProverGame_iff.mp hproj
  have hprojr : IsProjectionGame (G.tensorPow r).toTwoProverGame :=
    (G.tensorPow r).isProjectionGame_toTwoProverGame_iff.mpr (tensorPow_cons G hcons r)
  rw [← (G.tensorPow r).value_toTwoProverGame_eq hprojr]
  refine le_antisymm ?_ ?_
  · obtain ⟨ha, hb, h⟩ := (G.toTwoProverGame.pow (r + 1)).exists_winProb_eq_value
    rw [← h, G.winProb_pow_succ_eq hproj r ha hb]
    exact (G.tensorPow r).toTwoProverGame.winProb_le_value _ _
  · obtain ⟨ha, hb, h⟩ := (G.tensorPow r).toTwoProverGame.exists_winProb_eq_value
    let ha' := fun u => powTEquivFin A r (ha ((powTEquivFin U r).symm u))
    let hb' := fun v => powTEquivFin B r (hb ((powTEquivFin V r).symm v))
    have hback := G.winProb_pow_succ_eq hproj r ha' hb'
    simp only [ha', hb', Equiv.symm_apply_apply] at hback
    rw [← h, ← hback]
    exact (G.toTwoProverGame.pow (r + 1)).winProb_le_value ha' hb'

/-- **Unconditional Dinur–Steurer parallel repetition on `Cslib.PCP.TwoProverGame.pow`**:
for every bi-regular game `G` whose `toTwoProverGame` is a projection game with
`G.toTwoProverGame.value ≤ 1 - δ` (`0 ≤ δ`) and `σ₂(B_G) ≤ lam`, the `n`-fold parallel repetition
satisfies `(G.toTwoProverGame.pow n).value ≤ (1 - (1 - lam²) δ² / 256)^n` for all `n : ℕ`. -/
theorem value_pow_toTwoProverGame_le (G : BiRegularProjGame U V E A B) [Fintype U] [Fintype V]
    [Nonempty E] [Finite A] [Nonempty A] [Finite B]
    (hproj : IsProjectionGame G.toTwoProverGame) {δ lam : ℝ}
    (hδ0 : 0 ≤ δ) (hval : G.toTwoProverGame.value ≤ 1 - δ) (hspec : G.Sigma2Le lam) (n : ℕ) :
    (G.toTwoProverGame.pow n).value ≤ (1 - (1 - lam ^ 2) * δ ^ 2 / 256) ^ n := by
  have : Nonempty U := ⟨G.src (Classical.arbitrary E)⟩
  have : Nonempty B := G.nonempty_alphabetB
  cases n with
  | zero =>
    simpa using (G.toTwoProverGame.pow 0).value_le_one
  | succ r =>
    rw [G.value_pow_succ_toTwoProverGame_eq hproj r]
    have hunsat : δ ≤ G.toConstraintGraph.unsatVal := by
      rw [G.value_toTwoProverGame_eq hproj] at hval
      linarith
    exact G.one_sub_unsatVal_tensorPow_le hδ0 hunsat hspec r

end TwoProverBridge

end

end BiRegularProjGame

end Cslib.PCP.ParallelRepetition
