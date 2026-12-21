/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.MeasureReprogram
public import CslibFrontier.Crypto.Quantum.QROM.O2HCore
public import CslibFrontier.Foundations.Quantum.AmplitudeAmplification
import Mathlib.Tactic.Positivity

/-!
# Algebraic Unitary Rewinding and Coherent QROM Extractor States

This module provides original unitary-rewinding, exact subset telescoping, and coherent extractor
state infrastructure over the canonical `Cslib.Crypto.QROM.QuantumOracleAlg` model
(`CslibFrontier.Crypto.Quantum.QROM.QuantumOracle`), reusing the shared vector-space amplitude
amplification layer in `CslibFrontier.Foundations.Quantum.AmplitudeAmplification`
([BrassardHoyerMoscaTapp2002], [BoyerBrassardHoyerTapp1998]).

The design is motivated by the abstract of Ge, Yang, and Yu ([GeYangYu2026], IACR ePrint
2026/2370; bibliographic metadata and abstract verified from `https://eprint.iacr.org/2026/2370`,
raw PDF not inspected locally due to anti-bot gating). Because the full paper was not inspected,
all definitions and bounds in this directory are presented as original algebraic results without
claiming or attributing `[GeYangYu2026]`'s named theorem statements (`SSEAM-O2H`, `DSEAM-O2H`).

## Model scope

* `isometryEquiv`, `runFromEquiv`, and `rewindAfter` invert finite-dimensional `LinearIsometry`
  steps of a `QuantumOracleAlg` algebraically on `ValueState ι V W` without duplicating the
  `QuantumOracleAlg` type.
* `mrmPredExtractProb`, `mrmBranchExtractProb`, `mrmComplBranchExtractProb`, and
  `mrmTotalExtractProb` measure query mass in `S` after projecting the final state on an output
  predicate and rewinding to a uniformly random query index `t < A.queries`.
* `amplifiedExtractProb` and `amplifiedMRMProb` apply `Cslib.Quantum.ampAvgProb` (`ampIterate` =
  `stateReflection ∘ goodReflection (· ∈ S)`) to the abstract coherent states `o2hCoherentState`
  and `mrmCoherentState`. These are **abstract Hilbert-space reflection probabilities** that
  require a coherent `S`-membership phase reflection `goodReflection (· ∈ S)` (`O_S`). Executing
  `R` rounds corresponds to `O(R · q)` queries to `G`/`H` plus `O(R)` coherent calls to `O_S`;
  no `QuantumOracleAlg` compilation or query-bounded reduction interface for `amplifiedExtractProb`
  or `amplifiedMRMProb` is formalized here.

## Main definitions

* `Cslib.Crypto.QROM.isometryEquiv`, `Cslib.Crypto.QROM.runFromEquiv`,
  `Cslib.Crypto.QROM.rewindAfter`: finite-dimensional unitary inverses and rewinding for
  `QuantumOracleAlg`.
* `Cslib.Crypto.QROM.mrmPredExtractProb`, `Cslib.Crypto.QROM.mrmBranchExtractProb`,
  `Cslib.Crypto.QROM.mrmComplBranchExtractProb`, `Cslib.Crypto.QROM.mrmTotalExtractProb`:
  rewound query extraction weights.
* `Cslib.Crypto.QROM.o2hCoherentState`, `Cslib.Crypto.QROM.mrmCoherentState`: coherent forward
  and rewound extractor states.
* `Cslib.Crypto.QROM.amplifiedExtractProb`, `Cslib.Crypto.QROM.amplifiedMRMProb`: abstract
  `R`-round amplitude-amplified extraction probabilities over `o2hCoherentState` and
  `mrmCoherentState`.

## Main results

* `Cslib.Crypto.QROM.runAt_sub_runPunctured_eq_sum`, `Cslib.Crypto.QROM.runAt_sub_runAt_eq_sum`:
  exact subset telescoping identities for punctured and reprogrammed oracle runs.
* `Cslib.Crypto.QROM.mrmTotalExtractProb_le_norm_sq`,
  `Cslib.Crypto.QROM.mrmTotalExtractProb_le_one`: normalization bounds for rewound extraction.
* `Cslib.Crypto.QROM.amplifiedExtractProb_lower_bound`,
  `Cslib.Crypto.QROM.amplifiedMRMProb_lower_bound`: unconditional (`A.queries : ℕ`) randomized-round
  amplification lower bounds for `R ≥ 1`.

## References

* [G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum Amplitude Amplification and
  Estimation*][BrassardHoyerMoscaTapp2002], §2 (`arXiv:quant-ph/0005055v1`).
* [M. Boyer, G. Brassard, P. Høyer, A. Tapp, *Tight Bounds on Quantum
  Searching*][BoyerBrassardHoyerTapp1998], §4 (`arXiv:quant-ph/9605034v1`).
* [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019 (`ePrint 2018/904`, locator not verified).
* [J. Ge, K. Yang, Y. Yu, *Extract-Amplify-Measure: Single-Sided and Tight O2H with Applications
  to CCA Security in the Quantum Random Oracle Model*][GeYangYu2026], IACR ePrint 2026/2370
  (abstract motivation only; raw PDF not inspected locally).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib.Quantum

/-! ### Finite-Dimensional Unitary Inverses and Rewinding -/

section UnitaryRewind

/-- Promote a linear isometry endomorphism on a finite-dimensional complex Euclidean space to a
`LinearIsometryEquiv`, giving exact adjoint rewinding without modifying `QuantumOracleAlg`. -/
@[expose] noncomputable def isometryEquiv {κ : Type*} [Fintype κ]
    (U : EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ where
  toLinearEquiv := LinearEquiv.ofInjectiveEndo U.toLinearMap U.injective
  norm_map' := U.norm_map

/-- Forward evaluation of `isometryEquiv U` agrees with `U`. -/
@[simp, scoped grind =]
theorem isometryEquiv_apply {κ : Type*} [Fintype κ]
    (U : EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ κ) (ψ : EuclideanSpace ℂ κ) :
    isometryEquiv U ψ = U ψ :=
  rfl

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

/-- Suffix execution `runFrom step A H t k` packaged as a unitary equivalence
`ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W`. -/
@[expose] noncomputable def runFromEquiv
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) :
    ℕ → (ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W)
  | 0 => LinearIsometryEquiv.refl ℂ _
  | k + 1 =>
    ((runFromEquiv step A H t k).trans (valueOracle step H)).trans
      (isometryEquiv (A.unitary (t + k + 1)))

/-- Forward action of `runFromEquiv` equals `runFrom`. -/
@[simp, scoped grind =]
theorem runFromEquiv_apply
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t k : ℕ) (ψ : ValueState ι V W) :
    runFromEquiv step A H t k ψ = runFrom step A H t k ψ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runFromEquiv, LinearIsometryEquiv.trans_apply, isometryEquiv_apply, ih, runFrom]

/-- Rewind a post-final-measurement state `η` from query `A.queries` back to right after query `t`
(applying `U_{t+1}† ∘ (runFrom ... (t+1) (A.queries - (t+1)))†`). -/
@[expose] noncomputable def rewindAfter
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) :
    ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W :=
  ((isometryEquiv (A.unitary (t + 1))).trans
    (runFromEquiv step A H (t + 1) (A.queries - (t + 1)))).symm

/-- Rewinding preserves norms. -/
@[scoped grind =]
theorem norm_rewindAfter
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) (η : ValueState ι V W) :
    ‖rewindAfter step A H t η‖ = ‖η‖ :=
  (rewindAfter step A H t).norm_map η

/-- Adjoint identity pairing `η` against a suffix-propagated state `runFrom ... (U_{t+1} ξ)`. -/
theorem inner_runFrom_unitary_eq_rewindAfter
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) (η ξ : ValueState ι V W) :
    inner ℂ η
        (runFrom step A H (t + 1) (A.queries - (t + 1)) (A.unitary (t + 1) ξ)) =
      inner ℂ (rewindAfter step A H t η) ξ := by
  rw [← runFromEquiv_apply, ← isometryEquiv_apply]
  exact ((rewindAfter step A H t).inner_map_eq_flip η ξ).symm

/-- `valueOracle step H` commutes with `setQueryProj S` because it acts diagonally on query
indices `ι`. -/
theorem valueOracle_setQueryProj_comm [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (H : ι → α) (S : Finset ι) (ψ : ValueState ι V W) :
    valueOracle step H (setQueryProj S ψ) = setQueryProj S (valueOracle step H ψ) := by
  ext ⟨i, v, w⟩
  by_cases hi : i ∈ S <;>
    simp [valueOracle_apply, setQueryProj_apply, hi,
      show (WithLp.toLp 2 fun _ : V => (0 : ℂ)) = 0 from rfl]

/-- `setQueryProj S` is self-adjoint under the complex inner product. -/
theorem inner_setQueryProj_right [DecidableEq ι] (S : Finset ι) (φ ψ : ValueState ι V W) :
    inner ℂ φ (setQueryProj S ψ) = inner ℂ (setQueryProj S φ) ψ :=
  inner_projOutcomes_right (fun p : ι × V × W => p.1 ∈ S) φ ψ

omit [Fintype ι] [Fintype V] [Fintype W] in
/-- `setQueryProj S` is idempotent. -/
@[simp, scoped grind =]
theorem setQueryProj_idem [DecidableEq ι] (S : Finset ι) (ψ : ValueState ι V W) :
    setQueryProj S (setQueryProj S ψ) = setQueryProj S ψ :=
  projOutcomes_idem (fun p : ι × V × W => p.1 ∈ S) ψ

end UnitaryRewind

/-! ### Exact Subset Telescoping Identities -/

section SubsetTelescope

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

private theorem sub_runAt_eq_sum
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (φ ψ d : ℕ → ValueState ι V W) (h0 : φ 0 = ψ 0)
    (hstep : ∀ k, φ (k + 1) - ψ (k + 1) =
      A.unitary (k + 1) (valueOracle step H (φ k - ψ k)) + A.unitary (k + 1) (d k))
    (k : ℕ) :
    φ k - ψ k =
      ∑ t ∈ range k, runFrom step A H (t + 1) (k - (t + 1)) (A.unitary (t + 1) (d t)) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hstep, ih, map_sum, map_sum, sum_range_succ, Nat.sub_self, runFrom_zero]
    refine congrArg (· + _) (sum_congr rfl fun t ht => ?_)
    have hlt := mem_range.mp ht
    rw [show k + 1 - (t + 1) = k - (t + 1) + 1 by omega, runFrom,
      show t + 1 + (k - (t + 1)) + 1 = k + 1 by omega]

variable [DecidableEq ι]

/-- **Exact Punctured-Run Telescoping Identity**: decomposes `A.runAt step H k - runPunctured ... k`
into `k` suffix-propagated query-projection terms on `S`. -/
theorem runAt_sub_runPunctured_eq_sum
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) (k : ℕ) :
    A.runAt step H k - runPunctured step A H S k =
      ∑ t ∈ range k,
        runFrom step A H (t + 1) (k - (t + 1))
          (A.unitary (t + 1)
            (valueOracle step H (setQueryProj S (runPunctured step A H S t)))) :=
  sub_runAt_eq_sum step A H (A.runAt step H) (runPunctured step A H S)
    (fun t => valueOracle step H (setQueryProj S (runPunctured step A H S t))) rfl (fun k => by
      change A.unitary (k + 1) (valueOracle step H (A.runAt step H k)) -
        A.unitary (k + 1) (valueOracle step H (complQueryProj S (runPunctured step A H S k))) = _
      rw [← map_add, ← map_add, ← map_sub, ← map_sub, sub_add,
        ← eq_sub_of_add_eq' (setQueryProj_add_complQueryProj S (runPunctured step A H S k))]) k

/-- **Exact General-Subset Oracle-Difference Telescoping Identity**: if `G` and `H` agree outside
`S`, then `A.runAt step G k - A.runAt step H k` equals the sum of `k` suffix-propagated `H`-runs
acting on the one-step oracle differences `(O_G - O_H) P_S (A.runAt step G t)`. -/
theorem runAt_sub_runAt_eq_sum
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (k : ℕ) :
    A.runAt step G k - A.runAt step H k =
      ∑ t ∈ range k,
        runFrom step A H (t + 1) (k - (t + 1))
          (A.unitary (t + 1)
            (valueOracle step G (setQueryProj S (A.runAt step G t)) -
              valueOracle step H (setQueryProj S (A.runAt step G t)))) :=
  sub_runAt_eq_sum step A H (A.runAt step G) (A.runAt step H)
    (fun t => valueOracle step G (setQueryProj S (A.runAt step G t)) -
      valueOracle step H (setQueryProj S (A.runAt step G t))) rfl (fun k => by
      change A.unitary (k + 1) (valueOracle step G (A.runAt step G k)) -
        A.unitary (k + 1) (valueOracle step H (A.runAt step H k)) = _
      rw [← map_sub, ← map_add]
      congr 1
      have h1 : valueOracle step G (A.runAt step G k) - valueOracle step H (A.runAt step G k) =
          valueOracle step G (setQueryProj S (A.runAt step G k)) -
            valueOracle step H (setQueryProj S (A.runAt step G k)) := by
        conv_lhs => rw [← setQueryProj_add_complQueryProj S (A.runAt step G k), map_add, map_add,
          valueOracle_complQueryProj_eq step hagree]
        abel
      rw [map_sub (valueOracle step H), ← h1]
      abel) k

end SubsetTelescope

/-! ### Measure-Rewind-Measure (MRM) Extraction Weights -/

section MRMExtract

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Rewound extraction weight conditioned on a final-measurement predicate `P`: executes `A`
against `H`, projects onto `P`, rewinds `(A^H)†` to a uniformly random query index
`t ∈ {0, ..., A.queries - 1}`, and measures whether the query register lands in `S`. -/
@[expose] noncomputable def mrmPredExtractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α)
    (P : ι × V × W → Prop) [DecidablePred P] (S : Finset ι) : ℝ :=
  if A.queries = 0 then 0
  else (A.queries : ℝ)⁻¹ *
    ∑ t ∈ range A.queries,
      ‖setQueryProj S (rewindAfter step A H t (projOutcomes P (A.run step H)))‖ ^ 2

/-- Rewound extraction weight on the accepting branch `· ∈ acc`. -/
@[expose] noncomputable def mrmBranchExtractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) : ℝ :=
  open Classical in
  mrmPredExtractProb step A H (· ∈ acc) S

/-- Rewound extraction weight on the rejecting branch `· ∉ acc`. -/
@[expose] noncomputable def mrmComplBranchExtractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) : ℝ :=
  open Classical in
  mrmPredExtractProb step A H (· ∉ acc) S

/-- Total rewound MRM extraction weight (measuring `· ∈ acc` vs `· ∉ acc`, rewinding `(A^H)†` to a
uniformly random query `t < A.queries`, and measuring whether the query register lands in `S`). -/
@[expose] noncomputable def mrmTotalExtractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) : ℝ :=
  mrmBranchExtractProb step A H acc S + mrmComplBranchExtractProb step A H acc S

/-- `mrmBranchExtractProb` equals `mrmPredExtractProb` for any decidability instance on
`· ∈ acc`. -/
theorem mrmBranchExtractProb_eq_pred
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι)
    [DecidablePred (· ∈ acc)] :
    mrmBranchExtractProb step A H acc S = mrmPredExtractProb step A H (· ∈ acc) S := by
  unfold mrmBranchExtractProb
  convert rfl

/-- `mrmComplBranchExtractProb` equals `mrmPredExtractProb` for any decidability instance on
`· ∉ acc`. -/
theorem mrmComplBranchExtractProb_eq_pred
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι)
    [DecidablePred (· ∉ acc)] :
    mrmComplBranchExtractProb step A H acc S = mrmPredExtractProb step A H (· ∉ acc) S := by
  unfold mrmComplBranchExtractProb
  convert rfl

/-- `mrmPredExtractProb` is always nonnegative. -/
theorem mrmPredExtractProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α)
    (P : ι × V × W → Prop) [DecidablePred P] (S : Finset ι) :
    0 ≤ mrmPredExtractProb step A H P S := by
  unfold mrmPredExtractProb
  split_ifs <;> positivity

/-- `mrmBranchExtractProb` is always nonnegative. -/
theorem mrmBranchExtractProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    0 ≤ mrmBranchExtractProb step A H acc S := by
  classical exact mrmPredExtractProb_nonneg step A H (· ∈ acc) S

/-- `mrmComplBranchExtractProb` is always nonnegative. -/
theorem mrmComplBranchExtractProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    0 ≤ mrmComplBranchExtractProb step A H acc S := by
  classical exact mrmPredExtractProb_nonneg step A H (· ∉ acc) S

/-- `mrmTotalExtractProb` is always nonnegative. -/
theorem mrmTotalExtractProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    0 ≤ mrmTotalExtractProb step A H acc S :=
  add_nonneg (mrmBranchExtractProb_nonneg ..) (mrmComplBranchExtractProb_nonneg ..)

/-- `mrmBranchExtractProb` is at most `mrmTotalExtractProb`. -/
theorem mrmBranchExtractProb_le_total
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    mrmBranchExtractProb step A H acc S ≤ mrmTotalExtractProb step A H acc S :=
  le_add_of_nonneg_right (mrmComplBranchExtractProb_nonneg ..)

/-- `mrmComplBranchExtractProb` is at most `mrmTotalExtractProb`. -/
theorem mrmComplBranchExtractProb_le_total
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    mrmComplBranchExtractProb step A H acc S ≤ mrmTotalExtractProb step A H acc S :=
  le_add_of_nonneg_left (mrmBranchExtractProb_nonneg ..)

/-- `mrmPredExtractProb` is bounded by `‖projOutcomes P (A.run step H)‖²`. -/
theorem mrmPredExtractProb_le_norm_sq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α)
    (P : ι × V × W → Prop) [DecidablePred P] (S : Finset ι) :
    mrmPredExtractProb step A H P S ≤ ‖projOutcomes P (A.run step H)‖ ^ 2 := by
  unfold mrmPredExtractProb
  split_ifs with hq
  · exact sq_nonneg _
  · refine (mul_le_mul_of_nonneg_left
      (sum_le_sum (g := fun _ => ‖projOutcomes P (A.run step H)‖ ^ 2) fun t _ => by
        simpa only [setQueryProj, norm_rewindAfter] using pow_le_pow_left₀ (norm_nonneg _)
          (norm_projOutcomes_le (fun p : ι × V × W => p.1 ∈ S)
            (rewindAfter step A H t (projOutcomes P (A.run step H)))) 2)
      (by positivity)).trans_eq ?_
    simp [inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℝ).mpr hq)]

/-- Total MRM extraction probability is bounded by `‖A.init‖²`. -/
theorem mrmTotalExtractProb_le_norm_sq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    mrmTotalExtractProb step A H acc S ≤ ‖A.init‖ ^ 2 := by
  classical
  exact (add_le_add (mrmPredExtractProb_le_norm_sq step A H (· ∈ acc) S)
    (mrmPredExtractProb_le_norm_sq step A H (· ∉ acc) S)).trans_eq
    ((norm_projOutcomes_sq_add_not (· ∈ acc) (A.run step H)).trans (by rw [A.norm_run]))

/-- For subnormalized initial state `‖A.init‖ ≤ 1`, `mrmTotalExtractProb ≤ 1`. -/
theorem mrmTotalExtractProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    mrmTotalExtractProb step A H acc S ≤ 1 :=
  (mrmTotalExtractProb_le_norm_sq step A H acc S).trans (pow_le_one₀ (norm_nonneg _) hinit)

end MRMExtract

/-! ### Coherent Extractor States and Amplified Reflection Probabilities -/

section CoherentExtractors

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

/-- Coherent forward O2H extractor state on `Fin A.queries × (ι × V × W)`, preparing the uniform
superposition over `t : Fin A.queries` of `A.runAt step H t`. -/
@[expose] noncomputable def o2hCoherentState
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) :
    EuclideanSpace ℂ (Fin A.queries × (ι × V × W)) :=
  WithLp.toLp 2 fun p =>
    (((Real.sqrt (A.queries : ℝ))⁻¹ : ℝ) : ℂ) * (A.runAt step H p.1).ofLp p.2

private theorem measureProb_unifSuperpos {n : ℕ} {β : Type*} [Fintype β]
    (f : Fin n → EuclideanSpace ℂ β) (P : β → Prop) [DecidablePred P] :
    measureProb
        (WithLp.toLp 2 fun p : Fin n × β =>
          (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * (f p.1).ofLp p.2)
        (univ.filter fun p => P p.2) =
      (n : ℝ)⁻¹ * ∑ t : Fin n, measureProb (f t) (univ.filter P) := by
  simp only [measureProb, sum_filter, Fintype.sum_prod_type, mul_sum, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), mul_ite, mul_zero]

/-- Norm squared of `o2hCoherentState` equals `‖A.init‖²` when `A.queries ≠ 0`. -/
theorem norm_sq_o2hCoherentState
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (hq : A.queries ≠ 0) :
    ‖o2hCoherentState step A H‖ ^ 2 = ‖A.init‖ ^ 2 := by
  rw [← measureProb_univ, ← filter_true (s := univ), o2hCoherentState,
    measureProb_unifSuperpos (fun t : Fin A.queries => A.runAt step H t) (fun _ => True)]
  simp [measureProb_univ, A.norm_runAt, inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℝ).mpr hq)]

/-- Base measurement probability of `o2hCoherentState` landing in `S` equals `extractProb`. -/
@[simp] theorem measureProb_o2hCoherentState [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    measureProb (o2hCoherentState step A H)
        (univ.filter fun (_, x, _, _) => x ∈ S) =
      extractProb step A H S := by
  rw [o2hCoherentState,
    measureProb_unifSuperpos (fun t : Fin A.queries => A.runAt step H t) (fun (x, _, _) => x ∈ S),
    extractProb]
  split_ifs with hq
  · simp [hq]
  · simp_rw [← norm_sq_setQueryProj_eq_measureProb]
    rw [Fin.sum_univ_eq_sum_range (fun t => ‖setQueryProj S (A.runAt step H t)‖ ^ 2)]

/-- Coherent MRM extractor state on `Fin A.queries × Bool × (ι × V × W)`, preparing the uniform
superposition over `t : Fin A.queries` and outcome bit `b : Bool` of the rewound post-measurement
states `rewindAfter step A H t (projOutcomes ... (A.run step H))`. -/
@[expose] noncomputable def mrmCoherentState
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) :
    EuclideanSpace ℂ (Fin A.queries × Bool × (ι × V × W)) :=
  open Classical in
  WithLp.toLp 2 fun (t, b, x) =>
    (((Real.sqrt (A.queries : ℝ))⁻¹ : ℝ) : ℂ) *
      (if b then
        (rewindAfter step A H t (projOutcomes (· ∈ acc) (A.run step H))).ofLp x
      else
        (rewindAfter step A H t (projOutcomes (· ∉ acc) (A.run step H))).ofLp x)

private noncomputable def mrmSlice
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W))
    (t : Fin A.queries) : EuclideanSpace ℂ (Bool × (ι × V × W)) :=
  open Classical in
  WithLp.toLp 2 fun (b, x) =>
    if b then (rewindAfter step A H t (projOutcomes (· ∈ acc) (A.run step H))).ofLp x
    else (rewindAfter step A H t (projOutcomes (· ∉ acc) (A.run step H))).ofLp x

private theorem mrmCoherentState_eq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) :
    mrmCoherentState step A H acc = WithLp.toLp 2 fun p : Fin A.queries × Bool × (ι × V × W) =>
      (((Real.sqrt (A.queries : ℝ))⁻¹ : ℝ) : ℂ) * (mrmSlice step A H acc p.1).ofLp p.2 :=
  PiLp.ext fun ⟨_, _, _⟩ => by simp [mrmCoherentState, mrmSlice]

/-- Norm squared of `mrmCoherentState` equals `‖A.init‖²` when `A.queries ≠ 0`. -/
theorem norm_sq_mrmCoherentState
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (hq : A.queries ≠ 0) :
    ‖mrmCoherentState step A H acc‖ ^ 2 = ‖A.init‖ ^ 2 := by
  open Classical in
  have hpyth := (norm_projOutcomes_sq_add_not (· ∈ acc) (A.run step H)).trans (by rw [A.norm_run])
  rw [← measureProb_univ, ← filter_true (s := univ), mrmCoherentState_eq,
    measureProb_unifSuperpos (mrmSlice step A H acc) (fun _ => True)]
  simp only [filter_true, measureProb]
  simp_rw [Fintype.sum_prod_type (f := fun p : Bool × (ι × V × W) => _), Fintype.sum_bool]
  simp [mrmSlice, ← EuclideanSpace.norm_sq_eq, hpyth,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℝ).mpr hq)]

/-- Base measurement probability of `mrmCoherentState` landing in `S` equals
`mrmTotalExtractProb`. -/
@[simp] theorem measureProb_mrmCoherentState [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    measureProb (mrmCoherentState step A H acc)
        (univ.filter fun (_, _, x, _, _) => x ∈ S) =
      mrmTotalExtractProb step A H acc S := by
  open Classical in
  rw [mrmCoherentState_eq,
    measureProb_unifSuperpos (mrmSlice step A H acc) (fun (_, x, _, _) => x ∈ S),
    mrmTotalExtractProb, mrmBranchExtractProb, mrmComplBranchExtractProb, mrmPredExtractProb,
    mrmPredExtractProb]
  split_ifs with hq
  · simp [hq]
  · rw [← mul_add, ← sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
    refine congrArg _ (sum_congr rfl fun t _ => ?_)
    simp only [measureProb, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
      norm_sq_setQueryProj_eq_measureProb, mrmSlice, ↓reduceIte, Bool.false_eq_true]
    congr!

variable [DecidableEq ι]

/-- Abstract `R`-round amplitude-amplified extraction probability over `o2hCoherentState` using the
coherent `S`-membership phase reflection `goodReflection (· ∈ S)`. -/
@[expose] noncomputable def amplifiedExtractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) (R : ℕ) : ℝ :=
  ampAvgProb (o2hCoherentState step A H) (fun (_, x, _, _) => x ∈ S) R

/-- Abstract `R`-round amplitude-amplified extraction probability over `mrmCoherentState` using the
coherent `S`-membership phase reflection `goodReflection (· ∈ S)`. -/
@[expose] noncomputable def amplifiedMRMProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W))
    (S : Finset ι) (R : ℕ) : ℝ :=
  ampAvgProb (mrmCoherentState step A H acc) (fun (_, _, x, _, _) => x ∈ S) R

/-- `amplifiedExtractProb` at `R = 1` equals `extractProb`. -/
@[simp, scoped grind =]
theorem amplifiedExtractProb_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    amplifiedExtractProb step A H S 1 = extractProb step A H S := by
  simp only [amplifiedExtractProb, ampAvgProb_one, measureProb_o2hCoherentState]

/-- `amplifiedMRMProb` at `R = 1` equals `mrmTotalExtractProb`. -/
@[simp, scoped grind =]
theorem amplifiedMRMProb_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    amplifiedMRMProb step A H acc S 1 = mrmTotalExtractProb step A H acc S := by
  simp only [amplifiedMRMProb, ampAvgProb_one, measureProb_mrmCoherentState]

/-- `amplifiedExtractProb` is always nonnegative. -/
theorem amplifiedExtractProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) (R : ℕ) :
    0 ≤ amplifiedExtractProb step A H S R :=
  ampAvgProb_nonneg ..

/-- `amplifiedMRMProb` is always nonnegative. -/
theorem amplifiedMRMProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W))
    (S : Finset ι) (R : ℕ) :
    0 ≤ amplifiedMRMProb step A H acc S R :=
  ampAvgProb_nonneg ..

private theorem ampAvgProb_fin_le_one {n : ℕ} {β : Type*} [Fintype β]
    (ψ : EuclideanSpace ℂ (Fin n × β)) (P : Fin n × β → Prop) [DecidablePred P]
    (R : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) (hsq : n ≠ 0 → ‖ψ‖ ^ 2 = r ^ 2) :
    ampAvgProb ψ P R ≤ 1 := by
  refine (ampAvgProb_le_norm_sq ..).trans ?_
  by_cases h0 : n = 0
  · simp [show ψ = 0 from PiLp.ext fun ⟨i, _⟩ => absurd i.isLt (by omega)]
  · exact (hsq h0).le.trans (pow_le_one₀ hr0 hr)

/-- For subnormalized `‖A.init‖ ≤ 1`, `amplifiedExtractProb ≤ 1`. -/
theorem amplifiedExtractProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1) (H : ι → α) (S : Finset ι) (R : ℕ) :
    amplifiedExtractProb step A H S R ≤ 1 :=
  ampAvgProb_fin_le_one _ _ R (norm_nonneg _) hinit (norm_sq_o2hCoherentState step A H)

/-- For subnormalized `‖A.init‖ ≤ 1`, `amplifiedMRMProb ≤ 1`. -/
theorem amplifiedMRMProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) (R : ℕ) :
    amplifiedMRMProb step A H acc S R ≤ 1 :=
  ampAvgProb_fin_le_one _ _ R (norm_nonneg _) hinit (norm_sq_mrmCoherentState step A H acc)

/-- Unconditional randomized-round amplification lower bound for the coherent forward O2H
extractor state (valid for all `A.queries : ℕ` and `R ≥ 1`). -/
theorem amplifiedExtractProb_lower_bound
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) {R : ℕ} (hR : 1 ≤ R) :
    (1 / 8 : ℝ) * min (‖A.init‖ ^ 2) ((R : ℝ) ^ 2 * extractProb step A H S) ≤
      amplifiedExtractProb step A H S R := by
  by_cases hq : A.queries = 0
  · simp [extractProb, hq, amplifiedExtractProb_nonneg]
  · simpa only [amplifiedExtractProb, norm_sq_o2hCoherentState step A H hq,
      measureProb_o2hCoherentState] using
      ampAvgProb_lower_bound (o2hCoherentState step A H) (fun (_, x, _, _) => x ∈ S) hR

/-- Unconditional randomized-round amplification lower bound for the coherent MRM rewound
extractor state (valid for all `A.queries : ℕ` and `R ≥ 1`). -/
theorem amplifiedMRMProb_lower_bound
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W))
    (S : Finset ι) {R : ℕ} (hR : 1 ≤ R) :
    (1 / 8 : ℝ) * min (‖A.init‖ ^ 2) ((R : ℝ) ^ 2 * mrmTotalExtractProb step A H acc S) ≤
      amplifiedMRMProb step A H acc S R := by
  by_cases hq : A.queries = 0
  · simp [mrmTotalExtractProb, mrmBranchExtractProb, mrmComplBranchExtractProb, mrmPredExtractProb,
      hq, amplifiedMRMProb_nonneg]
  · simpa only [amplifiedMRMProb, norm_sq_mrmCoherentState step A H acc hq,
      measureProb_mrmCoherentState] using
      ampAvgProb_lower_bound (mrmCoherentState step A H acc) (fun (_, _, x, _, _) => x ∈ S) hR

end CoherentExtractors

end Cslib.Crypto.QROM
