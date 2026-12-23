/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Bins
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CopyLine
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.NarrowTruth

/-!
# The tasks of the estimator

A row task asks for a sparse table, a vector task for a vector, both at a stage of the exact
hierarchy. The estimate of a task at a budget is computed from the estimates of other tasks at
smaller budgets. No task asks for a matrix of the hierarchy itself.

## Main definitions

* `RowTask`, `VecTask`: the tasks.
* `RowTask.rank`, `VecTask.rank`: their ranks, which decrease along every line; `VecKind.rank`
  is the vector rank by kind and stage.
* `RowTask.truth`, `VecTask.truth`: the true tables and vectors.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Sections 7–8 (preprint, not peer reviewed). The ranks follow the formalization that accompanies
  the preprint. See
  [`HierarchicalEstimator.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/Logspace/HierarchicalEstimator.lean).
  See `Kind.depth` (lines 110–115), `lag` and `coreR` (lines 155–156), `Quest.key`
  (lines 162–163), and `Peek.key` (line 238). The reference tables are defined here from the
  library hierarchy.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}

/-! ### Exact matrices and vectors -/

namespace HierarchyBase

variable (B : HierarchyBase HP) (P) (l i : ℕ)

open Classical in
/-- The detector of a matrix at a stage. -/
@[expose] noncomputable def detect (G : Matrix (ZMod P) (ZMod P) ℝ) : ZMod P → ℝ :=
  columnDetector (frameMask P l) (frameMask P l) HP.ϕ HP.ρ HP.J HP.K (rate l) G

/-- The pilot corrections of a stage. -/
@[expose] noncomputable def pilotE : Matrix (ZMod P) (ZMod P) ℝ :=
  pilotCorrection (HP.cutoff (rate l)) HP.γ (detect (HP := HP) P l) (B.stage P l) i

/-- The inputs of the pilot of a stage. -/
@[expose] noncomputable def pilotIn : Matrix (ZMod P) (ZMod P) ℝ :=
  pilotInput (HP.cutoff (rate l)) HP.γ (detect (HP := HP) P l) (B.stage P l) i

/-- The detectors of a stage. -/
@[expose] noncomputable def detVec : ZMod P → ℝ := detect (HP := HP) P l (B.pilotIn P l i)

/-- The maximum of the first `i` detectors of a stage. -/
@[expose] noncomputable def detMax : ZMod P → ℝ :=
  pilotMax (HP.cutoff (rate l)) HP.γ (detect (HP := HP) P l) (B.stage P l) i

open Classical in
/-- The corrections of a stage. -/
@[expose] noncomputable def corrE : Matrix (ZMod P) (ZMod P) ℝ :=
  HP.correctionIter (frameMask P l) (frameMask P l) (rate l) (B.stage P l) i

open Classical in
/-- The inputs of the corrections of a stage. -/
@[expose] noncomputable def corrIn : Matrix (ZMod P) (ZMod P) ℝ :=
  HP.correctionInput (frameMask P l) (frameMask P l) (rate l) (B.stage P l) i

end HierarchyBase

/-! ### Tasks -/

/-- The kinds of the row tasks, at the symbols `S`. -/
inductive RowKind (S : Type)
  /-- A bin of the matrix of the stage. -/
  | bin
  /-- A bin of the residual of the stage, with the weight of the copies of a symbol. -/
  | copyBin (j : S)
  /-- A correction of the pilot. -/
  | pilotCorr (i : ℕ)
  /-- A correction. -/
  | corr (i : ℕ)
  /-- The scores of a detector. -/
  | score (i : ℕ)

/-- The kinds of the vector tasks. -/
inductive VecKind
  /-- A detector. -/
  | detector (i : ℕ)
  /-- The reward. -/
  | reward

variable (HP P) in
/-- A row task. -/
structure RowTask where
  /-- The endpoints. -/
  frame : RowFrame P 3
  /-- The stage. -/
  stage : ℕ
  /-- The kind. -/
  kind : RowKind (Fin (HP.m + 1))
  /-- The preparation of the table. -/
  prep : Bool

variable (P) in
/-- A vector task. -/
structure VecTask where
  /-- The role of the vertex. -/
  role : Fin 3
  /-- The exponent of the mask of the vertex. -/
  u : ℕ
  /-- The suffix of the vertex. -/
  ss : List (ZMod P)
  /-- The stage. -/
  stage : ℕ
  /-- The kind. -/
  kind : VecKind

/-- The frame of a vector task, with a full terminal mask. -/
@[expose] def VecTask.frame (v : VecTask P) : RowFrame P 3 where
  source := v.role
  terminal := v.role + 1
  ne := by generalize v.role = r; revert r; decide
  u := v.u
  a := 0
  t := 0
  usage_le := le_rfl
  ss := v.ss
  st := []

/-- The rank of a kind within its stage. -/
@[expose] def RowKind.depth {S : Type} (T : ℕ) : RowKind S → ℕ
  | .bin => 3
  | .score i => 10 + 6 * i
  | .pilotCorr i => 13 + 6 * i
  | .corr i => 16 + 6 * T + 2 * i
  | .copyBin _ => 20 + 8 * T

/-- The kind of the left factors of the products of a task of kind `kind`, with `rounds`
correction rounds. The hierarchy has `0 < rounds`; `rounds - 1` keeps the function total, so that
it reduces by `rfl`. -/
@[expose] def RowKind.leftFactor {S : Type} (rounds : ℕ) : RowKind S → Option (RowKind S)
  | .pilotCorr (i + 1) | .score (i + 1) => some (.pilotCorr i)
  | .corr (i + 1) => some (.corr i)
  | .copyBin _ => some (.corr (rounds - 1))
  | _ => none

/-- The correction kinds `pilotCorr` and `corr`, whose tasks have narrow multipliers. They are
the kinds of the left factors of products. -/
@[expose] def RowKind.isCorrection {S : Type} : RowKind S → Bool
  | .pilotCorr _ | .corr _ => true
  | _ => false

/-- Whether a task of kind `kind` with preparation bit `prep` is supported on the usage mask.
These are also the tasks with a preparation: every task but a score or a preparation itself. -/
@[expose] def RowKind.masked {S : Type} : RowKind S → Bool → Bool
  | .score _, _ => false
  | _, prep => !prep

/-- The distance of the ranks of two stages. -/
@[expose] def stageLag (T : ℕ) : ℕ := 50 + 8 * T

/-- The rank of a row task. -/
@[expose] def RowTask.rank (τ : RowTask P HP) : ℕ :=
  1 + stageLag HP.k * τ.stage + τ.kind.depth HP.k + if τ.prep then 0 else 1

/-- The rank of a vector task of kind `k` at stage `stage`, with `T` rounds. -/
@[expose] def VecKind.rank (T stage : ℕ) (k : VecKind) : ℕ :=
  1 + stageLag T * stage + match k with
    | .detector i => 12 + 6 * i
    | .reward => 0

/-- The rank of a vector task. -/
@[expose] def VecTask.rank (T : ℕ) (v : VecTask P) : ℕ :=
  v.kind.rank T v.stage

/-! ### Truth -/

section Truth

variable (B : HierarchyBase HP) (e₀ : ZMod P → ℝ)

/-- The matrix of a task. -/
@[expose] noncomputable def RowTask.matrix (τ : RowTask P HP) : Matrix (ZMod P) (ZMod P) ℝ :=
  match τ.kind with
  | .bin => B.stage P τ.stage
  | .copyBin _ => B.resid P τ.stage
  | .pilotCorr i => B.pilotIn P τ.stage i
  | .corr i => B.corrIn P τ.stage i
  | .score i => B.pilotIn P τ.stage i

/-- The entry function of the main table of a task. -/
@[expose] noncomputable def RowTask.entryFn (τ : RowTask P HP) : ℝ → ℝ :=
  match τ.kind with
  | .bin => binFn HP τ.frame.a fun _ => 1
  | .copyBin j => binFn HP τ.frame.a (copyRoute HP τ.stage j)
  | .pilotCorr _ => HP.toHierarchyParams.atomCutoff
  | .corr _ => HP.toHierarchyParams.atomCutoff
  | .score _ => HP.ϕ

/-- The number of detectors that the multiplier of a task depends on, if it is narrow. -/
@[expose] def RowTask.detectors (τ : RowTask P HP) : Option ℕ :=
  match τ.kind with
  | .pilotCorr i => some (i + 1)
  | .corr _ => some HP.k
  | _ => none

omit [Fact P.Prime] in
/-- The tasks with detectors are those of correction kind. -/
theorem RowTask.detectors_isSome (τ : RowTask P HP) :
    τ.detectors.isSome = τ.kind.isCorrection := by
  unfold RowTask.detectors
  cases τ.kind <;> rfl

variable (HP P) in
/-- The base of the copies. -/
@[expose] def copyBase : ZMod P := ((HP.m + 1 : ℕ) : ZMod P)

open Classical in
/-- The true table of a task. -/
@[expose] noncomputable def RowTask.truth (τ : RowTask P HP) :
    Environment P 3 → ZMod P → ZMod P → ℝ :=
  let D := copyBase P HP
  match τ.detectors, τ.prep with
  | none, b =>
    match τ.kind, b with
    | .score _, _ => prepTruth τ.frame D HP.K HP.ϕ HP.ρ (τ.matrix B)
    | _, true => prepTruth τ.frame D HP.K (polynomialPrepCutoff4 HP.θ) HP.ρ (τ.matrix B)
    | _, false => mainTruth τ.frame D HP.K τ.entryFn (polynomialPrepCutoff4 HP.θ) HP.ρ (τ.matrix B)
  | some _, true => narrowPrep τ.frame D HP.K HP.incomingCap (polynomialAuxCutoff4 HP.θ)
      HP.incomingCutoff (polynomialPrepCutoff4 HP.θ) HP.ρ (τ.matrix B)
  | some n, false => narrowTruth τ.frame D HP.K HP.incomingCap (polynomialAuxCutoff4 HP.θ)
      HP.incomingCutoff τ.entryFn (polynomialPrepCutoff4 HP.θ) HP.ρ
      (fun y => HP.γ (B.detMax P τ.stage n y)) (τ.matrix B)

/-- The true reward of a stage. -/
@[expose] noncomputable def rewardVec : ℕ → ZMod P → ℝ
  | 0, x => e₀ x
  | l + 1, x => detectorWeight HP.κ (B.detMax P l HP.k) (HierarchyBase.symbol HP x)
      (HierarchyBase.parent HP x) * (rewardVec l (HierarchyBase.parent HP x) +
        ∑ z, B.corrE P l HP.k (HierarchyBase.parent HP x) z * rewardVec l z)

/-- The true vector of a task. -/
@[expose] noncomputable def VecTask.truth (v : VecTask P) : ZMod P → ℝ :=
  match v.kind with
  | .detector i => B.detVec P v.stage i
  | .reward => rewardVec B e₀ v.stage

end Truth

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
