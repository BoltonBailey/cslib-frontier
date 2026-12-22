/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Tasks
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TailLine
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorStep
public import CslibFrontier.Foundations.Data.Fin.Third

/-!
# The estimates

Open tasks compute their estimates from tasks at smaller budgets. Closed tasks return zero,
except that a stage-zero reward reads the base reward at any positive budget.

## Main definitions

* `lineSet`, `lineOf`: the lines of a raw row, with their true tables and estimates.
* `EstimatorParams`: the constants of the estimator.
* `estimates`: the estimates.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow
open scoped BigOperators

variable {P : ℕ} {HP : FourthRootHierarchyParams 16 1 16 32 8}

variable (P HP) in
/-- Tables and vectors for all tasks. -/
structure Estimates where
  /-- The tables. -/
  row : RowTask P HP → Environment P 3 → ZMod P → ZMod P → ℝ
  /-- The vectors. -/
  vec : VecTask P → Environment P 3 → ZMod P → ℝ

/-- The constants of the estimator. -/
structure EstimatorParams where
  /-- The loss of precision per rank. -/
  A : ℕ
  /-- The steps of a walk per unit of slack. -/
  walk : ℕ
  /-- The floor of the compression. -/
  η : ℝ
  /-- The scale of the second signal. -/
  ζ : ℝ
  /-- The largest exponent. -/
  roof : ℕ
  /-- The bins of a stage are not wider than the stage by more than this exponent. -/
  pad : ℕ

/-! ### Children -/

namespace RowTask

variable (τ : RowTask P HP)

/-- The preparation of a task. -/
@[expose] def preparation : RowTask P HP := { τ with prep := true }

/-- The frame of a child with the same endpoints, at the exponent `k`. -/
@[expose] def childFrame (k : ℕ) : RowFrame P 3 :=
  { τ.frame with a := k, t := max τ.frame.a k, usage_le := le_max_right _ _ }

/-- The bin of exponent `k`. -/
@[expose] def direct (k : ℕ) : RowTask P HP := ⟨τ.childFrame k, τ.stage, .bin, false⟩

/-- The frame of the left factor of a product. -/
@[expose] def leftFrame : RowFrame P 3 where
  source := τ.frame.source
  terminal := Fin.third τ.frame.source τ.frame.terminal
  ne := (Fin.third_ne_left τ.frame.ne).symm
  u := τ.frame.u
  a := τ.stage
  t := τ.stage
  usage_le := le_rfl
  ss := τ.frame.ss
  st := []

/-- The frame of the right factor of a product. -/
@[expose] def rightFrame (k : ℕ) : RowFrame P 3 where
  source := Fin.third τ.frame.source τ.frame.terminal
  terminal := τ.frame.terminal
  ne := Fin.third_ne_right τ.frame.ne
  u := τ.stage
  a := k
  t := max τ.frame.a k
  usage_le := le_max_right _ _
  ss := []
  st := τ.frame.st

/-- The kind of the left factors of the products of a task. -/
@[expose] def leftKind : Option (RowKind (Fin (HP.m + 1))) := τ.kind.leftFactor HP.k

/-- The left factor of a product. -/
@[expose] def left (κ : RowKind (Fin (HP.m + 1))) : RowTask P HP := ⟨τ.leftFrame, τ.stage, κ, false⟩

/-- The right factor of a product. -/
@[expose] def right (k : ℕ) : RowTask P HP := ⟨τ.rightFrame k, τ.stage, .bin, false⟩

/-- The negative term of a residual. -/
@[expose] def negative : RowTask P HP := ⟨τ.childFrame τ.stage, τ.stage, .corr (HP.k - 1), false⟩

/-- The frame of a copy with the symbols `i` and `j`. -/
@[expose] def copyFrame (k : ℕ) (i j : Fin (HP.m + 1)) : RowFrame P 3 :=
  { τ.childFrame k with
    ss := (i.val : ZMod P) :: τ.frame.ss, st := (j.val : ZMod P) :: τ.frame.st }

/-- A bin of the copies of the preceding stage. -/
@[expose] def copy (k : ℕ) (i j : Fin (HP.m + 1)) : RowTask P HP :=
  ⟨τ.copyFrame k i j, τ.stage - 1, .copyBin j, false⟩

end RowTask

/-- The detectors at the source of a frame. -/
@[expose] def sourceDetector (F : RowFrame P 3) (l i : ℕ) : VecTask P :=
  ⟨F.source, l, F.ss, l, .detector i⟩

/-- The detectors at the terminal of a frame. -/
@[expose] def terminalDetector (F : RowFrame P 3) (l i : ℕ) : VecTask P :=
  ⟨F.terminal, l, F.st, l, .detector i⟩

/-- The maximum of zero and the first `n` vectors of a family. -/
@[expose] noncomputable def maxVec (v : ℕ → Environment P 3 → ZMod P → ℝ) (n : ℕ)
    (σ : Environment P 3) (x : ZMod P) : ℝ :=
  (range n).fold max 0 fun i => v i σ x

/-! ### Lines -/

/-- The lines of a raw row. -/
inductive LineIx (S : Type)
  /-- A bin of the stage. -/
  | direct (k : ℕ)
  /-- A correction times a bin. -/
  | product (k : ℕ)
  /-- A bin of the copies of the preceding stage. -/
  | copy (k : ℕ) (i j : S)
  /-- The negative term of the residual. -/
  | neg
  /-- A bin of the matrix of the first stage. -/
  | exact (k : ℕ)
  /-- The tail. -/
  | tail
  deriving DecidableEq

/-- The exponents of the bins of a stage. -/
@[expose] def binRange (n d l : ℕ) : Finset ℕ := {k ∈ range (n + 1) | l ≤ k + d}

/-- The lines of a task. -/
@[expose] def lineSet (n d : ℕ) (τ : RowTask P HP) : Finset (LineIx (Fin (HP.m + 1))) :=
  let K := binRange n d τ.stage
  match τ.kind, τ.stage with
  | .bin, 0 => insert .tail (K.image .exact)
  | .bin, _ + 1 => insert .tail
      ((K ×ˢ (univ : Finset (Fin (HP.m + 1) × Fin (HP.m + 1)))).image
        fun ⟨k, i, j⟩ => .copy k i j)
  | .copyBin _, _ => insert .neg (insert .tail (K.image .direct ∪ K.image .product))
  | _, _ => insert .tail (K.image .direct ∪ if τ.leftKind.isSome then K.image .product else ∅)

variable [Fact P.Prime]

section Lines

variable (B : HierarchyBase HP) (n : ℕ) (E : ℕ → Estimates P HP) (τ : RowTask P HP)

/-- The exact matrix of the left factors. -/
@[expose] noncomputable def RowKind.leftMatrix (l : ℕ) :
    RowKind (Fin (HP.m + 1)) → Matrix (ZMod P) (ZMod P) ℝ
  | .pilotCorr i => B.pilotE P l (i + 1)
  | .corr i => B.corrE P l (i + 1)
  | _ => 0

/-- The entries of a task that belong to no bin. -/
@[expose] noncomputable def tailMatrix : Matrix (ZMod P) (ZMod P) ℝ :=
  let small (x y : ZMod P) : ℝ := binTail n (fun _ => 1) (B.stage P τ.stage x y)
  match τ.kind, τ.stage with
  | .bin, 0 => of small
  | .bin, l + 1 => of fun x y =>
      if x.val < B.size (l + 1) ∧ y.val < B.size (l + 1) then
        detectorWeight HP.κ (B.detMax P l HP.k) (HierarchyBase.symbol HP x)
          (HierarchyBase.parent HP x) * binTail n (copyRoute HP l (HierarchyBase.symbol HP y))
            (B.resid P l (HierarchyBase.parent HP x) (HierarchyBase.parent HP y)) else 0
  | _, _ => of fun x y => small x y +
      match τ.leftKind with
      | some κ => ∑ z, κ.leftMatrix B τ.stage x z * small z y
      | none => 0

open Classical in
/-- The true table of a line of exact entries. -/
@[expose] noncomputable def exactTable (k : ℕ) (σ : Environment P 3) (x y : ZMod P) : ℝ :=
  if τ.frame.Y (copyBase P HP) (max τ.frame.a k) σ y then
    binFn HP k (fun _ => 1) (B.stage P τ.stage x y / rate k) else 0

open Classical in
/-- A line of a raw row. -/
@[expose] noncomputable def lineOf : LineIx (Fin (HP.m + 1)) → RowLine P 3
  | .direct k => ⟨k, 1, (τ.direct k).truth B, fun m => (E m).row (τ.direct k)⟩
  | .product k =>
    match τ.leftKind with
    | some κ => ⟨k, 1,
        productTable τ.stage (τ.leftFrame.Y (copyBase P HP) τ.stage) ((τ.left κ).truth B)
          ((τ.right k).truth B),
        fun m => productTable τ.stage (τ.leftFrame.Y (copyBase P HP) τ.stage)
          ((E m).row (τ.left κ)) ((E m).row (τ.right k))⟩
    | none => ⟨k, 1, fun _ _ _ => 0, fun _ _ _ _ => 0⟩
  | .copy k i j => ⟨k, 1,
      copyTable HP i j (fun _ => detectorWeight HP.κ (B.detMax P (τ.stage - 1) HP.k) i)
        ((τ.copy k i j).truth B),
      fun m => copyTable HP i j
        (fun σ => detectorWeight HP.κ (maxVec (fun i' => (E m).vec (sourceDetector
          (τ.copyFrame k i j) (τ.stage - 1) i')) HP.k σ) i) ((E m).row (τ.copy k i j))⟩
  | .neg => ⟨τ.stage, -1, τ.negative.truth B, fun m => (E m).row τ.negative⟩
  | .exact k => ⟨k, 1, exactTable B τ k, fun m => if m = 0 then 0 else exactTable B τ k⟩
  | .tail => tailLine τ.frame (copyBase P HP) n (tailMatrix B n τ)

end Lines

/-! ### Exponents and signs of the lines -/

/-- The exponent of the scale of a line. -/
@[expose] def lineExponent (n : ℕ) (τ : RowTask P HP) : LineIx (Fin (HP.m + 1)) → ℕ
  | .direct k => k
  | .product k => k
  | .copy k _ _ => k
  | .neg => τ.stage
  | .exact k => k
  | .tail => n

/-- The sign of a line. -/
@[expose] def lineSign {S : Type} : LineIx S → ℝ
  | .neg => -1
  | _ => 1

/-- The exponent of the table of a line. -/
theorem lineOf_k {B : HierarchyBase HP} {n : ℕ} {E : ℕ → Estimates P HP} {τ : RowTask P HP}
    (ix : LineIx (Fin (HP.m + 1))) : (lineOf B n E τ ix).k = lineExponent n τ ix := by
  cases ix with
  | product k =>
    simp only [lineOf]
    rcases τ.leftKind with _ | κ <;> rfl
  | _ => rfl

/-- The sign of a line. -/
theorem lineOf_sign {B : HierarchyBase HP} {n : ℕ} {E : ℕ → Estimates P HP} {τ : RowTask P HP}
    (ix : LineIx (Fin (HP.m + 1))) : (lineOf B n E τ ix).sign = lineSign ix := by
  cases ix with
  | product k =>
    simp only [lineOf]
    rcases τ.leftKind with _ | κ <;> rfl
  | _ => rfl

omit [Fact P.Prime] in
/-- Lines of exact entries occur at the first stage only. -/
theorem stage_eq_zero_of_exact {n pad k : ℕ} {τ : RowTask P HP}
    (h : .exact k ∈ lineSet n pad τ) : τ.stage = 0 := by
  obtain ⟨F, l, κ, b⟩ := τ
  by_contra hl
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
  cases κ <;> simp only [lineSet, mem_insert, mem_union] at h <;>
    first | (split_ifs at h <;> simp at h) | simp at h

/-! ### Estimates -/

section Estimate

variable (p : EstimatorParams) (B : HierarchyBase HP) (e₀ : ZMod P → ℝ) (E : ℕ → Estimates P HP)
  (M : ℕ)

/-- The estimates of the preparation of a task, or zero if it has none. -/
@[expose] noncomputable def prepEst (τ : RowTask P HP) (m : ℕ) :
    Environment P 3 → ZMod P → ZMod P → ℝ :=
  match τ.kind, τ.prep with
  | .score _, _ => 0
  | _, true => 0
  | _, false => (E m).row τ.preparation

/-- The table of a row function on the compressed rows of a task. -/
@[expose] noncomputable def taskTable (τ : RowTask P HP) (H : ℝ → ℝ → ℝ → ℝ) :
    Environment P 3 → ZMod P → ZMod P → ℝ :=
  rowTable τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ (lineSet p.roof p.pad τ)
    (lineOf B p.roof E τ) (prepEst E τ) H M

/-- The row function of a task. -/
@[expose] noncomputable def taskFn (τ : RowTask P HP) : ℝ → ℝ → ℝ → ℝ :=
  match τ.kind, τ.prep with
  | .score _, _ => fun x _ q => HP.ϕ x * HP.ρ q
  | _, true => fun x _ q => polynomialPrepCutoff4 HP.θ x * HP.ρ q
  | _, false => entryOutput HP τ.entryFn p.ζ

/-- Whether a table is supported on the usage mask. These are also the tasks with a preparation:
every task but a score or a preparation itself. -/
@[expose] def RowTask.masked (τ : RowTask P HP) : Bool := τ.kind.masked τ.prep

open Classical in
/-- Evaluate a row function at the two signals and rank of a supplied state, with the usage mask. -/
@[expose] noncomputable def RowTask.maskedRow (τ : RowTask P HP) (H : ℝ → ℝ → ℝ → ℝ)
    (st : State (ZMod P)) (σ : Environment P 3) (y : ZMod P) : ℝ :=
  if τ.masked = true ∧ ¬τ.frame.Y (copyBase P HP) τ.frame.t σ y then 0
  else H (st.row y 0) (st.row y 1)
    (firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K st.defaultValue st.row)

open Classical in
/-- The table of a task before the gate and the multiplier of its columns. -/
@[expose] noncomputable def preTable (τ : RowTask P HP) (σ : Environment P 3) (x y : ZMod P) : ℝ :=
  τ.maskedRow (taskFn p τ)
    (rowState τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ
      (lineSet p.roof p.pad τ) (lineOf B p.roof E τ) (prepEst E τ) M σ x) σ y

open Classical in
/-- The pre-gate estimate is the estimated row table restricted by the task mask. -/
theorem preTable_eq (τ : RowTask P HP) (σ : Environment P 3) (x y : ZMod P) :
    preTable p B E M τ σ x y =
      if τ.masked = true ∧ ¬τ.frame.Y (copyBase P HP) τ.frame.t σ y then 0
      else taskTable p B E M τ (taskFn p τ) σ x y := rfl

open Classical in
/-- The gate of the columns of a narrow task. -/
@[expose] noncomputable def taskGate (τ : RowTask P HP) (σ : Environment P 3) (y : ZMod P) : ℝ :=
  columnGate (τ.frame.X (copyBase P HP)) HP.incomingCutoff HP.incomingCap
    (taskTable p B E M τ fun x _ q => polynomialAuxCutoff4 HP.θ x q) σ y

/-- The multiplier of the columns of a narrow task. -/
@[expose] noncomputable def taskMult (τ : RowTask P HP) (σ : Environment P 3) (y : ZMod P) : ℝ :=
  match τ.detectors, τ.prep with
  | some n, false => HP.γ (maxVec (fun i => (E (M - 1)).vec
      (terminalDetector τ.frame τ.stage i)) n σ y)
  | _, _ => 1

/-- The table of a task. -/
@[expose] noncomputable def rowEst (τ : RowTask P HP) (σ : Environment P 3) (x y : ZMod P) : ℝ :=
  if Open p.A M τ.rank τ.frame.a τ.frame.u then
    preTable p B E M τ σ x y * if τ.detectors.isSome then
      taskGate p B E M τ σ y * taskMult E M τ σ y else 1
  else 0

/-- The compressed rows of a task read only tables below the budget. -/
private theorem taskState_congr_below (E' : ℕ → Estimates P HP) (hE : ∀ m < M, E m = E' m)
    (τ : RowTask P HP) (σ : Environment P 3) (x : ZMod P) :
    rowState τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ (lineSet p.roof p.pad τ)
      (lineOf B p.roof E τ) (prepEst E τ) M σ x =
    rowState τ.frame (copyBase P HP) p.walk HP.K p.η p.ζ (lineSet p.roof p.pad τ)
      (lineOf B p.roof E' τ) (prepEst E' τ) M σ x := by
  have hk (i : LineIx (Fin (HP.m + 1))) :
      (lineOf B p.roof E τ i).k = (lineOf B p.roof E' τ i).k := by
    rw [lineOf_k, lineOf_k]
  have ht (i : LineIx (Fin (HP.m + 1))) (_ : i ∈ lineSet p.roof p.pad τ) (m : ℕ) (hm : m < M) :
      (lineOf B p.roof E τ i).table τ.frame.a m =
        (lineOf B p.roof E' τ i).table τ.frame.a m := by
    cases i
    case product k =>
      cases hkind : τ.leftKind <;> simp only [lineOf, hkind]
      unfold RowLine.table
      simp [hE m hm]
    all_goals simp only [lineOf]
    all_goals unfold RowLine.table
    all_goals simp [hE m hm]
  have ha (m : ℕ) (hm : m < M) : prepEst E τ m = prepEst E' τ m := by
    simp [prepEst, hE m hm]
  exact rowState_congr_below _ _ _ _ _ _ _ _ _ _ _ _ (fun i _ => hk i) ht ha σ x

/-- A table of a task reads only tables below the budget. -/
private theorem taskTable_congr_below (E' : ℕ → Estimates P HP) (hE : ∀ m < M, E m = E' m)
    (τ : RowTask P HP) (H : ℝ → ℝ → ℝ → ℝ) :
    taskTable p B E M τ H = taskTable p B E' M τ H := by
  funext σ x y
  unfold taskTable rowTable
  rw [taskState_congr_below p B E M E' hE τ σ x]

/-- The row estimate reads earlier tables, including the detectors in its column multiplier. -/
private theorem rowEst_congr_below (E' : ℕ → Estimates P HP) (hE : ∀ m < M, E m = E' m) :
    rowEst p B E M = rowEst p B E' M := by
  classical
  funext τ σ x y
  by_cases hopen : Open p.A M τ.rank τ.frame.a τ.frame.u
  · have hM : 0 < M := (Nat.zero_le _).trans_lt hopen
    have hprevious := hE (M - 1) (Nat.sub_lt hM (by decide))
    have hpre : preTable p B E M τ σ x y = preTable p B E' M τ σ x y := by
      unfold preTable
      rw [taskState_congr_below p B E M E' hE τ σ x]
    have hgate : taskGate p B E M τ σ y = taskGate p B E' M τ σ y := by
      unfold taskGate
      rw [taskTable_congr_below p B E M E' hE τ]
    have hmult : taskMult E M τ σ y = taskMult E' M τ σ y := by
      simp only [taskMult, hprevious]
    simp only [rowEst, ite_eq_left hopen, hpre, hgate, hmult]
  · simp [rowEst, hopen]

/-- The lines of a vector task. -/
@[expose] noncomputable def VecTask.lineCount (v : VecTask P) : Finset (Bool × Fin (HP.m + 1)) :=
  match v.kind with
  | .detector _ => {(false, 0)}
  | .reward => univ

/-- The frame of the scores of a detector. -/
@[expose] def VecTask.scoreFrame (v : VecTask P) : RowFrame P 3 where
  source := v.role + 1
  terminal := v.role
  ne := by generalize v.role = r; revert r; decide
  u := v.stage
  a := v.stage
  t := v.stage
  usage_le := le_rfl
  ss := []
  st := v.ss

/-- The task of the scores of a detector. -/
@[expose] def VecTask.score (v : VecTask P) (i : ℕ) : RowTask P HP :=
  ⟨v.scoreFrame, v.stage, .score i, false⟩

/-- The frame of the correction of a reward, at the symbol `i`. -/
@[expose] def VecTask.corrFrame (v : VecTask P) (i : Fin (HP.m + 1)) : RowFrame P 3 where
  source := v.role
  terminal := v.role + 1
  ne := by generalize v.role = r; revert r; decide
  u := v.u
  a := v.stage - 1
  t := v.stage - 1
  usage_le := le_rfl
  ss := (i.val : ZMod P) :: v.ss
  st := []

/-- The correction of a reward. -/
@[expose] def VecTask.corr (v : VecTask P) (i : Fin (HP.m + 1)) : RowTask P HP :=
  ⟨v.corrFrame i, v.stage - 1, .corr (HP.k - 1), false⟩

/-- The reward of the preceding stage at the vertex itself. -/
@[expose] def VecTask.same (v : VecTask P) (i : Fin (HP.m + 1)) : VecTask P :=
  ⟨v.role, v.u, (i.val : ZMod P) :: v.ss, v.stage - 1, .reward⟩

/-- The reward of the preceding stage at the midpoints. -/
@[expose] def VecTask.next (v : VecTask P) : VecTask P :=
  ⟨v.role + 1, v.stage - 1, [], v.stage - 1, .reward⟩

open Classical in
/-- A line of a vector task, from tables and vectors of its children. -/
@[expose] noncomputable def VecTask.line (v : VecTask P) (R : RowTask P HP →
    Environment P 3 → ZMod P → ZMod P → ℝ) (W : VecTask P → Environment P 3 → ZMod P → ℝ)
    (U : Fin (HP.m + 1) → Environment P 3 → ZMod P → ℝ) (q : Bool × Fin (HP.m + 1))
    (σ : Environment P 3) (x : ZMod P) : ℝ :=
  match v.kind with
  | .detector i => kthLargest HP.J {z | v.scoreFrame.X (copyBase P HP) σ z}
      fun z => R (v.score i) σ z x
  | .reward => if HierarchyBase.symbol HP x = q.2 then
      detectorWeight HP.κ (U q.2 σ) q.2 (HierarchyBase.parent HP x) *
        if q.1 then midScale P (v.stage - 1) *
          ∑ z ∈ ({z | (v.corrFrame q.2).Y (copyBase P HP) (v.stage - 1) σ z} : Finset (ZMod P)),
            R (v.corr q.2) σ (HierarchyBase.parent HP x) z * W v.next σ z
        else W (v.same q.2) σ (HierarchyBase.parent HP x)
      else 0

/-- The maximum of the detectors that the weight of a reward depends on. -/
@[expose] noncomputable def VecTask.weights (v : VecTask P)
    (W : VecTask P → Environment P 3 → ZMod P → ℝ) (i : Fin (HP.m + 1)) :
    Environment P 3 → ZMod P → ℝ :=
  maxVec (fun i' => W (sourceDetector (v.corrFrame i) (v.stage - 1) i')) HP.k

/-- The vector of a task. -/
@[expose] noncomputable def vecEst (v : VecTask P) (σ : Environment P 3) (x : ZMod P) : ℝ :=
  match v.kind, v.stage with
  | .reward, 0 => if M = 0 then 0 else e₀ x
  | _, _ =>
    if Open p.A M (v.rank HP.k) v.stage v.u then
      vecEstimate v.frame (copyBase P HP) p.walk M (v.lineCount (HP := HP))
        (fun q m => v.line (E m).row (E m).vec (v.weights (E m).vec) q) σ x
    else 0

/-- One step of the estimator. -/
@[expose] noncomputable def estStep : Estimates P HP where
  row := rowEst p B E M
  vec := vecEst p e₀ E M

/-- **The estimates** at a budget. -/
noncomputable def estimates (M : ℕ) : Estimates P HP :=
  estStep p B e₀ (fun m => if _h : m < M then estimates m else ⟨0, 0⟩) M
termination_by M

theorem estimates_eq (M : ℕ) : estimates p B e₀ M =
    estStep p B e₀ (fun m => if m < M then estimates p B e₀ m else ⟨0, 0⟩) M := by
  rw [estimates]
  congr 1

/-- The rows of the estimates are the row estimates of the earlier estimates. -/
theorem estimates_row_eq (M : ℕ) :
    (estimates p B e₀ M).row = rowEst p B (estimates p B e₀) M := by
  rw [estimates_eq]
  exact rowEst_congr_below p B _ M _ (fun m hm => ite_eq_left hm)

end Estimate

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
