/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Descriptors
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.LineTerms
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironmentNumbers
public import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.SlackRange
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedTable
import Mathlib.Tactic.Ring

/-!
# The increments of a row as sums over numbers

The increment of a group in a row of a task is one sum of terms, which are numbered by the numbers
below an explicit bound. A number is decoded to a descriptor. If the descriptor is admissible, it
names a word that moves the environment, and a term of a line or of the preparation at the moved
environment. The term counts if the word fits the source and the spectators, which can be tested
without the endpoint, and if it fits the endpoint.

## Main definitions

* `RowFrame.SourceFits`, `RowFrame.TerminalFits`: the tests of a word at the source with the
  spectators, and at the endpoint.
* `Desc.Admissible`: the descriptors that name a term.
* `Desc.pos`, `Desc.val`: the endpoint and the value of a term.
* `descPos`, `descVal`: the endpoint and the value of the term of a number.

## Main results

* `RowFrame.sparse_walk`: the terms of a walk, by numbers.
* `Desc.Admissible.steps_le`, `Desc.Admissible.budget_add_slack_le`, and
  `Desc.Admissible.lineOffset_lt`: the words have length `O(d)`, the budget decrease pays for
  the slack, and the lines have scales below `d`.
* `sparse_rowIncrement`: an increment is the sum of its terms.
* `rowIncrement_eq_zero`: an increment vanishes where no term ends.
* `retained_of_descPos`: the endpoints lie in the mask of the rank.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression
  NormalizedMoments
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime]

/-! ### Walks -/

namespace RowFrame

variable (F : RowFrame P 3) (D₀ : ZMod P) (b : ℕ)

/-- The environment moved by a word, at the terminal exponent `b`. -/
@[expose] def move (b : ℕ) (q : List (WrappedStep 3)) (σ : Environment P 3) : Environment P 3 :=
  pairMove F.source F.terminal (side P F.u) (side P b) q σ

/-- The source is retained, and the word fits it and the spectators. -/
@[expose] def SourceFits (q : List (WrappedStep 3)) (σ : Environment P 3) (x : ZMod P) : Prop :=
  F.X D₀ σ x ∧
    ChannelFits (side P F.u) F.source (CopyPadding.identifier D₀ F.ss x) q (σ F.source) ∧
      ∀ i, i ≠ F.source → i ≠ F.terminal → ChannelFits P i 0 q (σ i)

/-- The endpoint is retained, and the word fits it. -/
@[expose] def TerminalFits (q : List (WrappedStep 3)) (σ : Environment P 3) (y : ZMod P) : Prop :=
  F.Y D₀ b σ y ∧
    ChannelFits (side P b) F.terminal (CopyPadding.identifier D₀ F.st y) q (σ F.terminal)

/-- The tests of the source and of the endpoint. -/
theorem sourceFits_and_terminalFits (q : List (WrappedStep 3)) (σ : Environment P 3)
    (x y : ZMod P) : F.SourceFits D₀ q σ x ∧ F.TerminalFits D₀ b q σ y ↔
      (F.X D₀ σ x ∧ F.Y D₀ b σ y) ∧ PairFits F.source F.terminal (side P F.u) (side P b)
        (CopyPadding.identifier D₀ F.ss x) (CopyPadding.identifier D₀ F.st y) q σ := by
  unfold SourceFits TerminalFits PairFits
  tauto

open Classical in
/-- **The terms of a walk of `n₀` steps, by numbers**: a number of a word and a term at the
environment that the word moves to. -/
theorem sparse_walk {C : Type*} [Fintype C] {n n₀ W : ℕ} (hn : n₀ = 2 * n)
    (hW : letterCount 3 ^ n₀ ≤ W) {x : ZMod P} {Z : Environment P 3 → ZMod P → ZMod P → ℝ}
    {pt : Environment P 3 → C → Option (ZMod P)} {val : Environment P 3 → C → ℝ}
    (h : ∀ σ, SparseSum (pt σ) (val σ) (Z σ x)) (σ : Environment P 3) :
    SparseSum (C := Fin W × C)
      (fun c => if c.1.val < letterCount 3 ^ n₀ ∧ F.SourceFits D₀ (numberedWord n₀ c.1.val) σ x then
        (pt (F.move b (numberedWord n₀ c.1.val) σ) c.2).filter fun y =>
          decide (F.TerminalFits D₀ b (numberedWord n₀ c.1.val) σ y)
        else none)
      (fun c => ((2 : ℝ) ^ (8 * n₀))⁻¹ * val (F.move b (numberedWord n₀ c.1.val) σ) c.2)
      fun y => conditionalWalk (F.X D₀) (F.Y D₀ b) (F.walk D₀ b) (fun _ _ => n) Z σ x y := by
  subst hn
  have hsum := SparseSum.sum_prod fun w : Fin W =>
    (((h (F.move b (numberedWord (2 * n) w.val) σ)).filter
      (F.TerminalFits D₀ b (numberedWord (2 * n) w.val) σ)).ite
        (w.val < letterCount 3 ^ (2 * n) ∧
          F.SourceFits D₀ (numberedWord (2 * n) w.val) σ x)).const_mul
          ((2 : ℝ) ^ (8 * (2 * n)))⁻¹
  intro y
  refine Eq.trans ?_ (hsum y)
  dsimp only
  have hwalk : conditionalWalk (F.X D₀) (F.Y D₀ b) (F.walk D₀ b) (fun _ _ => n) Z σ x y =
      if F.X D₀ σ x ∧ F.Y D₀ b σ y then
        (∑ w ∈ range (letterCount 3 ^ (2 * n)),
          if PairFits F.source F.terminal (side P F.u) (side P b) (CopyPadding.identifier D₀ F.ss x)
            (CopyPadding.identifier D₀ F.st y) (numberedWord (2 * n) w) σ then
          Z (F.move b (numberedWord (2 * n) w) σ) x y else 0) / 2 ^ (16 * n)
      else 0 := by
    convert conditionalWalk_graph_eq_sum_shift F.source F.terminal F.ne (side P F.u) (side P b)
      (side_le P _) (side_le P _) (CopyPadding.identifier D₀ F.ss)
      (CopyPadding.identifier D₀ F.st) (fun _ _ => n) Z σ x y <;> rfl
  refine hwalk.trans ?_
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun w =>
    if w < letterCount 3 ^ (2 * n) ∧ F.SourceFits D₀ (numberedWord (2 * n) w) σ x then
      if F.TerminalFits D₀ b (numberedWord (2 * n) w) σ y then
        Z (F.move b (numberedWord (2 * n) w) σ) x y else 0 else 0) W,
    ← sum_subset (range_subset_range.2 hW) fun w _ hw =>
      ite_eq_right fun hc => hw (mem_range.2 hc.1), div_eq_inv_mul,
    show 8 * (2 * n) = 16 * n by ring]
  split_ifs with hp
  · congr 1
    refine sum_congr rfl fun w hw => ?_
    have hiff := F.sourceFits_and_terminalFits D₀ b (numberedWord (2 * n) w) σ x y
    simp only [← ite_and, mem_range.1 hw, true_and]
    refine ite_congr (propext ⟨fun hf => hiff.2 ⟨hp, hf⟩, fun hf => (hiff.1 hf).2⟩)
      (fun _ => rfl) fun _ => rfl
  · refine (mul_eq_zero_of_right _ (sum_eq_zero fun w _ => ?_)).symm
    rw [← ite_and]
    refine ite_eq_right fun hc => hp ?_
    exact ((F.sourceFits_and_terminalFits D₀ b _ σ x y).1 ⟨hc.1.2, hc.2⟩).1

end RowFrame

/-! ### Differences of budgets -/

open Classical in
/-- The terms of the differences of a table, by numbers: a difference, the number of a word, the
sign, and a term of the table. -/
private theorem RowFrame.sparse_differences (F : RowFrame P 3) (D₀ : ZMod P) (b l M d : ℕ) (k : ℕ)
    {C : Type*} [Fintype C] {x : ZMod P} {Z : ℕ → Environment P 3 → ZMod P → ZMod P → ℝ}
    {pt : ℕ → Environment P 3 → C → Option (ZMod P)} {val : ℕ → Environment P 3 → C → ℝ}
    (hZ : ∀ {m}, m < M → ∀ σ, SparseSum (pt m σ) (val m σ) (Z m σ x))
    (σ : Environment P 3) :
    let h : ℕ → ℤ := lineOffset F.a
    let q (r w : ℕ) : List (WrappedStep 3) := numberedWord (slackSteps l M h d k r) w
    SparseSum (C := Fin d × (Fin (letterCount 3 ^ (4 * l * d)) × (Bool × C)))
      (fun c => if (c.1.val < slackCount M h d k ∧
          c.2.1.val < letterCount 3 ^ slackSteps l M h d k c.1.val) ∧
            F.SourceFits D₀ (q c.1.val c.2.1.val) σ x then
        (pt (slackBudget M h d k c.1.val + if c.2.2.1 then 1 else 0)
          (F.move b (q c.1.val c.2.1.val) σ) c.2.2.2).filter fun y =>
            decide (F.TerminalFits D₀ b (q c.1.val c.2.1.val) σ y)
        else none)
      (fun c => ((2 : ℝ) ^ (8 * slackSteps l M h d k c.1.val))⁻¹ *
        ((if c.2.2.1 then 1 else -1) *
          val (slackBudget M h d k c.1.val + if c.2.2.1 then 1 else 0)
            (F.move b (q c.1.val c.2.1.val) σ) c.2.2.2))
      fun y => ∑ r : Fin d, if r.val < slackCount M h d k then
        conditionalWalk (F.X D₀) (F.Y D₀ b) (F.walk D₀ b)
          (fun _ _ => l * (M - (slackBudget M h d k r.val + 1)))
          (fun σ x y => Z (slackBudget M h d k r.val + 1) σ x y -
            Z (slackBudget M h d k r.val) σ x y) σ x y else 0 := by
  intro h q
  have hdiff (r : Fin d) (hr : r.val < slackCount M h d k) (σ : Environment P 3) :
      SparseSum (C := Bool × C)
        (fun c => pt (slackBudget M h d k r + if c.1 then 1 else 0) σ c.2)
        (fun c => (if c.1 then 1 else -1) *
          val (slackBudget M h d k r + if c.1 then 1 else 0) σ c.2)
        (fun y => Z (slackBudget M h d k r + 1) σ x y - Z (slackBudget M h d k r) σ x y) := by
    have hbudget := slackBudget_succ_add_slack_le hr
    have hd : 0 < d := Nat.zero_lt_of_lt r.isLt
    have hb (b : Bool) := hZ (m := slackBudget M h d k r + if b then 1 else 0) (by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega) σ
    exact SparseSum.sub_bool hb
  intro y
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : r.val < slackCount M h d k
  · simp only [hr, true_and, ↓reduceIte]
    exact F.sparse_walk D₀ b (n := l * (M - (slackBudget M h d k r.val + 1))) rfl
      (Nat.pow_le_pow_right letterCount_pos (slackSteps_le hr)) (Z := fun σ x y =>
        Z (slackBudget M h d k r.val + 1) σ x y - Z (slackBudget M h d k r.val) σ x y)
      (hdiff r hr) σ y
  · simp [hr]

/-! ### The terms of a task -/

section Term

variable {HP : FourthRootHierarchyParams 16 1 16 32 8}

namespace PortSystem

variable {B : HierarchyBase HP} {N : ℕ} [NeZero N] (Q : PortSystem P B N)
  (E : ℕ → Estimates P HP) (τ : RowTask P HP)

/-- The endpoint of a term of a line, or of the preparation. -/
@[expose] noncomputable def termPt (o : Option (LineIx (Fin (HP.m + 1)))) (m : ℕ)
    (σ : Environment P 3) (x : ZMod P) (c : Fin N × Fin N) : Option (ZMod P) :=
  match o with
  | none => if τ.masked then single (Q.pos τ.preparation m σ x) c else none
  | some ix => Q.linePt τ ix m σ x c

/-- The value of a term of a line, or of the preparation, in the estimates `E`. -/
@[expose] noncomputable def termVal (o : Option (LineIx (Fin (HP.m + 1)))) (m : ℕ)
    (σ : Environment P 3) (x : ZMod P) (c : Fin N × Fin N) : ℝ :=
  match o with
  | none => Q.val E τ.preparation m σ x c.1
  | some ix => Q.lineVal E τ ix m σ x c

variable {E} in
omit [NeZero N] in
/-- The selected line or preparation port fits in the line cap. -/
theorem termVal_mem {m : ℕ} (hE : (E m).Shaped) (o : Option (LineIx (Fin (HP.m + 1))))
    (σ : Environment P 3) (x : ZMod P) (c : Fin N × Fin N) :
    Q.termVal E τ o m σ x c ∈ Set.Icc 0 (lineCap HP) := by
  cases o with
  | none =>
    obtain ⟨hl, hu⟩ := Q.val_mem hE τ.preparation σ x c.1
    exact ⟨hl, hu.trans tableCap_le_lineCap⟩
  | some ix => exact Q.lineVal_mem τ hE ix σ x c

end PortSystem

/-- The factor of a line of exponent `k` in a row, or of the preparation. -/
@[expose] noncomputable def termCoef (ζ : ℝ) (τ : RowTask P HP) (k : ℕ)
    (o : Option (LineIx (Fin (HP.m + 1)))) : ℝ :=
  match o with
  | none => ζ
  | some ix => lineSign ix * lineScale P τ.frame.a k

/-- The factor of a line is bounded by the local offset; the preparation factor is at most one. -/
theorem abs_termCoef_le (τ : RowTask P HP) (o : Option (LineIx (Fin (HP.m + 1))))
    {ζ : ℝ} {k d : ℕ} (h : (lineOffset τ.frame.a k).natAbs ≤ d)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 1) : |termCoef ζ τ k o| ≤ 2 ^ d := by
  cases o with
  | none =>
    rw [termCoef, abs_of_nonneg hζ0]
    exact hζ.trans (one_le_pow₀ (by norm_num))
  | some ix =>
    have hs : |lineSign ix| = 1 := by cases ix <;> norm_num [lineSign]
    rw [termCoef, abs_mul, hs, one_mul, abs_of_nonneg (lineScale_nonneg _ _)]
    exact (lineScale_le_pow _ _).trans (pow_le_pow_right₀ (by norm_num) h)

/-- The table of a line in a row, or of the preparation. -/
@[expose] noncomputable def termTable (p : EstimatorParams) (B : HierarchyBase HP)
    (E : ℕ → Estimates P HP) (τ : RowTask P HP) (o : Option (LineIx (Fin (HP.m + 1)))) (m : ℕ)
    (σ : Environment P 3) (x y : ZMod P) : ℝ :=
  match o with
  | none => p.ζ * prepEst E τ m σ x y
  | some ix => (lineOf B p.roof E τ ix).table τ.frame.a m σ x y

/-- The kind names a line of the task with the exponent `k`, or the preparation, for which the
exponent is the one of the task. -/
@[expose] def DescKind.Fits (p : EstimatorParams) (τ : RowTask P HP)
    (κ : DescKind (Fin (HP.m + 1))) (k : ℕ) : Prop :=
  match κ.line k with
  | none => k = τ.frame.a
  | some ix => ix ∈ lineSet p.roof p.pad τ ∧ lineExponent p.roof τ ix = k

instance (p : EstimatorParams) (τ : RowTask P HP) (κ : DescKind (Fin (HP.m + 1))) (k : ℕ) :
    Decidable (κ.Fits p τ k) :=
  match h : κ.line k with
  | none => decidable_of_iff (k = τ.frame.a) (by simp only [DescKind.Fits, h])
  | some ix => decidable_of_iff (ix ∈ lineSet p.roof p.pad τ ∧ lineExponent p.roof τ ix = k)
      (by simp only [DescKind.Fits, h])

/-- The terminal exponent uses the frame's terminal usage for preparation, and the row exponent
for line terms. -/
@[expose] def DescKind.maskExponent {S : Type} (a t : ℕ) : DescKind S → ℕ
  | .prep => t
  | _ => a

/-- The exponent of the terminal mask of the walks for a kind. -/
@[expose] def DescKind.mask {S : Type} (F : RowFrame P 3) (κ : DescKind S) : ℕ :=
  DescKind.maskExponent F.a F.t κ

omit [Fact P.Prime] in
theorem DescKind.le_mask {S : Type} (F : RowFrame P 3) (κ : DescKind S) : F.a ≤ κ.mask F := by
  cases κ <;> first | exact F.usage_le | exact le_rfl

/-- **The table of a line or of the preparation is the sum of its terms.** -/
theorem PortSystem.sparse_term {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ} [NeZero N]
    (Q : PortSystem P B N) {p : EstimatorParams} {τ : RowTask P HP}
    {κ : DescKind (Fin (HP.m + 1))} {k : ℕ} (hκ : κ.Fits p τ k) {m : ℕ}
    (hcover : Q.CoversRowsAt E m) (σ : Environment P 3) (x : ZMod P) :
    SparseSum (Q.termPt τ (κ.line k) m σ x)
      (fun c => termCoef p.ζ τ k (κ.line k) * Q.termVal E τ (κ.line k) m σ x c)
      (termTable p B E τ (κ.line k) m σ x) := by
  unfold DescKind.Fits at hκ
  generalize κ.line k = o at hκ ⊢
  rcases o with _ | ix
  · exact (Q.sparse_prep τ hcover σ x).const_mul p.ζ
  · obtain ⟨hix, rfl⟩ := hκ
    have hx (k : ℕ) (hk : ix = .exact k) : τ.stage = 0 := by
      subst hk
      exact stage_eq_zero_of_exact hix
    have h := (Q.sparse_line τ (n := p.roof) hx hcover σ x).const_mul
      (lineSign ix * lineScale P τ.frame.a (lineExponent p.roof τ ix))
    intro y
    refine Eq.trans ?_ (h y)
    simp only [termTable, RowLine.table, lineOf_k, lineOf_sign, mul_assoc]

/-! ### The terms of a descriptor -/

namespace Desc

variable (D : Desc HP.m)

/-- The exponent of the line of a descriptor, for a task of exponent `a` and the slack `d`. -/
@[expose] def exponent {m : ℕ} (D : Desc m) (a d : ℕ) : ℕ := a + D.offset - d

/-- The line of a descriptor, or none for the preparation. -/
@[expose] def line {m : ℕ} (D : Desc m) (a d : ℕ) : Option (LineIx (Fin (m + 1))) :=
  D.kind.line (D.exponent a d)

/-- The budget of the table that a descriptor reads. -/
@[expose] def budget {m : ℕ} (D : Desc m) (a M d : ℕ) : ℕ :=
  slackBudget M (lineOffset a) d (D.exponent a d) D.diff + if D.sign then 1 else 0

/-- The number of steps of the word of a descriptor. -/
@[expose] def steps {m : ℕ} (D : Desc m) (l a M d : ℕ) : ℕ :=
  slackSteps l M (lineOffset a) d (D.exponent a d) D.diff

/-- The word of a descriptor, with its wraps. -/
@[expose] def letters {m : ℕ} (D : Desc m) (l a M d : ℕ) : List (WrappedStep 3) :=
  numberedWord (D.steps l a M d) D.word

/-- The ports of a descriptor. -/
@[expose] def ports {m : ℕ} (D : Desc m) (N : ℕ) [NeZero N] : Fin N × Fin N :=
  (Fin.ofNat N D.left, Fin.ofNat N D.right)

/-- The descriptors that name a term of the group of slack `d` of a task at the budget `M`: the
exponent is not negative, the kind names a line of the task, the difference belongs to the group,
and the number of the word has the right range. -/
structure Admissible (p : EstimatorParams) (τ : RowTask P HP) (M d : ℕ) : Prop where
  le_offset : d ≤ τ.frame.a + D.offset
  kind_fits : D.kind.Fits p τ (D.exponent τ.frame.a d)
  diff_lt : D.diff < slackCount M (lineOffset τ.frame.a) d (D.exponent τ.frame.a d)
  word_lt : D.word < letterCount 3 ^ D.steps p.walk τ.frame.a M d

variable {D} in
omit [Fact P.Prime] in
/-- Admissibility as the conjunction of its four conditions, grouped as the stored descriptor test
of the digit specification evaluates them. -/
theorem admissible_iff {p : EstimatorParams} {τ : RowTask P HP} {M d : ℕ} :
    D.Admissible p τ M d ↔
      (d ≤ τ.frame.a + D.offset ∧ D.kind.Fits p τ (D.exponent τ.frame.a d)) ∧
        D.diff < slackCount M (lineOffset τ.frame.a) d (D.exponent τ.frame.a d) ∧
          D.word < letterCount 3 ^ D.steps p.walk τ.frame.a M d :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨h₁, h₂⟩, h₃, h₄⟩, fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

instance (p : EstimatorParams) (τ : RowTask P HP) (M d : ℕ) :
    Decidable (D.Admissible p τ M d) :=
  decidable_of_iff _ admissible_iff.symm

section Facts

variable {D} {p : EstimatorParams} {τ : RowTask P HP} {M d : ℕ}

omit [Fact P.Prime] in
/-- The words of admissible descriptors have at most `4 * l * d` steps. -/
theorem Admissible.steps_le (h : D.Admissible p τ M d) :
    D.steps p.walk τ.frame.a M d ≤ 4 * p.walk * d :=
  slackSteps_le h.diff_lt

/-- A descriptor's table clock decreases by the slack whenever its difference is in range. -/
theorem budget_add_slack_le {m a M d : ℕ} (D : Desc m)
    (h : D.diff < slackCount M (lineOffset a) d (D.exponent a d)) :
    D.budget a M d + d ≤ M := by
  have hb := slackBudget_succ_add_slack_le h
  unfold budget
  split_ifs <;> omega

omit [Fact P.Prime] in
/-- An admissible descriptor leaves at least its group's slack when it calls the earlier table. -/
theorem Admissible.budget_add_slack_le (h : D.Admissible p τ M d) :
    D.budget τ.frame.a M d + d ≤ M :=
  D.budget_add_slack_le h.diff_lt

omit [Fact P.Prime] in
/-- Admissible descriptors name lines of small offsets. -/
theorem Admissible.lineOffset_lt (h : D.Admissible p τ M d) :
    (lineOffset τ.frame.a (D.exponent τ.frame.a d)).natAbs < d := by
  have hr := h.diff_lt
  unfold slackCount lastBudget scaleCutoff at hr
  omega

end Facts

/-- The environment that the word of a descriptor moves to. -/
@[expose] def move (τ : RowTask P HP) (l M d : ℕ) (σ : Environment P 3) :
    Environment P 3 :=
  τ.frame.move (D.kind.mask τ.frame) (D.letters l τ.frame.a M d) σ

variable {B : HierarchyBase HP} {N : ℕ} [NeZero N] (Q : PortSystem P B N)
  (E : ℕ → Estimates P HP) (p : EstimatorParams) (τ : RowTask P HP) (M d : ℕ) (σ : Environment P 3)
  (x : ZMod P)

open Classical in
/-- The endpoint of the term of a descriptor: the descriptor is admissible, the word fits the source
and the spectators, and it fits the endpoint of the term of the line at the moved environment. -/
@[expose] noncomputable def pos : Option (ZMod P) :=
  if D.Admissible p τ M d ∧
      τ.frame.SourceFits (copyBase P HP) (D.letters p.walk τ.frame.a M d) σ x then
    (Q.termPt τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ) x
      (D.ports N)).filter fun y => decide (τ.frame.TerminalFits (copyBase P HP)
        (D.kind.mask τ.frame) (D.letters p.walk τ.frame.a M d) σ y)
  else none

open Classical in
/-- Replacing ports at the current budget or later does not change a descriptor's
endpoint. Its admissibility guard ensures that the selected table is earlier. -/
theorem pos_congr_below (Q' : PortSystem P B N) (hbase : Q.base = Q'.base)
    (hpos : ∀ m < M, ∀ task, Q.pos task m = Q'.pos task m) :
    D.pos Q p τ M d σ x = D.pos Q' p τ M d σ x := by
  unfold pos
  split_ifs with h
  · have hm := h.1.budget_add_slack_le
    have hd := h.1.lineOffset_lt
    have he := hpos (D.budget τ.frame.a M d) (by omega)
    congr 1
    cases hl : D.line τ.frame.a d with
    | none => simp only [PortSystem.termPt, he]
    | some ix => exact Q.linePt_congr τ Q' hbase _ he ix _ _ _
  · rfl

/-- The value of the term of a descriptor. -/
@[expose] noncomputable def val (ν : Fin 2) : ℝ :=
  if ν = D.kind.signal then ((2 : ℝ) ^ (8 * D.steps p.walk τ.frame.a M d))⁻¹ *
    ((if D.sign then 1 else -1) *
      (termCoef p.ζ τ (D.exponent τ.frame.a d) (D.line τ.frame.a d) *
        Q.termVal E τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ) x
          (D.ports N)))
  else 0

end Desc

section Number

variable {B : HierarchyBase HP} {N : ℕ} [NeZero N] (Q : PortSystem P B N)
  (E : ℕ → Estimates P HP) (p : EstimatorParams) (τ : RowTask P HP) (M : ℕ) (σ : Environment P 3)
  (x : ZMod P) (j c : ℕ)

/-- The endpoint of the term of a number, in the group `j`. -/
@[expose] noncomputable def descPos : Option (ZMod P) :=
  (Desc.ofNat HP.m N (dyadicSlack (groups M) j) c).pos Q p τ M (dyadicSlack (groups M) j) σ x

/-- The value of the term of a number, in the group `j`. -/
@[expose] noncomputable def descVal (ν : Fin 2) : ℝ :=
  (Desc.ofNat HP.m N (dyadicSlack (groups M) j) c).val Q E p τ M (dyadicSlack (groups M) j) σ x ν

end Number

/-! ### The increment of a group as a sum over kinds and offsets -/

section Increment

variable (p : EstimatorParams) (B : HierarchyBase HP) (E : ℕ → Estimates P HP)
  (τ : RowTask P HP) (M d : ℕ) (σ : Environment P 3) (x : ZMod P)

open Classical in
/-- The differences of a table in a group, at the exponent `k` and the terminal mask `b`. -/
private noncomputable def tableIncrement (b k : ℕ)
    (Z : ℕ → Environment P 3 → ZMod P → ZMod P → ℝ) (y : ZMod P) : ℝ :=
  ∑ r : Fin d, if r.val < slackCount M (lineOffset τ.frame.a) d k then
    conditionalWalk (τ.frame.X (copyBase P HP)) (τ.frame.Y (copyBase P HP) b)
      (τ.frame.walk (copyBase P HP) b)
      (fun _ _ => p.walk * (M - (slackBudget M (lineOffset τ.frame.a) d k r.val + 1)))
      (fun σ x y => Z (slackBudget M (lineOffset τ.frame.a) d k r.val + 1) σ x y -
        Z (slackBudget M (lineOffset τ.frame.a) d k r.val) σ x y) σ x y else 0

variable {M d} in
/-- The increment of a group is one of a prefix between the slacks `2 * d` and `d`. -/
private theorem prefix_sub {V I : Type} {X Y : Environment P 3 → V → Prop}
    [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)] {E' : Type} [Fintype E']
    (G : ∀ x y, Cslib.RotationMap (RetainedPairSlice X Y x y) E') (l : ℕ) (S : Finset I)
    (h : I → ℤ) (Z : I → ℕ → Environment P 3 → V → V → ℝ) {j : ℕ} (hj : j < groups M)
    (hd : dyadicSlack (groups M) j = d) (x y : V) :
    (slackPrefix G l M 2 S h Z d σ x y - if j = 0 then 0 else
      slackPrefix G l M 2 S h Z (dyadicSlack (groups M) (j - 1)) σ x y) =
    ∑ i ∈ S, ∑ r : Fin d, if r.val < slackCount M h d i then
        conditionalWalk X Y G (fun _ _ => l * (M - (slackBudget M h d i r.val + 1)))
          (fun σ x y => Z i (slackBudget M h d i r.val + 1) σ x y -
            Z i (slackBudget M h d i r.val) σ x y) σ x y else 0 := by
  subst hd
  rw [slackPrefix_prev G l M S h Z hj σ x y]
  dsimp only [slackPrefix]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_slack_eq M h _ i

omit [Fact P.Prime] in
private theorem exists_line {κ : DescKind (Fin (HP.m + 1))} {k : ℕ} (hs : 0 = κ.signal)
    (hκ : κ.Fits p τ k) : ∃ ix, κ.line k = some ix ∧ ix ∈ lineSet p.roof p.pad τ ∧
      lineExponent p.roof τ ix = k ∧ ix ≠ .tail ∧ κ.mask τ.frame = τ.frame.a := by
  cases κ with
  | prep => exact absurd hs (by simp [DescKind.signal])
  | direct => exact ⟨.direct k, rfl, hκ.1, hκ.2, by simp, rfl⟩
  | product => exact ⟨.product k, rfl, hκ.1, hκ.2, by simp, rfl⟩
  | neg => exact ⟨.neg, rfl, hκ.1, hκ.2, by simp, rfl⟩
  | exact => exact ⟨.exact k, rfl, hκ.1, hκ.2, by simp, rfl⟩
  | copy i j => exact ⟨.copy k i j, rfl, hκ.1, hκ.2, by simp, rfl⟩

omit [Fact P.Prime] in
private theorem exists_kind {ix : LineIx (Fin (HP.m + 1))} (hix : ix ≠ .tail) (n : ℕ) :
    ∃ κ : DescKind (Fin (HP.m + 1)), 0 = κ.signal ∧
      κ.line (lineExponent n τ ix) = some ix := by
  cases ix with
  | direct k => exact ⟨.direct, rfl, rfl⟩
  | product k => exact ⟨.product, rfl, rfl⟩
  | copy k i j => exact ⟨.copy i j, rfl, rfl⟩
  | neg => exact ⟨.neg, rfl, rfl⟩
  | exact k => exact ⟨.exact, rfl, rfl⟩
  | tail => exact absurd rfl hix

private theorem line_inj {S : Type} {κ κ' : DescKind S} {k : ℕ} {ix : LineIx S}
    (h : κ.line k = some ix) (h' : κ'.line k = some ix) : κ = κ' := by
  have he := h.trans h'.symm
  clear h h'
  cases κ <;> cases κ' <;> simp_all [DescKind.line]

/-- A line that the group reads has a small offset, and a table that is not zero. -/
private theorem tableIncrement_ne_zero {b k : ℕ} {Z : ℕ → Environment P 3 → ZMod P → ZMod P → ℝ}
    {y : ZMod P} (h : tableIncrement p τ M d σ x b k Z y ≠ 0) :
    (τ.frame.a ≤ k + d ∧ k < τ.frame.a + d) ∧ Z ≠ 0 := by
  classical
  refine ⟨?_, ?_⟩
  · by_contra hk
    refine h (sum_eq_zero fun r _ => ite_eq_right ?_)
    unfold slackCount lastBudget scaleCutoff lineOffset
    omega
  · rintro rfl
    refine h (sum_eq_zero fun r _ => ite_eq_right_iff.2 fun _ => ?_)
    refine abs_nonpos_iff.1 (abs_conditionalWalk_le _ _ (fun σ => ?_) σ)
    simp

open Classical in
/-- The increment as a sum over kinds and offsets. -/
private theorem rowIncrement_eq_sum {j : ℕ} (hj : j < groups M)
    (hd : dyadicSlack (groups M) j = d) (y : ZMod P) (ν : Fin 2) :
    rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
      (lineOf B p.roof E τ) (prepEst E τ) M σ x j y ν =
    ∑ q : DescKind (Fin (HP.m + 1)) × Fin (2 * d),
      if (d ≤ τ.frame.a + q.2.val ∧ q.1.Fits p τ (τ.frame.a + q.2.val - d)) ∧
          ν = q.1.signal then
        tableIncrement p τ M d σ x (q.1.mask τ.frame) (τ.frame.a + q.2.val - d)
          (termTable p B E τ (q.1.line (τ.frame.a + q.2.val - d))) y
      else 0 := by
  have hdpos : 0 < d := hd ▸ dyadicSlack_pos (groups M) j
  by_cases hν : ν = 0
  · subst hν
    have hL : rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
        (lineOf B p.roof E τ) (prepEst E τ) M σ x j y 0 =
        ∑ ix ∈ lineSet p.roof p.pad τ, tableIncrement p τ M d σ x τ.frame.a
          (lineExponent p.roof τ ix) (termTable p B E τ (some ix)) y := by
      unfold rowIncrement prefixIncrement scheduledPrefix
      simp only [↓reduceIte]
      rw [hd]
      refine (prefix_sub σ _ p.walk _ _ _ hj hd x y).trans (sum_congr rfl fun ix _ => ?_)
      simp only [tableIncrement, termTable, slackCount, slackBudget, lineOf_k]
      rfl
    let good (ix : LineIx (Fin (HP.m + 1))) : Prop := ix ≠ .tail ∧
      τ.frame.a ≤ lineExponent p.roof τ ix + d ∧ lineExponent p.roof τ ix < τ.frame.a + d
    have hgood (ix : LineIx (Fin (HP.m + 1))) (_ : ix ∈ lineSet p.roof p.pad τ)
        (hne : tableIncrement p τ M d σ x τ.frame.a (lineExponent p.roof τ ix)
          (termTable p B E τ (some ix)) y ≠ 0) : good ix := by
      obtain ⟨hk, hZ⟩ := tableIncrement_ne_zero p τ M d σ x hne
      refine ⟨?_, hk⟩
      rintro rfl
      refine hZ ?_
      funext m σ x y
      simp [termTable, RowLine.table, lineOf, tailLine]
    rw [hL, ← sum_filter_of_ne hgood, ← sum_filter]
    symm
    refine sum_bij (fun q _ => (q.1.line (τ.frame.a + q.2.val - d)).getD .tail) ?_ ?_ ?_ ?_
    · rintro ⟨κ, o⟩ hq
      obtain ⟨⟨ho, hκ⟩, hs⟩ := (mem_filter.1 hq).2
      obtain ⟨ix, hix, hmem, hk, htail, -⟩ := exists_line p τ hs hκ
      simp only [hix, Option.getD_some]
      refine mem_filter.2 ⟨hmem, htail, ?_⟩
      have := o.isLt
      dsimp only at hk ho
      omega
    · rintro ⟨κ, o⟩ hq ⟨κ', o'⟩ hq' he
      obtain ⟨⟨ho, hκ⟩, hs⟩ := (mem_filter.1 hq).2
      obtain ⟨⟨ho', hκ'⟩, hs'⟩ := (mem_filter.1 hq').2
      obtain ⟨ix, hix, -, hk, -, -⟩ := exists_line p τ hs hκ
      obtain ⟨ix', hix', -, hk', -, -⟩ := exists_line p τ hs' hκ'
      simp only [hix, hix', Option.getD_some] at he
      subst he
      dsimp only at ho ho' hk hk' hix hix'
      obtain rfl : o = o' := Fin.ext (by omega)
      rw [line_inj hix hix']
    · intro ix hix
      obtain ⟨hmem, htail, h₁, h₂⟩ := mem_filter.1 hix
      obtain ⟨κ, hs, hκ⟩ := exists_kind τ htail p.roof
      have hk : τ.frame.a + (lineExponent p.roof τ ix + d - τ.frame.a) - d =
          lineExponent p.roof τ ix := by omega
      refine ⟨(κ, ⟨lineExponent p.roof τ ix + d - τ.frame.a, by omega⟩),
        mem_filter.2 ⟨mem_univ _, ⟨?_, ?_⟩, hs⟩, ?_⟩
      · dsimp only
        omega
      · simp only [hk, DescKind.Fits, hκ, hmem, and_self]
      · simp only [hk, hκ, Option.getD_some]
    · rintro ⟨κ, o⟩ hq
      obtain ⟨⟨ho, hκ⟩, hs⟩ := (mem_filter.1 hq).2
      obtain ⟨ix, hix, -, hk, -, hmask⟩ := exists_line p τ hs hκ
      dsimp only at hix hk hmask ⊢
      rw [hix, hmask, Option.getD_some, hk]
  · obtain rfl : ν = 1 := by omega
    have hL : rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
        (lineOf B p.roof E τ) (prepEst E τ) M σ x j y 1 =
        tableIncrement p τ M d σ x τ.frame.t τ.frame.a (termTable p B E τ none) y := by
      unfold rowIncrement prefixIncrement scheduledPrefix
      simp only [one_ne_zero, ↓reduceIte]
      rw [hd]
      refine (prefix_sub σ _ p.walk _ _ _ hj hd x y).trans ?_
      have h0 : lineOffset τ.frame.a τ.frame.a = 0 := by simp [lineOffset]
      simp only [sum_singleton, tableIncrement, termTable, slackCount, slackBudget, h0]
      rfl
    have hk : τ.frame.a + d - d = τ.frame.a := by omega
    rw [hL, sum_eq_single (.prep, ⟨d, by omega⟩)]
    · simp only [hk, DescKind.Fits, DescKind.line, DescKind.signal, DescKind.mask,
        DescKind.maskExponent, and_self,
        le_add_iff_nonneg_left, zero_le, ↓reduceIte]
    · rintro ⟨κ, o⟩ - hne
      refine ite_eq_right fun ⟨⟨ho, hκ⟩, hs⟩ => hne ?_
      obtain rfl : κ = .prep := by
        cases κ <;> first | rfl | exact absurd hs (by simp [DescKind.signal])
      have hk' : τ.frame.a + o.val - d = τ.frame.a := hκ
      dsimp only at ho
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    · exact fun h => absurd (mem_univ _) h

end Increment

/-! ### The increment of a group as a sum over numbers -/

/-- The fields of the descriptors in range, with the kind and the offset first. -/
private abbrev DescIx (m l N d : ℕ) : Type :=
  (DescKind (Fin (m + 1)) × Fin (2 * d)) ×
    (Fin d × (Fin (letterCount 3 ^ (4 * l * d)) × (Bool × (Fin N × Fin N))))

/-- The descriptors in range are tuples of fields. -/
private def descIxEquiv (m l N d : ℕ) : {D : Desc m // D.InRange l N d} ≃ DescIx m l N d where
  toFun D := ((D.val.kind, ⟨D.val.offset, D.property.offset_lt⟩),
    (⟨D.val.diff, D.property.diff_lt⟩, (⟨D.val.word, D.property.word_lt⟩,
      (D.val.sign, (⟨D.val.left, D.property.left_lt⟩, ⟨D.val.right, D.property.right_lt⟩)))))
  invFun
    | ((κ, o), (r, (w, (s, (i, j))))) =>
      ⟨⟨s, κ, o.val, r.val, i.val, j.val, w.val⟩, o.isLt, r.isLt, i.isLt, j.isLt, w.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Main

variable {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ} [NeZero N]
  (Q : PortSystem P B N) (p : EstimatorParams) (τ : RowTask P HP) {M : ℕ} (σ : Environment P 3)
  (x : ZMod P) {j : ℕ}

/-- The increment of a group as a sum over tuples of fields. -/
private theorem sparse_tuples (hcover : ∀ {m}, m < M → Q.CoversRowsAt E m)
    (hj : j < groups M) {d : ℕ} (hd : dyadicSlack (groups M) j = d) (ν : Fin 2) :
    SparseSum (C := DescIx HP.m p.walk N d)
      (fun c => ((descIxEquiv HP.m p.walk N d).symm c).val.pos Q p τ M d σ x)
      (fun c => ((descIxEquiv HP.m p.walk N d).symm c).val.val Q E p τ M d σ x ν)
      (fun y => rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
        (lineOf B p.roof E τ) (prepEst E τ) M σ x j y ν) := by
  classical
  intro y
  dsimp only
  rw [rowIncrement_eq_sum p B E τ M d σ x hj hd y ν]
  refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
  refine sum_congr rfl fun q _ => ?_
  obtain ⟨κ, o⟩ := q
  by_cases hq : (d ≤ τ.frame.a + o.val ∧ κ.Fits p τ (τ.frame.a + o.val - d)) ∧ ν = κ.signal
  · rw [ite_eq_left hq]
    obtain ⟨hκ, hν⟩ := hq
    refine (τ.frame.sparse_differences (copyBase P HP) (κ.mask τ.frame) p.walk M d
      (τ.frame.a + o.val - d) (x := x) (fun hm σ' => Q.sparse_term hκ.2 (hcover hm) σ' x)
      σ y).trans ?_
    refine sum_congr rfl fun c _ => ?_
    simp only [descIxEquiv, Equiv.coe_fn_symm_mk, Desc.pos, Desc.val, Desc.admissible_iff,
      Desc.exponent, hκ, hν, true_and, ↓reduceIte, Desc.letters, Desc.steps, Desc.budget, Desc.line,
      Desc.move, Desc.ports, Fin.ofNat_eq_cast, Fin.cast_val_eq_self, Prod.mk.eta]
    congr!
  · rw [ite_eq_right hq]
    refine (sum_eq_zero fun c _ => ite_eq_right_iff.2 fun hpos => ?_).symm
    by_cases hν : ν = κ.signal
    · refine absurd hpos ?_
      have hadm : ¬((descIxEquiv HP.m p.walk N d).symm ((κ, o), c)).val.Admissible p τ M d :=
        fun h => hq ⟨⟨h.le_offset, h.kind_fits⟩, hν⟩
      simp [Desc.pos, hadm]
    · exact ite_eq_right hν

/-- **The terms of an increment**, by numbers: the increment of group `j` is the sum of the
descriptors below `descCount`. Only the tables at strictly smaller budgets need port coverage. -/
theorem sparse_rowIncrement (hcover : ∀ {m}, m < M → Q.CoversRowsAt E m)
    (hj : j < groups M) (ν : Fin 2) :
    SparseSum (C := Fin (descCount HP.m p.walk N (dyadicSlack (groups M) j)))
      (fun c => descPos Q p τ M σ x j c.val) (fun c => descVal Q E p τ M σ x j c.val ν)
      (fun y => rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
        (lineOf B p.roof E τ) (prepEst E τ) M σ x j y ν) :=
  (sparse_tuples Q p τ σ x hcover hj rfl ν).reindex
    ((Desc.equivFin HP.m p.walk N (dyadicSlack (groups M) j)).trans (descIxEquiv HP.m p.walk N _))

/-- An increment vanishes where no term ends. -/
theorem rowIncrement_eq_zero (hcover : ∀ {m}, m < M → Q.CoversRowsAt E m)
    (hj : j < groups M) (y : ZMod P)
    (hy : ∀ c < descCount HP.m p.walk N (dyadicSlack (groups M) j),
      descPos Q p τ M σ x j c ≠ some y) :
    rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
      (lineOf B p.roof E τ) (prepEst E τ) M σ x j y = 0 :=
  funext fun ν => (sparse_rowIncrement Q p τ σ x hcover hj ν).eq_zero fun c => hy c.val c.isLt

variable {Q p τ σ x} in
/-- The endpoints of the terms lie in the mask of the rank. -/
theorem retained_of_descPos {c : ℕ} {y : ZMod P} (h : descPos Q p τ M σ x j c = some y) :
    τ.frame.Y (copyBase P HP) τ.frame.a σ y := by
  classical
  unfold descPos Desc.pos at h
  split_ifs at h
  obtain ⟨-, hf⟩ := Option.filter_eq_some_iff.1 h
  exact retainedMask_mono (DescKind.le_mask τ.frame _) (of_decide_eq_true hf).1

end Main

end Term

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
