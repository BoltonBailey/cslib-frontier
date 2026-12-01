/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.Primitives
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uncompiled stream query schedules for smooth estimators and row compression

This module composes the uncompiled `StreamSchedule` helpers of
`CslibFrontier.Computability.StreamArithmetic.Primitives` into exact signed-digit query schedules
for smooth estimator and row-compression building blocks as intermediate steps after, and not
formalizations of, [OpenAI2026LogSpace, Sections 4.1, 8.2, 10.2--10.6]. Native Turing-machine or
counter-program space realization remains open and is tracked in #9181.

Because `QueryProg` continuations are arbitrary host Lean functions, every `StreamSchedule` below
certifies only exact signed-digit stream evaluation (`emits_signed`, `emits_exact`) and
digit-query index lookahead (`j ≤ t + lookaheadCoeff * slack`), with `lookaheadCoeff` depending
only on `κ` and child lookahead coefficients (not on `d`, `m`, `n`, `K`, or `items`). No
uniformity, computability, or Turing-machine workspace bound is claimed. For
`Cslib.RowCompression.newDefault` and `Cslib.RowCompression.update`, intermediate piecewise-linear
combinations whose unscaled range exceeds `[-1, 1]` are evaluated at dyadically rescaled
magnitudes (`/ 4`, `/ 16`, `/ 32`, `/ 64`) inside `[-1, 1]` and restored to exact unscaled values
via `shiftClip`.

## Main definitions

* `Cslib.StreamArithmetic.FixedSchedule` and `Cslib.StreamArithmetic.FixedSchedule.guardStruct`:
  helper bundle pinning `slack`, `ValidEnv`, and `targetVal` in its type so DAG combinators expose
  their specification without unfolding multi-stage compositions.
* `Cslib.StreamArithmetic.StreamSchedule.abs`: exact absolute-value query schedule
  `|S| = max S (-S)`.
* `Cslib.StreamArithmetic.clippedAtomInvSchedule`: uncompiled query schedule computing
  `1 / (2 * max (1 / 2) (min 1 q))`.
* `Cslib.StreamArithmetic.polynomialTransition4Schedule`,
  `Cslib.StreamArithmetic.dyadicSwitchNormSchedule`,
  `Cslib.StreamArithmetic.dyadicWeightNormSchedule`: uncompiled query schedules computing
  `Cslib.polynomialTransition4`, `Cslib.SignedDigitStream.dyadicSwitch`, and
  `Cslib.SignedDigitStream.dyadicWeight`.
* `Cslib.StreamArithmetic.invScaledNormSchedule`, `Cslib.StreamArithmetic.invOneAddScaledSchedule`,
  `Cslib.StreamArithmetic.rationalRamp4NormSchedule`: uncompiled query schedules computing the
  dyadic reciprocal leaf factor, `1 / (1 + max 0 (2 ^ m * q))`, and
  `Cslib.rationalRamp4Unit (2 ^ m * q) / 2 ^ m` for `m ≤ κ * d`.
* `Cslib.StreamArithmetic.RowStreamIdx`, `Cslib.StreamArithmetic.RowSupportValidEnv`,
  `Cslib.StreamArithmetic.RowUpdateValidEnv`: operand stream index and normalized environment
  preconditions for two-coordinate row compression (`Cslib.RowCompression`).
* `Cslib.StreamArithmetic.rowCompressionThresholdSchedule`,
  `Cslib.StreamArithmetic.rowCompressionNewDefaultPrimSchedule`,
  `Cslib.StreamArithmetic.rowCompressionUpdatePrimSchedule`,
  `Cslib.StreamArithmetic.rowCompressionNewDefaultSchedule`,
  `Cslib.StreamArithmetic.rowCompressionUpdateSchedule`: uncompiled primitive and composite query
  schedules for `Cslib.RowCompression.threshold`, `Cslib.RowCompression.newDefault`, and
  `Cslib.RowCompression.update`.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Sections 4.1, 8.2, and 10.2--10.6 (23 September 2026, revision `7ef5c0cc`, not peer reviewed).
-/

public section

namespace Cslib.StreamArithmetic

open Cslib.SignedDigitStream Finset

universe u u' v

section FixedScheduleCombinators

/-- Uncompiled stream query schedule pinned to slack `d`, environment validity predicate `V`, and
semantic function `valFn` in its type (intermediate helper; not a machine-space certificate, see
#9181). Keeping combinator bodies non-`@[expose]` while exposing `FixedSchedule.toSchedule` makes
`.slack`, `.ValidEnv`, and `.targetVal` reduce in one step without unfolding multi-stage arithmetic
DAGs. -/
structure FixedSchedule {Op : Type u} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d)
    (V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop)
    (valFn : (Op → ℝ) → (Struct → Bool) → ℝ) where
  /-- Underlying `StreamSchedule` packaged by this `FixedSchedule`. -/
  inner : StreamSchedule Op Struct
  slack_eq : inner.slack = d
  valid_imp : ∀ {env sEnv}, V env sEnv → inner.ValidEnv env sEnv
  target_eq : ∀ {env sEnv}, V env sEnv →
    inner.targetVal (fun op => streamVal (env op)) sEnv =
      valFn (fun op => streamVal (env op)) sEnv

/-- Project a `FixedSchedule` back to a `StreamSchedule` with immediate definitional access to
`slack := d`, `ValidEnv := V`, and `targetVal := valFn`. -/
@[expose] noncomputable def FixedSchedule.toSchedule {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d}
    {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {valFn : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F : FixedSchedule d hd V valFn) : StreamSchedule Op Struct where
  slack := d
  slack_pos := hd
  ValidEnv := V
  targetVal := valFn
  digitProg := F.inner.digitProg
  lookaheadCoeff := F.inner.lookaheadCoeff
  abs_targetVal_le_one hV := by
    rw [← F.target_eq hV]
    exact F.inner.abs_targetVal_le_one (F.valid_imp hV)
  emits_signed hV := F.inner.emits_signed (F.valid_imp hV)
  emits_exact hV := by
    rw [F.inner.emits_exact (F.valid_imp hV), F.target_eq hV]
  lookahead t env sEnv _ _ hev := by
    have h := F.inner.lookahead t env sEnv hev
    rwa [F.slack_eq] at h

/-- Wrap any `StreamSchedule` as a `FixedSchedule`. -/
noncomputable def FixedSchedule.ofSchedule {Op : Type u} {Struct : Type v}
    (S : StreamSchedule Op Struct) :
    FixedSchedule S.slack S.slack_pos S.ValidEnv S.targetVal where
  inner := S
  slack_eq := rfl
  valid_imp h := h
  target_eq _ := rfl

/-- Strengthen the precondition of a `FixedSchedule` to `V₂`. -/
noncomputable def FixedSchedule.weaken {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d}
    {V₁ V₂ : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F : FixedSchedule d hd V₁ f)
    (hV : ∀ {env sEnv}, V₂ env sEnv → V₁ env sEnv) :
    FixedSchedule d hd V₂ f where
  inner := F.inner
  slack_eq := F.slack_eq
  valid_imp h := F.valid_imp (hV h)
  target_eq h := F.target_eq (hV h)

/-- Replace the semantic value function of a `FixedSchedule` with an extensionally equal expression
on valid environments. -/
noncomputable def FixedSchedule.congrVal {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d}
    {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F : FixedSchedule d hd V f)
    (g : (Op → ℝ) → (Struct → Bool) → ℝ)
    (hEq : ∀ {env sEnv}, V env sEnv →
      f (fun op => streamVal (env op)) sEnv =
        g (fun op => streamVal (env op)) sEnv) :
    FixedSchedule d hd V g where
  inner := F.inner
  slack_eq := F.slack_eq
  valid_imp := F.valid_imp
  target_eq h := (F.target_eq h).trans (hEq h)

/-- Constant rational `FixedSchedule` for `|q| ≤ 1`. -/
noncomputable def FixedSchedule.const {Op : Type u} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop)
    (q : ℚ) (hq : |q| ≤ 1) :
    FixedSchedule d hd V (fun _ _ => (q : ℝ)) where
  inner := ratSchedule d hd q hq
  slack_eq := rfl
  valid_imp _ := trivial
  target_eq _ := rfl

/-- Variable `FixedSchedule` reading operand stream `op` under `V`. -/
noncomputable def FixedSchedule.var {Op : Type u} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop)
    (op : Op) (hOp : ∀ {env sEnv}, V env sEnv → IsNormSignedStream (env op)) :
    FixedSchedule d hd V (fun val _ => val op) where
  inner := varSchedule d hd op
  slack_eq := rfl
  valid_imp h := hOp h
  target_eq _ := rfl

/-- Exact negation on `FixedSchedule`. -/
noncomputable def FixedSchedule.neg {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F : FixedSchedule d hd V f) :
    FixedSchedule d hd V (fun val sEnv => -f val sEnv) where
  inner := F.toSchedule.neg
  slack_eq := rfl
  valid_imp h := h
  target_eq _ := rfl

/-- Exact pairwise average `(F₁ + F₂) / 2` on `FixedSchedule`. -/
noncomputable def FixedSchedule.pairAvg {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f₁ f₂ : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F₁ : FixedSchedule d hd V f₁) (F₂ : FixedSchedule d hd V f₂) :
    FixedSchedule d hd V (fun val sEnv => (f₁ val sEnv + f₂ val sEnv) / 2) where
  inner := F₁.toSchedule.pairAvg F₂.toSchedule rfl
  slack_eq := rfl
  valid_imp h := ⟨h, h⟩
  target_eq _ := rfl

/-- Exact binary maximum on `FixedSchedule`. -/
noncomputable def FixedSchedule.max {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f₁ f₂ : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F₁ : FixedSchedule d hd V f₁) (F₂ : FixedSchedule d hd V f₂) :
    FixedSchedule d hd V (fun val sEnv => Max.max (f₁ val sEnv) (f₂ val sEnv)) where
  inner := F₁.toSchedule.max F₂.toSchedule rfl
  slack_eq := rfl
  valid_imp h := ⟨h, h⟩
  target_eq _ := rfl

/-- Exact binary minimum on `FixedSchedule`. -/
noncomputable def FixedSchedule.min {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f₁ f₂ : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F₁ : FixedSchedule d hd V f₁) (F₂ : FixedSchedule d hd V f₂) :
    FixedSchedule d hd V (fun val sEnv => Min.min (f₁ val sEnv) (f₂ val sEnv)) where
  inner := F₁.toSchedule.min F₂.toSchedule rfl
  slack_eq := rfl
  valid_imp h := ⟨h, h⟩
  target_eq _ := rfl

/-- Exact stream multiplication on `FixedSchedule`. -/
noncomputable def FixedSchedule.mul {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f₁ f₂ : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F₁ : FixedSchedule d hd V f₁) (F₂ : FixedSchedule d hd V f₂) :
    FixedSchedule d hd V (fun val sEnv => f₁ val sEnv * f₂ val sEnv) where
  inner := F₁.toSchedule.mul F₂.toSchedule rfl
  slack_eq := rfl
  valid_imp h := ⟨h, h⟩
  target_eq _ := rfl

/-- Exact absolute value `|F| = max F (-F)` on `FixedSchedule`. -/
noncomputable def FixedSchedule.abs {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F : FixedSchedule d hd V f) :
    FixedSchedule d hd V (fun val sEnv => |f val sEnv|) :=
  (F.max F.neg).congrVal (fun val sEnv => |f val sEnv|)
    (fun _ => abs_eq_max_neg.symm)

/-- Exact absolute-value query schedule `|S| = max S (-S)`. -/
@[expose] noncomputable def StreamSchedule.abs {Op : Type u} {Struct : Type v}
    (S : StreamSchedule Op Struct) : StreamSchedule Op Struct :=
  (FixedSchedule.ofSchedule S).abs.toSchedule

/-- Exact shift-and-clip `max (-1) (min 1 (2 ^ v * F))` on `FixedSchedule`. -/
noncomputable def FixedSchedule.shiftClip {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F : FixedSchedule d hd V f) (v : ℤ) (κ : ℕ) (hv : v ≤ ((κ * d : ℕ) : ℤ)) :
    FixedSchedule d hd V (fun val sEnv => shiftClipVal v (f val sEnv)) where
  inner := F.toSchedule.shiftClip v κ hv
  slack_eq := rfl
  valid_imp h := h
  target_eq _ := rfl

/-- Exact `[1 / 4, 1]` scaled reciprocal `1 / (64 * F)` on `FixedSchedule`. -/
noncomputable def FixedSchedule.recip64 {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F : FixedSchedule d hd V f)
    (hMem : ∀ {env sEnv}, V env sEnv →
      f (fun op => streamVal (env op)) sEnv ∈ Set.Icc (1 / 4 : ℝ) 1) :
    FixedSchedule d hd V (fun val sEnv => 1 / (64 * f val sEnv)) where
  inner := F.toSchedule.recip64
  slack_eq := rfl
  valid_imp h := ⟨h, hMem h⟩
  target_eq _ := rfl

/-- Static parameter conditional branch on `FixedSchedule`. -/
noncomputable def FixedSchedule.dite {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    (P : Prop) [Decidable P]
    {f₁ : P → (Op → ℝ) → (Struct → Bool) → ℝ}
    {f₂ : ¬ P → (Op → ℝ) → (Struct → Bool) → ℝ}
    (F₁ : (h : P) → FixedSchedule d hd V (f₁ h))
    (F₂ : (h : ¬ P) → FixedSchedule d hd V (f₂ h)) :
    FixedSchedule d hd V (fun val sEnv => if h : P then f₁ h val sEnv else f₂ h val sEnv) :=
  if hP : P then
    (F₁ hP).congrVal _ (fun _ => by simp only [hP, ↓reduceDIte])
  else
    (F₂ hP).congrVal _ (fun _ => by simp only [hP, ↓reduceDIte])

/-- Structural indicator guard on `FixedSchedule`: emits `F` when `sEnv sOp = true` and `0` when
`sEnv sOp = false`, requiring `V` only when `sEnv sOp = true`. -/
noncomputable def FixedSchedule.guardStruct {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F : FixedSchedule d hd V f) (sOp : Struct) :
    FixedSchedule d hd (fun env sEnv => sEnv sOp = true → V env sEnv)
      (fun val sEnv => if sEnv sOp then f val sEnv else 0) where
  inner := F.toSchedule.guardStruct sOp
  slack_eq := rfl
  valid_imp h := h
  target_eq _ := rfl

private theorem FixedSchedule.lookahead_dite {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    (P : Prop) [Decidable P]
    {f₁ : P → (Op → ℝ) → (Struct → Bool) → ℝ}
    {f₂ : ¬ P → (Op → ℝ) → (Struct → Bool) → ℝ}
    (F₁ : (h : P) → FixedSchedule d hd V (f₁ h))
    (F₂ : (h : ¬ P) → FixedSchedule d hd V (f₂ h)) :
    (FixedSchedule.dite P F₁ F₂).inner.lookaheadCoeff =
      if hP : P then (F₁ hP).inner.lookaheadCoeff else (F₂ hP).inner.lookaheadCoeff := by
  unfold FixedSchedule.dite
  split_ifs with hP <;> rfl

private theorem FixedSchedule.lookahead_const {Op : Type u} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop)
    (q : ℚ) (hq : |q| ≤ 1) :
    (FixedSchedule.const (Struct := Struct) d hd V q hq).inner.lookaheadCoeff = 0 :=
  rfl

private theorem FixedSchedule.lookahead_var {Op : Type u} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop)
    (op : Op) (hOp : ∀ {env sEnv}, V env sEnv → IsNormSignedStream (env op)) :
    (FixedSchedule.var (Struct := Struct) d hd V op hOp).inner.lookaheadCoeff = 0 :=
  rfl

private theorem FixedSchedule.lookahead_neg {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F : FixedSchedule d hd V f) :
    F.neg.inner.lookaheadCoeff = F.inner.lookaheadCoeff :=
  rfl

private theorem FixedSchedule.lookahead_pairAvg {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f₁ f₂ : (Op → ℝ) → (Struct → Bool) → ℝ}
    (A : FixedSchedule d hd V f₁) (B : FixedSchedule d hd V f₂) :
    (A.pairAvg B).inner.lookaheadCoeff =
      4 + Max.max A.inner.lookaheadCoeff B.inner.lookaheadCoeff :=
  rfl

private theorem FixedSchedule.lookahead_max {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f₁ f₂ : (Op → ℝ) → (Struct → Bool) → ℝ}
    (A : FixedSchedule d hd V f₁) (B : FixedSchedule d hd V f₂) :
    (A.max B).inner.lookaheadCoeff = 4 + Max.max A.inner.lookaheadCoeff B.inner.lookaheadCoeff :=
  rfl

private theorem FixedSchedule.lookahead_min {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f₁ f₂ : (Op → ℝ) → (Struct → Bool) → ℝ}
    (A : FixedSchedule d hd V f₁) (B : FixedSchedule d hd V f₂) :
    (A.min B).inner.lookaheadCoeff = 4 + Max.max A.inner.lookaheadCoeff B.inner.lookaheadCoeff :=
  rfl

private theorem FixedSchedule.lookahead_mul {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f₁ f₂ : (Op → ℝ) → (Struct → Bool) → ℝ}
    (A : FixedSchedule d hd V f₁) (B : FixedSchedule d hd V f₂) :
    (A.mul B).inner.lookaheadCoeff = 16 + Max.max A.inner.lookaheadCoeff B.inner.lookaheadCoeff :=
  rfl

private theorem FixedSchedule.lookahead_abs {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F : FixedSchedule d hd V f) :
    F.abs.inner.lookaheadCoeff = 4 + Max.max F.inner.lookaheadCoeff F.inner.lookaheadCoeff :=
  rfl

private theorem FixedSchedule.lookahead_shiftClip {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F : FixedSchedule d hd V f) (v : ℤ) (κ : ℕ) (hv : v ≤ ((κ * d : ℕ) : ℤ)) :
    (F.shiftClip v κ hv).inner.lookaheadCoeff = (κ + 4) + F.inner.lookaheadCoeff :=
  rfl

private theorem FixedSchedule.lookahead_recip64 {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f : (Op → ℝ) → (Struct → Bool) → ℝ}
    (F : FixedSchedule d hd V f)
    (hMem : ∀ {env sEnv}, V env sEnv →
      f (fun op => streamVal (env op)) sEnv ∈ Set.Icc (1 / 4 : ℝ) 1) :
    (F.recip64 hMem).inner.lookaheadCoeff = 28 + F.inner.lookaheadCoeff :=
  rfl

private theorem shiftClipVal_eq_of_mul_eq {v : ℤ} {x y : ℝ}
    (hmul : (2 : ℝ) ^ v * x = y) (hlo : -1 ≤ y) (hhi : y ≤ 1) :
    shiftClipVal v x = y := by
  unfold shiftClipVal
  rw [hmul, min_eq_right hhi, max_eq_right hlo]

private theorem shiftClipVal_sub_of_mem_unit {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    shiftClipVal 1 ((a + -b) / 2) = a - b :=
  shiftClipVal_eq_of_mul_eq (by norm_num; ring) (by linarith) (by linarith)

end FixedScheduleCombinators

section ClippedAtomAndPolynomialSwitch

/-- Uncompiled `FixedSchedule` computing the clipped stochastic-atom inverse
`1 / (2 * max (1 / 2) (min 1 (S.targetVal val sEnv)))` (not a machine-space certificate; see
#9181). -/
noncomputable def clippedAtomInvFixed {Op : Type u} {Struct : Type v}
    (S : StreamSchedule Op Struct) :
    FixedSchedule S.slack S.slack_pos S.ValidEnv
      (fun val sEnv => 1 / (2 * Max.max (1 / 2) (Min.min 1 (S.targetVal val sEnv)))) :=
  let d := S.slack
  let hd := S.slack_pos
  let V := S.ValidEnv
  let SF := FixedSchedule.ofSchedule S
  let halfF := FixedSchedule.const d hd V (1 / 2) (by norm_num)
  let oneF := FixedSchedule.const d hd V 1 (by norm_num)
  let clamped := (halfF.max (oneF.min SF)).congrVal
    (fun val sEnv => Max.max (1 / 2) (Min.min 1 (S.targetVal val sEnv)))
    (fun _ => by push_cast; rfl)
  let inv64 := clamped.recip64 (fun _ => clippedAtomDenom_mem_Icc _)
  let shifted := inv64.shiftClip 5 5 (by exact_mod_cast Nat.le_mul_of_pos_right 5 hd)
  shifted.congrVal
    (fun val sEnv => 1 / (2 * Max.max (1 / 2) (Min.min 1 (S.targetVal val sEnv))))
    (fun _ => shiftClipVal_clippedAtomInv _)

/-- Uncompiled `StreamSchedule` computing the clipped stochastic-atom inverse
`1 / (2 * max (1 / 2) (min 1 (S.targetVal val sEnv)))` (helper; not a machine-space certificate,
see #9181). -/
@[expose] noncomputable def clippedAtomInvSchedule {Op : Type u} {Struct : Type v}
    (S : StreamSchedule Op Struct) : StreamSchedule Op Struct :=
  (clippedAtomInvFixed S).toSchedule

/-- Uncompiled `FixedSchedule` computing the degree-7 smooth switch
`Cslib.polynomialTransition4 (f val sEnv)`. -/
noncomputable def polynomialTransition4Fixed {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f : (Op → ℝ) → (Struct → Bool) → ℝ}
    (SF : FixedSchedule d hd V f) :
    FixedSchedule d hd V (fun val sEnv => Cslib.polynomialTransition4 (f val sEnv)) :=
  let zeroF := FixedSchedule.const d hd V 0 (by norm_num)
  let oneF := FixedSchedule.const d hd V 1 (by norm_num)
  let uF := (zeroF.max (oneF.min SF)).congrVal
    (fun val sEnv => Max.max 0 (Min.min 1 (f val sEnv)))
    (fun _ => by push_cast; rfl)
  let oneMinusU := ((oneF.pairAvg uF.neg).shiftClip 1 1
      (by exact_mod_cast Nat.le_mul_of_pos_right 1 hd)).congrVal
    (fun val sEnv => 1 - Max.max 0 (Min.min 1 (f val sEnv)))
    (fun {env sEnv} _ => by
      push_cast
      exact shiftClipVal_sub_of_mem_unit zero_le_one le_rfl
        (le_max_left 0 _) (max_le zero_le_one (min_le_left 1 _)))
  let u2 := uF.mul uF
  let u4 := u2.mul u2
  let v2 := oneMinusU.mul oneMinusU
  let v3 := v2.mul oneMinusU
  let c1 := FixedSchedule.const d hd V (1 / 32) (by norm_num)
  let c2 := FixedSchedule.const d hd V (1 / 8) (by norm_num)
  let c3 := FixedSchedule.const d hd V (5 / 16) (by norm_num)
  let c4 := FixedSchedule.const d hd V (5 / 8) (by norm_num)
  let branch1 := c1.pairAvg (c2.mul oneMinusU)
  let branch2 := (c3.mul v2).pairAvg (c4.mul v3)
  let polyAvg := branch1.pairAvg branch2
  let prodF := u4.mul polyAvg
  let raw := prodF.shiftClip 7 7 (by exact_mod_cast Nat.le_mul_of_pos_right 7 hd)
  raw.congrVal
    (fun val sEnv => Cslib.polynomialTransition4 (f val sEnv))
    (fun {env sEnv} _ => by
      set t := f (fun op => streamVal (env op)) sEnv
      rw [polynomialTransition4_eq_shiftClip t]
      congr 1
      push_cast
      ring)

private def poly4Lookahead (c : ℕ) : ℕ :=
  let u := 4 + max 0 (4 + max 0 c)
  let oneMinusU := 5 + (4 + max 0 u)
  let u2 := 16 + max u u
  let u4 := 16 + max u2 u2
  let v2 := 16 + max oneMinusU oneMinusU
  let v3 := 16 + max v2 oneMinusU
  let branch1 := 4 + max 0 (16 + max 0 oneMinusU)
  let branch2 := 4 + max (16 + max 0 v2) (16 + max 0 v3)
  let polyAvg := 4 + max branch1 branch2
  11 + (16 + max u4 polyAvg)

private theorem lookahead_polynomialTransition4Fixed {Op : Type u} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    {f : (Op → ℝ) → (Struct → Bool) → ℝ}
    (SF : FixedSchedule d hd V f) :
    (polynomialTransition4Fixed SF).inner.lookaheadCoeff =
      poly4Lookahead SF.inner.lookaheadCoeff := by
  unfold polynomialTransition4Fixed poly4Lookahead
  simp only [FixedSchedule.congrVal, FixedSchedule.lookahead_shiftClip, FixedSchedule.lookahead_mul,
    FixedSchedule.lookahead_pairAvg, FixedSchedule.lookahead_max, FixedSchedule.lookahead_min,
    FixedSchedule.lookahead_neg, FixedSchedule.lookahead_const]

/-- Uncompiled `StreamSchedule` computing `Cslib.polynomialTransition4 (S.targetVal val sEnv)`
(helper; not a machine-space certificate, see #9181). -/
@[expose] noncomputable def polynomialTransition4Schedule {Op : Type u} {Struct : Type v}
    (S : StreamSchedule Op Struct) : StreamSchedule Op Struct :=
  (polynomialTransition4Fixed (FixedSchedule.ofSchedule S)).toSchedule

/-- Uncompiled `FixedSchedule` computing
`dyadicSwitch r (2 ^ (m + 1) * max 0 (W.targetVal val sEnv))` for `r ≤ m ≤ κ * W.slack`. -/
noncomputable def dyadicSwitchNormFixed {Op : Type u} {Struct : Type v}
    (m κ : ℕ) (W : StreamSchedule Op Struct) (hm : m ≤ κ * W.slack)
    (r : ℕ) (hr : r ≤ m) :
    FixedSchedule W.slack W.slack_pos W.ValidEnv
      (fun val sEnv => dyadicSwitch r ((2 : ℝ) ^ (m + 1) * Max.max 0 (W.targetVal val sEnv))) :=
  let d := W.slack
  let hd := W.slack_pos
  let V := W.ValidEnv
  let WF := FixedSchedule.ofSchedule W
  let posW := ((FixedSchedule.const d hd V 0 (by norm_num)).max WF).congrVal
    (fun val sEnv => Max.max 0 (W.targetVal val sEnv))
    (fun _ => by push_cast; rfl)
  let s1 := posW.shiftClip ((m : ℤ) - (r : ℤ)) κ (by
    have hmZ : (m : ℤ) ≤ ((κ * d : ℕ) : ℤ) := by exact_mod_cast hm
    omega)
  let negHalfF := FixedSchedule.const d hd V (-1 / 2) (by norm_num)
  let s2 := (s1.pairAvg negHalfF).shiftClip 2 2
    (by exact_mod_cast Nat.le_mul_of_pos_right 2 hd)
  (polynomialTransition4Fixed s2).congrVal
    (fun val sEnv => dyadicSwitch r ((2 : ℝ) ^ (m + 1) * Max.max 0 (W.targetVal val sEnv)))
    (fun {env sEnv} _ => by
      set x := W.targetVal (fun op => streamVal (env op)) sEnv
      set w := (2 : ℝ) ^ (m + 1) * Max.max 0 x
      have hw0 : 0 ≤ w := mul_nonneg (by positivity) (le_max_left 0 x)
      have hw_div : Max.max 0 x = w / (2 : ℝ) ^ (m + 1) :=
        (mul_div_cancel_left₀ (Max.max 0 x) (by positivity)).symm
      rw [hw_div]
      push_cast
      exact (dyadicSwitch_eq_of_norm hr hw0).symm)

private def dyadicSwitchLookahead (κ w : ℕ) : ℕ :=
  let posW := 4 + max 0 w
  let s1 := (κ + 4) + posW
  let s2 := 6 + (4 + max s1 0)
  poly4Lookahead s2

private theorem lookahead_dyadicSwitchNormFixed {Op : Type u} {Struct : Type v}
    (m κ : ℕ) (W : StreamSchedule Op Struct) (hm : m ≤ κ * W.slack)
    (r : ℕ) (hr : r ≤ m) :
    (dyadicSwitchNormFixed m κ W hm r hr).inner.lookaheadCoeff =
      dyadicSwitchLookahead κ W.lookaheadCoeff := by
  unfold dyadicSwitchNormFixed dyadicSwitchLookahead
  simp only [FixedSchedule.congrVal, FixedSchedule.ofSchedule,
    lookahead_polynomialTransition4Fixed, FixedSchedule.lookahead_shiftClip,
    FixedSchedule.lookahead_pairAvg, FixedSchedule.lookahead_max, FixedSchedule.lookahead_const]

/-- Uncompiled `StreamSchedule` computing
`dyadicSwitch r (2 ^ (m + 1) * max 0 (W.targetVal val sEnv))` when `r ≤ m ≤ κ * W.slack` (helper;
not a machine-space certificate, see #9181). -/
@[expose] noncomputable def dyadicSwitchNormSchedule {Op : Type u} {Struct : Type v}
    (m κ : ℕ) (W : StreamSchedule Op Struct) (hm : m ≤ κ * W.slack)
    (r : ℕ) (hr : r ≤ m) : StreamSchedule Op Struct :=
  (dyadicSwitchNormFixed m κ W hm r hr).toSchedule

/-- Uncompiled `FixedSchedule` computing the smooth dyadic partition-of-unity weight
`dyadicWeight m r (2 ^ (m + 1) * max 0 (W.targetVal val sEnv))`. -/
noncomputable def dyadicWeightNormFixed {Op : Type u} {Struct : Type v}
    (m κ : ℕ) (W : StreamSchedule Op Struct) (hm : m ≤ κ * W.slack) (r : ℕ) :
    FixedSchedule W.slack W.slack_pos W.ValidEnv
      (fun val sEnv => dyadicWeight m r ((2 : ℝ) ^ (m + 1) * Max.max 0 (W.targetVal val sEnv))) :=
  let d := W.slack
  let hd := W.slack_pos
  let V := W.ValidEnv
  let raw :=
    FixedSchedule.dite (m = 0)
      (fun _ =>
        FixedSchedule.dite (r = 0)
          (fun _ => FixedSchedule.const d hd V 1 (by norm_num))
          (fun _ => FixedSchedule.const d hd V 0 (by norm_num)))
      (fun hm0 =>
        FixedSchedule.dite (r = 0)
          (fun _ =>
            let sw0 := dyadicSwitchNormFixed m κ W hm 0 (Nat.zero_le m)
            ((FixedSchedule.const d hd V 1 (by norm_num)).pairAvg sw0.neg).shiftClip 1 1
              (by exact_mod_cast Nat.le_mul_of_pos_right 1 hd))
          (fun hr0 =>
            FixedSchedule.dite (r < m)
              (fun hrm =>
                let swPrev := dyadicSwitchNormFixed m κ W hm (r - 1) (by omega)
                let swCurr := dyadicSwitchNormFixed m κ W hm r hrm.le
                (swPrev.pairAvg swCurr.neg).shiftClip 1 1
                  (by exact_mod_cast Nat.le_mul_of_pos_right 1 hd))
              (fun _ =>
                FixedSchedule.dite (r = m)
                  (fun _ => dyadicSwitchNormFixed m κ W hm (m - 1) (by omega))
                  (fun _ => FixedSchedule.const d hd V 0 (by norm_num)))))
  raw.congrVal
    (fun val sEnv => dyadicWeight m r ((2 : ℝ) ^ (m + 1) * Max.max 0 (W.targetVal val sEnv)))
    (fun {env sEnv} _ => by
      set w := (2 : ℝ) ^ (m + 1) * Max.max 0 (W.targetVal (fun op => streamVal (env op)) sEnv)
      have hsw0 : ∀ k, 0 ≤ dyadicSwitch k w := fun _ => Cslib.polynomialTransition4_nonneg _
      have hsw1 : ∀ k, dyadicSwitch k w ≤ 1 := fun _ => Cslib.polynomialTransition4_le_one _
      dsimp only [dyadicWeight]
      split_ifs
      all_goals push_cast; first
        | rfl
        | exact shiftClipVal_sub_of_mem_unit zero_le_one le_rfl (hsw0 0) (hsw1 0)
        | exact shiftClipVal_sub_of_mem_unit (hsw0 _) (hsw1 _) (hsw0 _) (hsw1 _))

private theorem lookahead_dyadicWeightNormFixed_le {Op : Type u} {Struct : Type v}
    (m κ : ℕ) (W : StreamSchedule Op Struct) (hm : m ≤ κ * W.slack) (r : ℕ) :
    (dyadicWeightNormFixed m κ W hm r).inner.lookaheadCoeff ≤
      9 + dyadicSwitchLookahead κ W.lookaheadCoeff := by
  unfold dyadicWeightNormFixed
  dsimp only [FixedSchedule.congrVal]
  simp only [FixedSchedule.lookahead_dite]
  split_ifs <;>
    simp only [FixedSchedule.lookahead_shiftClip, FixedSchedule.lookahead_pairAvg,
      FixedSchedule.lookahead_neg, FixedSchedule.lookahead_const,
      lookahead_dyadicSwitchNormFixed] <;>
    omega

/-- Uncompiled `StreamSchedule` computing
`dyadicWeight m r (2 ^ (m + 1) * max 0 (W.targetVal val sEnv))` for any scale index `r : ℕ` when
`m ≤ κ * W.slack` (helper; not a machine-space certificate, see #9181). -/
@[expose] noncomputable def dyadicWeightNormSchedule {Op : Type u} {Struct : Type v}
    (m κ : ℕ) (W : StreamSchedule Op Struct) (hm : m ≤ κ * W.slack) (r : ℕ) :
    StreamSchedule Op Struct :=
  (dyadicWeightNormFixed m κ W hm r).toSchedule

end ClippedAtomAndPolynomialSwitch

section RationalRampSchedule

private theorem quarter_clamped_mem_Icc (y : ℝ) :
    Max.max (1 / 4 : ℝ) (Min.min 1 y) ∈ Set.Icc (1 / 4 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem shiftClipVal_inv64_scaled (r : ℕ) {c : ℝ}
    (hc : c ∈ Set.Icc (1 / 4 : ℝ) 1) :
    shiftClipVal (4 - (r : ℤ)) (1 / (64 * c)) =
      (1 / 2) * ((1 / (2 : ℝ) ^ (r + 1)) * (1 / c)) := by
  have hr_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have h4rc : 1 ≤ 4 * (2 : ℝ) ^ r * c := by nlinarith [hc.1]
  have h0 : 0 ≤ (1 / 2 : ℝ) * ((1 / (2 : ℝ) ^ (r + 1)) * (1 / c)) := by
    have : 0 < c := by linarith [hc.1]
    positivity
  refine shiftClipVal_eq_of_mul_eq ?_ (by linarith) ?_
  · rw [zpow_sub₀ (by norm_num), zpow_natCast, pow_succ]
    norm_num
    field_simp
    ring
  · have hp : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by ring
    rw [hp, show (1 / 2 : ℝ) * ((1 / (2 * (2 : ℝ) ^ r)) * (1 / c)) = 1 / (4 * (2 : ℝ) ^ r * c) by
      field_simp; ring]
    exact (div_le_one (by positivity)).mpr h4rc

/-- Uncompiled `FixedSchedule` computing the `r`-th clamped dyadic reciprocal term
`(1 / 2) * (1 / 2 ^ (r + 1)) / max (1 / 4) (min 1 (w / 2 ^ (r + 1)))` for
`w = 2 ^ (m + 1) * max 0 (W.targetVal val sEnv)`. -/
noncomputable def invScaledNormFixed {Op : Type u} {Struct : Type v}
    (m κ : ℕ) (W : StreamSchedule Op Struct) (hm : m ≤ κ * W.slack) (r : ℕ) :
    FixedSchedule W.slack W.slack_pos W.ValidEnv
      (fun val sEnv =>
        let w := (2 : ℝ) ^ (m + 1) * Max.max 0 (W.targetVal val sEnv)
        (1 / 2) * ((1 / (2 : ℝ) ^ (r + 1)) *
          (1 / Max.max (1 / 4) (Min.min 1 (w / (2 : ℝ) ^ (r + 1)))))) :=
  let d := W.slack
  let hd := W.slack_pos
  let V := W.ValidEnv
  let WF := FixedSchedule.ofSchedule W
  let posW := ((FixedSchedule.const d hd V 0 (by norm_num)).max WF).congrVal
    (fun val sEnv => Max.max 0 (W.targetVal val sEnv))
    (fun _ => by push_cast; rfl)
  let scaledF := (posW.shiftClip ((m : ℤ) - (r : ℤ)) κ (by
      have hmZ : (m : ℤ) ≤ ((κ * d : ℕ) : ℤ) := by exact_mod_cast hm
      omega)).congrVal
    (fun val sEnv =>
      Min.min 1 (((2 : ℝ) ^ (m + 1) * Max.max 0 (W.targetVal val sEnv)) / (2 : ℝ) ^ (r + 1)))
    (fun {env sEnv} _ => by
      set x := W.targetVal (fun op => streamVal (env op)) sEnv
      set w := (2 : ℝ) ^ (m + 1) * Max.max 0 x
      have hw0 : 0 ≤ w := mul_nonneg (by positivity) (le_max_left 0 x)
      have hw_div : Max.max 0 x = w / (2 : ℝ) ^ (m + 1) :=
        (mul_div_cancel_left₀ (Max.max 0 x) (by positivity)).symm
      have hscale : (2 : ℝ) ^ ((m : ℤ) - (r : ℤ)) * (w / (2 : ℝ) ^ (m + 1)) =
          w / (2 : ℝ) ^ (r + 1) := by
        rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, pow_succ, pow_succ]
        field_simp
      rw [hw_div]
      unfold shiftClipVal
      have hq0 : 0 ≤ w / (2 : ℝ) ^ (r + 1) := by positivity
      rw [hscale, max_eq_right (le_min (by norm_num) (by linarith))])
  let cQuarter := FixedSchedule.const d hd V (1 / 4) (by norm_num)
  let cOne := FixedSchedule.const d hd V 1 (by norm_num)
  let clampedF := (cQuarter.max (cOne.min scaledF)).congrVal
    (fun val sEnv =>
      Max.max (1 / 4)
        (Min.min 1 (((2 : ℝ) ^ (m + 1) * Max.max 0 (W.targetVal val sEnv)) / (2 : ℝ) ^ (r + 1))))
    (fun _ => by
      push_cast
      rw [← min_assoc, min_self])
  let inv64F := clampedF.recip64 (fun _ => quarter_clamped_mem_Icc _)
  let shiftedF := inv64F.shiftClip (4 - (r : ℤ)) 4 (by
    have h4 : (4 : ℤ) ≤ ((4 * d : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_right 4 hd
    omega)
  shiftedF.congrVal
    (fun val sEnv =>
      let w := (2 : ℝ) ^ (m + 1) * Max.max 0 (W.targetVal val sEnv)
      (1 / 2) * ((1 / (2 : ℝ) ^ (r + 1)) *
        (1 / Max.max (1 / 4) (Min.min 1 (w / (2 : ℝ) ^ (r + 1))))))
    (fun _ => shiftClipVal_inv64_scaled r (quarter_clamped_mem_Icc _))

private def invScaledLookahead (κ w : ℕ) : ℕ :=
  8 + (28 + (4 + max 0 (4 + max 0 ((κ + 4) + (4 + max 0 w)))))

private theorem lookahead_invScaledNormFixed {Op : Type u} {Struct : Type v}
    (m κ : ℕ) (W : StreamSchedule Op Struct) (hm : m ≤ κ * W.slack) (r : ℕ) :
    (invScaledNormFixed m κ W hm r).inner.lookaheadCoeff =
      invScaledLookahead κ W.lookaheadCoeff := by
  unfold invScaledNormFixed invScaledLookahead
  dsimp only [FixedSchedule.congrVal]
  rw [FixedSchedule.lookahead_shiftClip,
    FixedSchedule.lookahead_recip64 _ (fun _ => quarter_clamped_mem_Icc _)]
  simp only [FixedSchedule.ofSchedule, FixedSchedule.lookahead_shiftClip,
    FixedSchedule.lookahead_max, FixedSchedule.lookahead_min, FixedSchedule.lookahead_const]

/-- Uncompiled leaf reciprocal schedule
`(1 / 2) * (1 / 2 ^ (r + 1)) * (1 / max (1 / 4) (min 1 (w / 2 ^ (r+1))))` for scale `r` in the
smooth dyadic reciprocal decomposition (helper; not a machine-space certificate, see #9181). -/
@[expose] noncomputable def invScaledNormSchedule {Op : Type u} {Struct : Type v}
    (m κ : ℕ) (W : StreamSchedule Op Struct) (hm : m ≤ κ * W.slack) (r : ℕ) :
    StreamSchedule Op Struct :=
  (invScaledNormFixed m κ W hm r).toSchedule

private theorem max_zero_two_pow_mul_le (m : ℕ) {q : ℝ} (hq : q ≤ 1) :
    Max.max (0 : ℝ) ((2 : ℝ) ^ m * q) ≤ (2 : ℝ) ^ m :=
  max_le (by positivity)
    ((mul_le_mul_of_nonneg_left hq (by positivity)).trans (mul_one _).le)

private theorem sum_fin_two_pow_prefix {m : ℕ} (f : ℕ → ℝ) :
    (∑ i : Fin (2 ^ (m + 1)), if i.val ≤ m then f i.val else 0) =
      ∑ r ∈ range (m + 1), f r := by
  have hm_lt : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self (n := m + 1)).le
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ m then f k else 0), ← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  omega

/-- Uncompiled `FixedSchedule` computing `1 / (1 + max 0 (2 ^ m * S.targetVal val sEnv))` via the
smooth dyadic partition of unity over `r ∈ {0, ..., m}`. -/
noncomputable def invOneAddScaledFixed {Op : Type u} {Struct : Type v}
    (m κ : ℕ) (S : StreamSchedule Op Struct) (hm : m ≤ κ * S.slack) :
    FixedSchedule S.slack S.slack_pos S.ValidEnv
      (fun val sEnv => 1 / (1 + Max.max 0 ((2 : ℝ) ^ m * S.targetVal val sEnv))) :=
  let d := S.slack
  let hd := S.slack_pos
  let V := S.ValidEnv
  let SF := FixedSchedule.ofSchedule S
  let posQ := ((FixedSchedule.const d hd V 0 (by norm_num)).max SF).congrVal
    (fun val sEnv => Max.max 0 (S.targetVal val sEnv))
    (fun _ => by push_cast; rfl)
  have h2pow_abs : |(1 / (2 : ℚ) ^ m : ℚ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  let twoPowInvF := FixedSchedule.const d hd V (1 / (2 : ℚ) ^ m) h2pow_abs
  let wNormF := twoPowInvF.pairAvg posQ
  let wNormS := wNormF.toSchedule
  -- Restate `hm` against `wNormS.slack` so later rewrites avoid unfolding `wNormS`.
  have hmW : m ≤ κ * wNormS.slack := hm
  let cC := 16 + max (9 + dyadicSwitchLookahead κ wNormS.lookaheadCoeff)
    (invScaledLookahead κ wNormS.lookaheadCoeff)
  let children : Fin (2 ^ (m + 1)) → StreamSchedule Op Struct := fun i =>
    if hi : i.val ≤ m then
      ((dyadicWeightNormFixed m κ wNormS hmW i.val).mul
        (invScaledNormFixed m κ wNormS hmW i.val)).toSchedule
    else
      (FixedSchedule.const d hd V 0 (by norm_num)).toSchedule
  have hChildLook : ∀ i : Fin (2 ^ (m + 1)), (children i).lookaheadCoeff ≤ cC := by
    intro i
    dsimp only [children]
    split_ifs with hi
    · change ((dyadicWeightNormFixed m κ wNormS hmW i.val).mul
        (invScaledNormFixed m κ wNormS hmW i.val)).inner.lookaheadCoeff ≤ cC
      rw [FixedSchedule.lookahead_mul, lookahead_invScaledNormFixed]
      have hWgt := lookahead_dyadicWeightNormFixed_le m κ wNormS hmW i.val
      dsimp only [cC]
      omega
    · exact Nat.zero_le _
  have hTree : m + 1 ≤ (κ + 1) * d := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hm hd
  let avgRaw := balancedAvgSchedule d hd (m + 1) (κ + 1) hTree children cC
    (fun i => by dsimp only [children]; split_ifs <;> rfl)
    hChildLook
  let avgF : FixedSchedule d hd V avgRaw.targetVal :=
    (FixedSchedule.ofSchedule avgRaw).weaken (fun hS i => by
      dsimp only [children]
      split_ifs <;> exact hS)
  let shiftedF := avgF.shiftClip ((m : ℤ) + 2) (κ + 2) (by
    have h2 : 2 ≤ 2 * d := Nat.le_mul_of_pos_right 2 hd
    have hm2 : m + 2 ≤ (κ + 2) * d := by
      rw [Nat.add_mul]
      exact Nat.add_le_add hm h2
    exact_mod_cast hm2)
  shiftedF.congrVal
    (fun val sEnv => 1 / (1 + Max.max 0 ((2 : ℝ) ^ m * S.targetVal val sEnv)))
    (fun {env sEnv} hS => by
      set q := S.targetVal (fun op => streamVal (env op)) sEnv
      have hq_hi : q ≤ 1 := (abs_le.mp (S.abs_targetVal_le_one hS)).2
      have hmax_mul : Max.max (0 : ℝ) ((2 : ℝ) ^ m * q) = (2 : ℝ) ^ m * Max.max 0 q := by
        rw [mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ m), mul_zero]
      set w := 1 + Max.max (0 : ℝ) ((2 : ℝ) ^ m * q)
      have hw_lo : 1 ≤ w := by
        dsimp only [w]
        linarith [le_max_left (0 : ℝ) ((2 : ℝ) ^ m * q)]
      have hw_hi : w ≤ (2 : ℝ) ^ (m + 1) := by
        have hu_le := max_zero_two_pow_mul_le m hq_hi
        have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hp : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m + (2 : ℝ) ^ m := by ring
        dsimp only [w]
        linarith
      have hwNorm : wNormS.targetVal (fun op => streamVal (env op)) sEnv =
          w / (2 : ℝ) ^ (m + 1) := by
        change (((1 / (2 : ℚ) ^ m : ℚ) : ℝ) + Max.max 0 q) / 2 = w / (2 : ℝ) ^ (m + 1)
        push_cast
        dsimp only [w]
        rw [hmax_mul]
        have hp : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
        rw [hp]
        field_simp
      have hwNorm_nonneg : 0 ≤ wNormS.targetVal (fun op => streamVal (env op)) sEnv := by
        rw [hwNorm]
        positivity
      have hw_rec : (2 : ℝ) ^ (m + 1) *
          Max.max 0 (wNormS.targetVal (fun op => streamVal (env op)) sEnv) = w := by
        rw [max_eq_right hwNorm_nonneg, hwNorm]
        exact mul_div_cancel₀ w (by positivity)
      have hchild_val : ∀ i : Fin (2 ^ (m + 1)),
          (children i).targetVal (fun op => streamVal (env op)) sEnv =
            if i.val ≤ m then
              (1 / 2) * (dyadicWeight m i.val w *
                ((1 / (2 : ℝ) ^ (i.val + 1)) *
                  (1 / Max.max (1 / 4) (Min.min 1 (w / (2 : ℝ) ^ (i.val + 1))))))
            else 0 := by
        intro i
        dsimp only [children]
        by_cases hi : i.val ≤ m
        · simp only [hi, ↓reduceDIte, ↓reduceIte, FixedSchedule.toSchedule]
          rw [hw_rec]
          ring
        · simp [hi, FixedSchedule.toSchedule]
      have havg_val : avgRaw.targetVal (fun op => streamVal (env op)) sEnv =
          (1 / (2 : ℝ) ^ (m + 2)) * (1 / w) := by
        change (∑ i : Fin (2 ^ (m + 1)),
            (children i).targetVal (fun op => streamVal (env op)) sEnv) /
          (2 : ℝ) ^ (m + 1) = _
        simp_rw [hchild_val]
        rw [sum_fin_two_pow_prefix (fun r => (1 / 2) * (dyadicWeight m r w *
          ((1 / (2 : ℝ) ^ (r + 1)) *
            (1 / Max.max (1 / 4) (Min.min 1 (w / (2 : ℝ) ^ (r + 1))))))),
          ← mul_sum, ← inv_eq_sum_dyadicWeight ⟨hw_lo, hw_hi⟩]
        have hp : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
        rw [hp]
        field_simp
      rw [havg_val]
      refine shiftClipVal_eq_of_mul_eq ?_ ?_ ((div_le_one (by linarith)).mpr hw_lo)
      · have hz : ((m : ℤ) + 2) = ((m + 2 : ℕ) : ℤ) := by omega
        rw [hz, zpow_natCast]
        field_simp
      · have h0 : 0 ≤ 1 / w := by positivity
        linarith)

/-- Uncompiled `StreamSchedule` computing `1 / (1 + max 0 (2 ^ m * S.targetVal val sEnv))` for
`m ≤ κ * S.slack` via an `(m + 1)`-level balanced binary-tree average over dyadic
partition-of-unity terms (helper; not a machine-space certificate, see #9181). -/
@[expose] noncomputable def invOneAddScaledSchedule {Op : Type u} {Struct : Type v}
    (m κ : ℕ) (S : StreamSchedule Op Struct) (hm : m ≤ κ * S.slack) :
    StreamSchedule Op Struct :=
  (invOneAddScaledFixed m κ S hm).toSchedule

/-- Uncompiled `FixedSchedule` computing
`Cslib.rationalRamp4Unit (2 ^ m * S.targetVal val sEnv) / 2 ^ m` (helper after
[OpenAI2026LogSpace, Section 4.1]; see #9181). -/
noncomputable def rationalRamp4NormFixed {Op : Type u} {Struct : Type v}
    (m κ : ℕ) (S : StreamSchedule Op Struct) (hm : m ≤ κ * S.slack) :
    FixedSchedule S.slack S.slack_pos S.ValidEnv
      (fun val sEnv =>
        Cslib.rationalRamp4Unit ((2 : ℝ) ^ m * S.targetVal val sEnv) / (2 : ℝ) ^ m) :=
  let d := S.slack
  let hd := S.slack_pos
  let V := S.ValidEnv
  let SF := FixedSchedule.ofSchedule S
  let posQ := ((FixedSchedule.const d hd V 0 (by norm_num)).max SF).congrVal
    (fun val sEnv => Max.max 0 (S.targetVal val sEnv))
    (fun _ => by push_cast; rfl)
  let sF := invOneAddScaledFixed m κ S hm
  let s2F := sF.mul sF
  let s3F := s2F.mul sF
  let cNeg3_4 := FixedSchedule.const d hd V (-3 / 4) (by norm_num)
  let c3_4 := FixedSchedule.const d hd V (3 / 4) (by norm_num)
  let c1_16 := FixedSchedule.const d hd V (1 / 16) (by norm_num)
  let c1_4 := FixedSchedule.const d hd V (1 / 4) (by norm_num)
  let pA := cNeg3_4.pairAvg (c3_4.mul sF)
  let pB := (c3_4.mul sF).pairAvg s2F.neg
  let pAB := pA.pairAvg pB
  let p32 := (pAB.pairAvg (c1_16.mul s3F)).congrVal
    (fun val sEnv =>
      let s := 1 / (1 + Max.max 0 ((2 : ℝ) ^ m * S.targetVal val sEnv))
      (-3 + 6 * s - 4 * s ^ 2 + s ^ 3) / 32)
    (fun _ => by push_cast; ring)
  let pScaled := (p32.shiftClip (3 - (m : ℤ)) 3 (by
      have h3 : (3 : ℤ) ≤ ((3 * d : ℕ) : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_right 3 hd
      omega)).congrVal
    (fun val sEnv =>
      let s := 1 / (1 + Max.max 0 ((2 : ℝ) ^ m * S.targetVal val sEnv))
      (-3 + 6 * s - 4 * s ^ 2 + s ^ 3) / (4 * (2 : ℝ) ^ m))
    (fun {env sEnv} _ => by
      set q := S.targetVal (fun op => streamVal (env op)) sEnv
      set u := Max.max (0 : ℝ) ((2 : ℝ) ^ m * q)
      set s := 1 / (1 + u)
      have hu0 : 0 ≤ u := le_max_left 0 _
      have hs0 : 0 ≤ s := by dsimp only [s]; positivity
      have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      set P := -3 + 6 * s - 4 * s ^ 2 + s ^ 3
      have hP_lo : -3 ≤ P := by dsimp only [P]; nlinarith [sq_nonneg (s - 2)]
      have hP_hi : P ≤ 0 := by dsimp only [P]; nlinarith [sq_nonneg (s - 3 / 2)]
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      refine shiftClipVal_eq_of_mul_eq ?_ ?_
        ((div_nonpos_of_nonpos_of_nonneg hP_hi (by positivity)).trans zero_le_one)
      · rw [zpow_sub₀ (by norm_num), zpow_natCast]
        norm_num
        field_simp
        ring
      · rw [le_div_iff₀ (by positivity)]
        linarith)
  let avgRamp := (c1_4.mul posQ).pairAvg pScaled
  let raw := avgRamp.shiftClip 3 3 (by exact_mod_cast Nat.le_mul_of_pos_right 3 hd)
  raw.congrVal
    (fun val sEnv => Cslib.rationalRamp4Unit ((2 : ℝ) ^ m * S.targetVal val sEnv) / (2 : ℝ) ^ m)
    (fun {env sEnv} hS => by
      set q := S.targetVal (fun op => streamVal (env op)) sEnv
      have hq_hi : q ≤ 1 := (abs_le.mp (S.abs_targetVal_le_one hS)).2
      have hmax_mul : Max.max (0 : ℝ) ((2 : ℝ) ^ m * q) = (2 : ℝ) ^ m * Max.max 0 q := by
        rw [mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ m), mul_zero]
      set u := Max.max (0 : ℝ) ((2 : ℝ) ^ m * q)
      set s := 1 / (1 + u)
      set P := -3 + 6 * s - 4 * s ^ 2 + s ^ 3
      have hramp_eq : Cslib.rationalRamp4Unit ((2 : ℝ) ^ m * q) / (2 : ℝ) ^ m =
          Max.max 0 q + P / (2 : ℝ) ^ m := by
        have hdec := rationalRamp4Unit_eq_poly_add_inv ((2 : ℝ) ^ m * q)
        have hdec' : Cslib.rationalRamp4Unit ((2 : ℝ) ^ m * q) = u + P := by grind
        rw [hdec', add_div, hmax_mul, mul_div_cancel_left₀ _ (by positivity)]
      have havg_eq :
          (((1 / 4 : ℚ) : ℝ) * Max.max 0 q + P / (4 * (2 : ℝ) ^ m)) / 2 =
            (Cslib.rationalRamp4Unit ((2 : ℝ) ^ m * q) / (2 : ℝ) ^ m) / 8 := by
        rw [hramp_eq]
        push_cast
        field_simp
        ring
      change shiftClipVal 3 ((((1 / 4 : ℚ) : ℝ) * Max.max 0 q + P / (4 * (2 : ℝ) ^ m)) / 2) = _
      rw [havg_eq]
      have hramp_lo : 0 ≤ Cslib.rationalRamp4Unit ((2 : ℝ) ^ m * q) / (2 : ℝ) ^ m :=
        div_nonneg (Cslib.rationalRamp4Unit_nonneg _) (by positivity)
      have hramp_hi : Cslib.rationalRamp4Unit ((2 : ℝ) ^ m * q) / (2 : ℝ) ^ m ≤ 1 :=
        (div_le_one (by positivity)).mpr
          ((Cslib.rationalRamp4Unit_le _).trans (max_zero_two_pow_mul_le m hq_hi))
      exact shiftClipVal_eq_of_mul_eq (by norm_num; ring) (by linarith) hramp_hi)

/-- Uncompiled `StreamSchedule` computing the normalized rational correction ramp
`Cslib.rationalRamp4Unit (2 ^ m * S.targetVal val sEnv) / 2 ^ m` whenever `m ≤ κ * S.slack`
(helper; not a machine-space certificate, see #9181). -/
@[expose] noncomputable def rationalRamp4NormSchedule {Op : Type u} {Struct : Type v}
    (m κ : ℕ) (S : StreamSchedule Op Struct) (hm : m ≤ κ * S.slack) :
    StreamSchedule Op Struct :=
  (rationalRamp4NormFixed m κ S hm).toSchedule

end RationalRampSchedule

section RowCompressionSchedules

/-- Operand stream index for a single step of two-coordinate row compression
(`Cslib.RowCompression`). -/
inductive RowStreamIdx (ι : Type u) where
  | floor : RowStreamIdx ι
  | oldDefault : RowStreamIdx ι
  | entry (x : ι) (μ : Fin 2) : RowStreamIdx ι
  deriving DecidableEq

/-- Normalized signed-stream environment precondition on `.floor`, `.oldDefault`, and all active
support coordinates `x ∈ items`. -/
structure RowSupportValidEnv {ι : Type u} (items : List ι)
    (env : RowStreamIdx ι → ℕ → ℤ) : Prop where
  floor_norm : IsNormSignedStream (env .floor)
  oldDefault_norm : IsNormSignedStream (env .oldDefault)
  entry_norm : ∀ x ∈ items, ∀ μ, IsNormSignedStream (env (.entry x μ))

/-- Normalized signed-stream environment precondition for `Cslib.RowCompression.update` at
coordinate `y`. -/
structure RowUpdateValidEnv {ι : Type u} (items : List ι) (y : ι)
    (env : RowStreamIdx ι → ℕ → ℤ) : Prop extends RowSupportValidEnv items env where
  target_norm : ∀ μ, IsNormSignedStream (env (.entry y μ))

private theorem threshold_mem_unit {ι : Type u} {s : Finset ι} {n : ℕ} {ρ z : ℝ}
    {w : ι → Fin 2 → ℝ} (hρ : |ρ| ≤ 1) (hz : |z| ≤ 1)
    (hw : ∀ x ∈ s, ∀ μ, |w x μ| ≤ 1) :
    Cslib.RowCompression.threshold s n ρ z w ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Cslib.RowCompression.threshold_nonneg, ?_⟩
  unfold Cslib.RowCompression.threshold
  exact max_le (abs_le.mp hz).2 <| max_le (abs_le.mp hρ).2 <|
    kthLargest_le zero_le_one fun x hx => max_le (hw x hx 0) (hw x hx 1)

private theorem newDefault_mem_unit {ι : Type u} {s : Finset ι} {n K : ℕ} {ρ z : ℝ}
    {w : ι → Fin 2 → ℝ} (hρ : |ρ| ≤ 1) (hz : |z| ≤ 1)
    (hw : ∀ x ∈ s, ∀ μ, |w x μ| ≤ 1) :
    Cslib.RowCompression.newDefault s n K ρ z w ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Cslib.RowCompression.newDefault_nonneg, ?_⟩
  unfold Cslib.RowCompression.newDefault
  exact max_le (threshold_mem_unit hρ hz hw).2 <| (min_le_left _ _).trans <|
    max_le (abs_le.mp hz).2 <| kthLargest_le zero_le_one fun x hx => (abs_le.mp (hw x hx 0)).2

/-- Compose `zeroPaddedRankListSchedule` over `items`, padding off-list elements with `0` and
lifting child validity and lookahead bounds from `cC`. -/
private noncomputable def FixedSchedule.zeroPaddedRankList {ι : Type u} [DecidableEq ι]
    {Op : Type u'} {Struct : Type v}
    {d : ℕ} {hd : 1 ≤ d} {V : (Op → ℕ → ℤ) → (Struct → Bool) → Prop}
    (k : ℕ) (items : List ι) (hNodup : items.Nodup) (cC : ℕ)
    (target : ι → (Op → ℝ) → (Struct → Bool) → ℝ)
    (itemS : (x : ι) → x ∈ items → FixedSchedule d hd V (target x))
    (hLook : ∀ x (hx : x ∈ items), (itemS x hx).inner.lookaheadCoeff ≤ cC) :
    FixedSchedule d hd V
      (fun val sEnv => kthLargest k items.toFinset (fun x => target x val sEnv)) :=
  let child : ι → StreamSchedule Op Struct := fun x =>
    if hx : x ∈ items then (itemS x hx).toSchedule
    else (FixedSchedule.const (Struct := Struct) d hd V 0 (by norm_num)).toSchedule
  let rankRaw :=
    (zeroPaddedRankListSchedule (Struct := Struct) d hd k items hNodup).compOfLookahead
      child cC
    (fun x => by dsimp only [child]; split_ifs <;> rfl)
    (fun x => by
      dsimp only [child]
      split_ifs with hx
      · exact hLook x hx
      · exact Nat.zero_le _)
  ((FixedSchedule.ofSchedule rankRaw).weaken (V₂ := V) (fun {env sEnv} hV => by
    have hCh : ∀ x, (child x).ValidEnv env sEnv := fun x => by
      dsimp only [child]
      split_ifs <;> exact hV
    exact ⟨hCh, fun x _ => (child x).emits_norm (hCh x)⟩)).congrVal
    (fun val sEnv => kthLargest k items.toFinset (fun x => target x val sEnv))
    (fun _ =>
      kthLargest_congr fun x hx => by
        have hmem : x ∈ items := List.mem_toFinset.mp hx
        simp only [child, hmem, ↓reduceDIte]
        rfl)

/-- Uncompiled `FixedSchedule` computing `Cslib.RowCompression.threshold` via
`zeroPaddedRankListSchedule` (helper after [OpenAI2026LogSpace, Section 8.2, Lemmas 10.6--10.7];
see #9181). -/
noncomputable def rowCompressionThresholdFixed {ι : Type u} [DecidableEq ι]
    {Struct : Type v} (d : ℕ) (hd : 1 ≤ d) (items : List ι) (hNodup : items.Nodup) (n : ℕ) :
    FixedSchedule d hd (fun (env : RowStreamIdx ι → ℕ → ℤ) (_ : Struct → Bool) =>
        RowSupportValidEnv items env)
      (fun val _ =>
        Cslib.RowCompression.threshold items.toFinset n
          (val .floor) (val .oldDefault) (fun x μ => val (.entry x μ))) :=
  let V : (RowStreamIdx ι → ℕ → ℤ) → (Struct → Bool) → Prop :=
    fun env _ => RowSupportValidEnv items env
  let rankSizeF := FixedSchedule.zeroPaddedRankList n items hNodup 8
    (fun x val _ => Max.max |val (.entry x 0)| |val (.entry x 1)|)
    (fun x hx =>
      ((FixedSchedule.var (Struct := Struct) d hd V (.entry x 0)
          (fun h => h.entry_norm x hx 0)).abs).max
        ((FixedSchedule.var (Struct := Struct) d hd V (.entry x 1)
          (fun h => h.entry_norm x hx 1)).abs))
    (fun _ _ => by
      simp only [FixedSchedule.lookahead_max, FixedSchedule.lookahead_abs,
        FixedSchedule.lookahead_var]
      decide)
  let floorF := FixedSchedule.var (Struct := Struct) d hd V .floor (fun h => h.floor_norm)
  let oldDefF := FixedSchedule.var (Struct := Struct) d hd V .oldDefault
    (fun h => h.oldDefault_norm)
  let raw := oldDefF.max (floorF.max rankSizeF)
  raw.congrVal
    (fun val _ =>
      Cslib.RowCompression.threshold items.toFinset n
        (val .floor) (val .oldDefault) (fun x μ => val (.entry x μ)))
    (fun _ => by unfold Cslib.RowCompression.threshold Cslib.RowCompression.entrySize; rfl)

/-- Uncompiled primitive `StreamSchedule` over `RowStreamIdx ι` computing
`Cslib.RowCompression.threshold items.toFinset n` (helper; not a machine-space certificate, see
#9181). -/
@[expose] noncomputable def rowCompressionThresholdSchedule {ι : Type u} [DecidableEq ι]
    {Struct : Type v} (d : ℕ) (hd : 1 ≤ d) (items : List ι) (hNodup : items.Nodup) (n : ℕ) :
    StreamSchedule (RowStreamIdx ι) Struct :=
  (rowCompressionThresholdFixed d hd items hNodup n).toSchedule

/-- Uncompiled `FixedSchedule` computing `Cslib.RowCompression.newDefault` via
`rowCompressionThresholdFixed` and `zeroPaddedRankListSchedule` (helper after
[OpenAI2026LogSpace, Section 8.2]; see #9181). -/
noncomputable def rowCompressionNewDefaultFixed {ι : Type u} [DecidableEq ι]
    {Struct : Type v} (d : ℕ) (hd : 1 ≤ d) (items : List ι) (hNodup : items.Nodup) (n K : ℕ) :
    FixedSchedule d hd (fun (env : RowStreamIdx ι → ℕ → ℤ) (_ : Struct → Bool) =>
        RowSupportValidEnv items env)
      (fun val _ =>
        Cslib.RowCompression.newDefault items.toFinset n K
          (val .floor) (val .oldDefault) (fun x μ => val (.entry x μ))) :=
  let V : (RowStreamIdx ι → ℕ → ℤ) → (Struct → Bool) → Prop :=
    fun env _ => RowSupportValidEnv items env
  let uF := rowCompressionThresholdFixed (Struct := Struct) d hd items hNodup n
  let rankFirstF := FixedSchedule.zeroPaddedRankList K items hNodup 0
    (fun x val _ => val (.entry x 0))
    (fun x hx => FixedSchedule.var (Struct := Struct) d hd V (.entry x 0)
      (fun h => h.entry_norm x hx 0))
    (fun _ _ => le_rfl)
  let oldDefF := FixedSchedule.var (Struct := Struct) d hd V .oldDefault
    (fun h => h.oldDefault_norm)
  let c1_4 := FixedSchedule.const (Struct := Struct) d hd V (1 / 4) (by norm_num)
  let c3_4 := FixedSchedule.const (Struct := Struct) d hd V (3 / 4) (by norm_num)
  let maxFirst := oldDefF.max rankFirstF
  let quarterNewDef := (c1_4.mul uF).max ((c1_4.mul maxFirst).min (c3_4.mul uF))
  let raw := quarterNewDef.shiftClip 2 2 (by exact_mod_cast Nat.le_mul_of_pos_right 2 hd)
  raw.congrVal
    (fun val _ =>
      Cslib.RowCompression.newDefault items.toFinset n K
        (val .floor) (val .oldDefault) (fun x μ => val (.entry x μ)))
    (fun {env _} hV => by
      set ρ := streamVal (env .floor)
      set z := streamVal (env .oldDefault)
      set w : ι → Fin 2 → ℝ := fun x μ => streamVal (env (.entry x μ))
      set u := Cslib.RowCompression.threshold items.toFinset n ρ z w
      have hquarter :
          Max.max (((1 / 4 : ℚ) : ℝ) * u)
              (Min.min (((1 / 4 : ℚ) : ℝ) * Max.max z (kthLargest K items.toFinset fun x => w x 0))
                (((3 / 4 : ℚ) : ℝ) * u)) =
            (1 / 4 : ℝ) * Cslib.RowCompression.newDefault items.toFinset n K ρ z w := by
        push_cast
        dsimp only [u]
        have hpos4 : (0 : ℝ) ≤ 1 / 4 := by norm_num
        conv_rhs =>
          rw [Cslib.RowCompression.newDefault, mul_max_of_nonneg _ _ hpos4,
            mul_min_of_nonneg _ _ hpos4]
        have h34 : (1 / 4 : ℝ) * (3 * Cslib.RowCompression.threshold items.toFinset n ρ z w) =
            (3 / 4) * Cslib.RowCompression.threshold items.toFinset n ρ z w := by ring
        rw [h34]
      change shiftClipVal 2
          (Max.max (((1 / 4 : ℚ) : ℝ) * u)
            (Min.min (((1 / 4 : ℚ) : ℝ) * Max.max z (kthLargest K items.toFinset fun x => w x 0))
              (((3 / 4 : ℚ) : ℝ) * u))) = _
      rw [hquarter]
      have hz_mem := newDefault_mem_unit (s := items.toFinset) (n := n) (K := K)
        hV.floor_norm.2 hV.oldDefault_norm.2
        (fun x hx μ => (hV.entry_norm x (List.mem_toFinset.mp hx) μ).2)
      exact shiftClipVal_eq_of_mul_eq (by norm_num; ring) (by linarith [hz_mem.1]) hz_mem.2)

/-- Uncompiled primitive `StreamSchedule` over `RowStreamIdx ι` computing
`Cslib.RowCompression.newDefault items.toFinset n K` (helper after [OpenAI2026LogSpace, (8.5)];
see #9181). -/
@[expose] noncomputable def rowCompressionNewDefaultPrimSchedule {ι : Type u} [DecidableEq ι]
    {Struct : Type v} (d : ℕ) (hd : 1 ≤ d) (items : List ι) (hNodup : items.Nodup) (n K : ℕ) :
    StreamSchedule (RowStreamIdx ι) Struct :=
  (rowCompressionNewDefaultFixed d hd items hNodup n K).toSchedule

/-- Uncompiled `FixedSchedule` computing `Cslib.RowCompression.update` for entry `(y, ν)` via
`rowCompressionThresholdFixed` and `rowCompressionNewDefaultFixed` (helper after
[OpenAI2026LogSpace, Section 8.2]; see #9181). -/
noncomputable def rowCompressionUpdateFixed {ι : Type u} [DecidableEq ι]
    {Struct : Type v} (d : ℕ) (hd : 1 ≤ d) (items : List ι) (hNodup : items.Nodup)
    (n K : ℕ) (y : ι) (ν : Fin 2) :
    FixedSchedule d hd (fun (env : RowStreamIdx ι → ℕ → ℤ) (_ : Struct → Bool) =>
        RowUpdateValidEnv items y env)
      (fun val _ =>
        Cslib.RowCompression.update items.toFinset n K
          (val .floor) (val .oldDefault) (fun x μ => val (.entry x μ)) y ν) :=
  let V : (RowStreamIdx ι → ℕ → ℤ) → (Struct → Bool) → Prop :=
    fun env _ => RowUpdateValidEnv items y env
  let uF := (rowCompressionThresholdFixed (Struct := Struct) d hd items hNodup n).weaken
    (V₂ := V) (fun hV => hV.toRowSupportValidEnv)
  let newDefF :=
    (rowCompressionNewDefaultFixed (Struct := Struct) d hd items hNodup n K).weaken
      (V₂ := V) (fun hV => hV.toRowSupportValidEnv)
  let wy0 := FixedSchedule.var (Struct := Struct) d hd V (.entry y 0) (fun hV => hV.target_norm 0)
  let wy1 := FixedSchedule.var (Struct := Struct) d hd V (.entry y 1) (fun hV => hV.target_norm 1)
  let wyNu := FixedSchedule.var (Struct := Struct) d hd V (.entry y ν) (fun hV => hV.target_norm ν)
  let entrySizeY := wy0.abs.max wy1.abs
  let c0 := FixedSchedule.const (Struct := Struct) d hd V 0 (by norm_num)
  let c1_2 := FixedSchedule.const (Struct := Struct) d hd V (1 / 2) (by norm_num)
  let c7_8 := FixedSchedule.const (Struct := Struct) d hd V (7 / 8) (by norm_num)
  let c1_16 := FixedSchedule.const (Struct := Struct) d hd V (1 / 16) (by norm_num)
  let excess4 := ((c1_2.mul entrySizeY).pairAvg uF.neg).max c0
  let rad32 := (c7_8.mul excess4).congrVal
    (fun val _ =>
      let u := Cslib.RowCompression.threshold items.toFinset n
        (val .floor) (val .oldDefault) (fun x μ => val (.entry x μ))
      Cslib.RowCompression.radius u (fun μ => val (.entry y μ)) / 32)
    (fun {env _} _ => by
      push_cast
      unfold Cslib.RowCompression.radius Cslib.RowCompression.entrySize
      set sY := Max.max |streamVal (env (.entry y 0))| |streamVal (env (.entry y 1))|
      set u := Cslib.RowCompression.threshold items.toFinset n
        (streamVal (env .floor)) (streamVal (env .oldDefault))
        (fun x μ => streamVal (env (.entry x μ)))
      have hpos4 : (0 : ℝ) ≤ 1 / 4 := by norm_num
      have hinner : ((1 / 2 : ℝ) * sY + -u) / 2 = (1 / 4) * (sY - 2 * u) := by ring
      have hmax : Max.max ((1 / 4 : ℝ) * (sY - 2 * u)) 0 = (1 / 4) * Max.max (sY - 2 * u) 0 := by
        rw [mul_max_of_nonneg _ 0 hpos4, mul_zero]
      rw [hinner, hmax]
      ring)
  let defScaled (q : ℚ) (hq : |q| ≤ 1) :=
    (FixedSchedule.dite (ν = 0)
        (fun _ => (FixedSchedule.const (Struct := Struct) d hd V q hq).mul newDefF)
        (fun _ => c0)).congrVal
      (fun val _ =>
        let z' := Cslib.RowCompression.newDefault items.toFinset n K
          (val .floor) (val .oldDefault) (fun x μ => val (.entry x μ))
        Cslib.RowCompression.defaultEntry z' ν * (q : ℝ))
      (fun _ => by
        unfold Cslib.RowCompression.defaultEntry
        by_cases hν : ν = 0
        · simp only [hν, ↓reduceDIte, ↓reduceIte]
          ring
        · simp [hν])
  let def16 := defScaled (1 / 16) (by norm_num)
  let def32 := defScaled (1 / 32) (by norm_num)
  let diff32 := ((c1_16.mul wyNu).pairAvg def16.neg).congrVal
    (fun val _ =>
      let z' := Cslib.RowCompression.newDefault items.toFinset n K
        (val .floor) (val .oldDefault) (fun x μ => val (.entry x μ))
      (val (.entry y ν) - Cslib.RowCompression.defaultEntry z' ν) / 32)
    (fun _ => by push_cast; ring)
  let clip32 := rad32.neg.max (diff32.min rad32)
  let upd64 := (clip32.pairAvg def32).congrVal
    (fun val _ =>
      Cslib.RowCompression.update items.toFinset n K
        (val .floor) (val .oldDefault) (fun x μ => val (.entry x μ)) y ν / 64)
    (fun {env _} _ => by
      set ρ := streamVal (env .floor)
      set z := streamVal (env .oldDefault)
      set w : ι → Fin 2 → ℝ := fun x μ => streamVal (env (.entry x μ))
      set u := Cslib.RowCompression.threshold items.toFinset n ρ z w
      set z' := Cslib.RowCompression.newDefault items.toFinset n K ρ z w
      change (Max.max (-(Cslib.RowCompression.radius u (w y) / 32))
          (Min.min ((w y ν - Cslib.RowCompression.defaultEntry z' ν) / 32)
            (Cslib.RowCompression.radius u (w y) / 32)) +
        Cslib.RowCompression.defaultEntry z' ν * ((1 / 32 : ℚ) : ℝ)) / 2 = _
      unfold Cslib.RowCompression.update Cslib.RowCompression.updateEntry
      have hpos32 : (0 : ℝ) ≤ 1 / 32 := by norm_num
      have h1 : -(Cslib.RowCompression.radius u (w y) / 32) =
          (1 / 32) * (-Cslib.RowCompression.radius u (w y)) := by ring
      have h2 : (w y ν - Cslib.RowCompression.defaultEntry z' ν) / 32 =
          (1 / 32) * (w y ν - Cslib.RowCompression.defaultEntry z' ν) := by ring
      have h3 : Cslib.RowCompression.radius u (w y) / 32 =
          (1 / 32) * Cslib.RowCompression.radius u (w y) := by ring
      rw [h1, h2, h3, ← mul_min_of_nonneg _ _ hpos32, ← mul_max_of_nonneg _ _ hpos32]
      push_cast
      ring)
  let raw := upd64.shiftClip 6 6 (by exact_mod_cast Nat.le_mul_of_pos_right 6 hd)
  raw.congrVal
    (fun val _ =>
      Cslib.RowCompression.update items.toFinset n K
        (val .floor) (val .oldDefault) (fun x μ => val (.entry x μ)) y ν)
    (fun {env _} hV => by
      set ρ := streamVal (env .floor)
      set z := streamVal (env .oldDefault)
      set w : ι → Fin 2 → ℝ := fun x μ => streamVal (env (.entry x μ))
      set z' := Cslib.RowCompression.newDefault items.toFinset n K ρ z w
      have hz'_mem := newDefault_mem_unit (s := items.toFinset) (n := n) (K := K)
        hV.floor_norm.2 hV.oldDefault_norm.2
        (fun x hx μ => (hV.entry_norm x (List.mem_toFinset.mp hx) μ).2)
      have hdef_mem : Cslib.RowCompression.defaultEntry z' ν ∈ Set.Icc (-1 : ℝ) 1 := by
        unfold Cslib.RowCompression.defaultEntry
        split_ifs
        · exact ⟨by linarith [hz'_mem.1], hz'_mem.2⟩
        · exact ⟨by norm_num, by norm_num⟩
      have hwy_mem := abs_le.mp (hV.target_norm ν).2
      have hupd_mem := Cslib.RowCompression.update_mem_Icc
        (s := items.toFinset) (n := n) (K := K) (ρ := ρ) (z := z) (w := w) y ν
      exact shiftClipVal_eq_of_mul_eq (by norm_num; ring)
        ((le_min hwy_mem.1 hdef_mem.1).trans hupd_mem.1)
        (hupd_mem.2.trans (max_le hwy_mem.2 hdef_mem.2)))

/-- Uncompiled primitive `StreamSchedule` over `RowStreamIdx ι` computing coordinate `(y, ν)` of
the compressed row `Cslib.RowCompression.update items.toFinset n K` (helper after
[OpenAI2026LogSpace, (8.6)]; see #9181). -/
@[expose] noncomputable def rowCompressionUpdatePrimSchedule {ι : Type u} [DecidableEq ι]
    {Struct : Type v} (d : ℕ) (hd : 1 ≤ d) (items : List ι) (hNodup : items.Nodup)
    (n K : ℕ) (y : ι) (ν : Fin 2) :
    StreamSchedule (RowStreamIdx ι) Struct :=
  (rowCompressionUpdateFixed d hd items hNodup n K y ν).toSchedule

/-- Compose `rowCompressionNewDefaultPrimSchedule` with child `StreamSchedule`s for the floor,
old default, and active support entries (uncompiled helper; not a machine-space certificate, see
#9181). -/
@[expose] noncomputable def rowCompressionNewDefaultSchedule {ι : Type u} [DecidableEq ι]
    {Op : Type u'} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (items : List ι) (hNodup : items.Nodup) (n K : ℕ)
    (floorS oldDefaultS : StreamSchedule Op Struct)
    (entryS : ι → Fin 2 → StreamSchedule Op Struct)
    (cC : ℕ)
    (hSlackFloor : floorS.slack = d) (hSlackDef : oldDefaultS.slack = d)
    (hSlackEntry : ∀ x ∈ items, ∀ μ, (entryS x μ).slack = d)
    (hLookFloor : floorS.lookaheadCoeff ≤ cC) (hLookDef : oldDefaultS.lookaheadCoeff ≤ cC)
    (hLookEntry : ∀ x ∈ items, ∀ μ, (entryS x μ).lookaheadCoeff ≤ cC) :
    StreamSchedule Op Struct :=
  let child : RowStreamIdx ι → StreamSchedule Op Struct
    | .floor => floorS
    | .oldDefault => oldDefaultS
    | .entry x μ => if x ∈ items then entryS x μ else ratSchedule d hd 0 (by norm_num)
  have hchild (P : StreamSchedule Op Struct → Prop) (hF : P floorS) (hD : P oldDefaultS)
      (hE : ∀ x ∈ items, ∀ μ, P (entryS x μ)) (hZ : P (ratSchedule d hd 0 (by norm_num))) :
      ∀ idx, P (child idx) := by
    intro idx
    cases idx with
    | floor => exact hF
    | oldDefault => exact hD
    | entry x μ =>
        dsimp only [child]
        split_ifs with hx
        · exact hE x hx μ
        · exact hZ
  let raw := (rowCompressionNewDefaultPrimSchedule (Struct := Struct) d hd items hNodup n
    K).compOfLookahead child cC
    (hchild (·.slack = d) hSlackFloor hSlackDef hSlackEntry rfl)
    (hchild (·.lookaheadCoeff ≤ cC) hLookFloor hLookDef hLookEntry (Nat.zero_le _))
  (raw.weakenValid
    (fun env sEnv =>
      floorS.ValidEnv env sEnv ∧ oldDefaultS.ValidEnv env sEnv ∧
        ∀ x ∈ items, ∀ μ, (entryS x μ).ValidEnv env sEnv)
    (fun {env sEnv} ⟨hFl, hDf, hEn⟩ => by
      have hCh : ∀ idx, (child idx).ValidEnv env sEnv :=
        hchild (·.ValidEnv env sEnv) hFl hDf hEn trivial
      have hNorm := fun idx => (child idx).emits_norm (hCh idx)
      exact ⟨hCh, ⟨hNorm .floor, hNorm .oldDefault, fun x _ μ => hNorm (.entry x μ)⟩⟩)).congrTarget
    (fun val sEnv =>
      Cslib.RowCompression.newDefault items.toFinset n K
        (floorS.targetVal val sEnv) (oldDefaultS.targetVal val sEnv)
        (fun x μ => (entryS x μ).targetVal val sEnv))
    (fun _ =>
      Cslib.RowCompression.newDefault_congr_on fun x hx μ => by
        have hmem : x ∈ items := List.mem_toFinset.mp hx
        dsimp only [child]
        simp only [hmem, ↓reduceIte])

/-- Compose `rowCompressionUpdatePrimSchedule` with child `StreamSchedule`s for the floor, old
default, and row entries (uncompiled helper; not a machine-space certificate, see #9181). -/
@[expose] noncomputable def rowCompressionUpdateSchedule {ι : Type u} [DecidableEq ι]
    {Op : Type u'} {Struct : Type v}
    (d : ℕ) (hd : 1 ≤ d) (items : List ι) (hNodup : items.Nodup) (n K : ℕ) (y : ι) (ν : Fin 2)
    (floorS oldDefaultS : StreamSchedule Op Struct)
    (entryS : ι → Fin 2 → StreamSchedule Op Struct)
    (cC : ℕ)
    (hSlackFloor : floorS.slack = d) (hSlackDef : oldDefaultS.slack = d)
    (hSlackEntry : ∀ x, (x = y ∨ x ∈ items) → ∀ μ, (entryS x μ).slack = d)
    (hLookFloor : floorS.lookaheadCoeff ≤ cC) (hLookDef : oldDefaultS.lookaheadCoeff ≤ cC)
    (hLookEntry : ∀ x, (x = y ∨ x ∈ items) → ∀ μ, (entryS x μ).lookaheadCoeff ≤ cC) :
    StreamSchedule Op Struct :=
  let child : RowStreamIdx ι → StreamSchedule Op Struct
    | .floor => floorS
    | .oldDefault => oldDefaultS
    | .entry x μ => if x = y ∨ x ∈ items then entryS x μ else ratSchedule d hd 0 (by norm_num)
  have hchild (P : StreamSchedule Op Struct → Prop) (hF : P floorS) (hD : P oldDefaultS)
      (hE : ∀ x, (x = y ∨ x ∈ items) → ∀ μ, P (entryS x μ))
      (hZ : P (ratSchedule d hd 0 (by norm_num))) : ∀ idx, P (child idx) := by
    intro idx
    cases idx with
    | floor => exact hF
    | oldDefault => exact hD
    | entry x μ =>
        dsimp only [child]
        split_ifs with hx
        · exact hE x hx μ
        · exact hZ
  let raw := (rowCompressionUpdatePrimSchedule (Struct := Struct) d hd items hNodup n K y
    ν).compOfLookahead child cC
    (hchild (·.slack = d) hSlackFloor hSlackDef hSlackEntry rfl)
    (hchild (·.lookaheadCoeff ≤ cC) hLookFloor hLookDef hLookEntry (Nat.zero_le _))
  (raw.weakenValid
    (fun env sEnv =>
      floorS.ValidEnv env sEnv ∧ oldDefaultS.ValidEnv env sEnv ∧
        (∀ μ, (entryS y μ).ValidEnv env sEnv) ∧
        ∀ x ∈ items, ∀ μ, (entryS x μ).ValidEnv env sEnv)
    (fun {env sEnv} ⟨hFl, hDf, hY, hEn⟩ => by
      have hCh : ∀ idx, (child idx).ValidEnv env sEnv :=
        hchild (·.ValidEnv env sEnv) hFl hDf
          (fun x hx μ => hx.elim (fun h => h ▸ hY μ) (fun hmem => hEn x hmem μ)) trivial
      have hNorm := fun idx => (child idx).emits_norm (hCh idx)
      exact ⟨hCh, ⟨⟨hNorm .floor, hNorm .oldDefault, fun x _ μ => hNorm (.entry x μ)⟩,
        fun μ => hNorm (.entry y μ)⟩⟩)).congrTarget
    (fun val sEnv =>
      Cslib.RowCompression.update items.toFinset n K
        (floorS.targetVal val sEnv) (oldDefaultS.targetVal val sEnv)
        (fun x μ => (entryS x μ).targetVal val sEnv) y ν)
    (fun {env sEnv} _ => by
      have hw_on : ∀ x ∈ items.toFinset, ∀ μ,
          (child (.entry x μ)).targetVal (fun op => streamVal (env op)) sEnv =
            (entryS x μ).targetVal (fun op => streamVal (env op)) sEnv :=
        fun x hx μ => by simp only [child, List.mem_toFinset.mp hx, or_true, ↓reduceIte]
      change Cslib.RowCompression.update items.toFinset n K _ _
          (fun x μ => (child (.entry x μ)).targetVal (fun op => streamVal (env op)) sEnv) y ν = _
      unfold Cslib.RowCompression.update
      dsimp only [child]
      rw [Cslib.RowCompression.threshold_congr_on hw_on,
        Cslib.RowCompression.newDefault_congr_on hw_on,
        show (fun μ => (child (.entry y μ)).targetVal (fun op => streamVal (env op)) sEnv) =
            fun μ => (entryS y μ).targetVal (fun op => streamVal (env op)) sEnv from
          funext fun μ => by simp only [child, true_or, ↓reduceIte]])

end RowCompressionSchedules

end Cslib.StreamArithmetic
