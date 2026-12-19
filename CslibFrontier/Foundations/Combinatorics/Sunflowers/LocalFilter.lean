/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.AdditiveSpectrum
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.DirectSum
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.LocalMap
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireExponent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Algebra.Group.AddChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local tensor filters, partial diagonals, Fourier checks, and convex-hull copying

This module builds the tensor-restriction primitives for [OpenAI, *An Exponential Bound for
Sunflowers*][OpenAI2026Sunflowers] directly on top of `Cslib.PartyTensor`,
`Cslib.PartyTensor.LocalMap`, `Cslib.PartyTensor.AdditiveSpectralPoint`, and
`Cslib.PartyTensor.SpectralPoint.unitExponent`:

* **Partial diagonals (`maskDiagonal`):** A common label shared across a subset `S : Finset I` of
  sites, shown equivalent in the restriction preorder (`antisymmRel_maskDiagonal_push_unit`) to
  `PartyTensor.push Subtype.val (PartyTensor.unit ℂ S (Fintype.card α))`. Its diagonal price
  `maskDiagonalPrice φ S` is `φ.toSpectralPoint.unitExponent (Subtype.val : S → I)`.
* **Controlled local maps (`ControlMap`):** Families of `PartyTensor.LocalMap`s chosen sitewise by
  classical control symbols, supporting precomposition, block-diagonal retention (`retainMap`),
  Kronecker products (`prodMap`), and direct-sum subtraction (`diffMap`) directly on
  `PartyTensor.directSum`.
* **Fourier zero-sum checks (`fourierMatrix`):** Character-orthogonality contractions of a
  character-labeled partial diagonal implementing the indicator `∑ i ∈ K, phase i (c i) (x i) = 0`.
* **Single-target copying (`copyMatrix`):** Convex-hull copying of a shared source label to a
  target site `z` at cost `maskDiagonalPrice φ P` whenever adjoining `z` preserves the diagonal
  price (`copy_cost_eq`).

## Main definitions

* `Cslib.Combinatorics.Sunflowers.MaskLeg`, `maskDiagonal`, `maskDiagonalPrice`, `spectralValue`,
  `logPrice`.
* `Cslib.Combinatorics.Sunflowers.ControlMap`, `ControlMap.localMap`, `ControlMap.eval`,
  `ControlMap.retainMap`, `ControlMap.prodMap`, `ControlMap.diffMap`.
* `Cslib.Combinatorics.Sunflowers.fourierMatrix`.
* `Cslib.Combinatorics.Sunflowers.CopyBits`, `copySign`, `copyInput`, `copyReturned`, `copyMatrix`.

## Main results

* `Cslib.Combinatorics.Sunflowers.antisymmRel_maskDiagonal_push_unit`,
  `spectralValue_maskDiagonal`, `logPrice_maskDiagonal`, `spectralRatio_filter_step`.
* `Cslib.Combinatorics.Sunflowers.eval_fourierMatrix`, `eval_copyMatrix`, `copy_cost_eq`.

## References

* [OpenAI, *An Exponential Bound for Sunflowers*][OpenAI2026Sunflowers], source revision
  `d8a83e95f2784780115951f4e26343f0de305676` (`OAI.Combinatorics.Sunflower.{Tensor,Prices,Control,
  Fourier,Copy}`)
-/

public section

namespace Cslib.Combinatorics.Sunflowers

open Finset Cslib.PartyTensor
open scoped BigOperators

noncomputable section

section MaskDiagonal

variable {I : Type}

/-- The leg index space of a partial diagonal supported on `S`: sites in `S` carry a symbol of `α`
and sites outside `S` carry a unique trivial value. -/
abbrev MaskLeg {I : Type*} (S : Finset I) (α : Type*) (i : I) : Type _ := i ∈ S → α

/-- The partial diagonal tensor over `ℂ` sharing a common symbol of `α` across the sites in `S`. -/
@[expose] def maskDiagonal [DecidableEq I] (S : Finset I) (α : Type)
    [Fintype α] [DecidableEq α] : PartyTensor ℂ I where
  Index := MaskLeg S α
  entry x := ∑ t : α, if ∀ i (hi : i ∈ S), x i hi = t then 1 else 0

/-- Contracting a local map against `maskDiagonal S α` sums the sitewise product over the shared
label. -/
theorem eval_maskDiagonal [Fintype I] [DecidableEq I] {B : I → Type}
    (S : Finset I) (α : Type) [Fintype α] [DecidableEq α]
    (f : LocalMap ℂ (maskDiagonal S α).Index B) (x : ∀ i, B i) :
    f.eval (maskDiagonal S α).entry x = ∑ t : α, ∏ i, f.matrix i (x i) (fun _ => t) := by
  classical
  simp only [LocalMap.eval, maskDiagonal, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (fun _ _ => t)]
  · simp
  · intro a _ ha
    refine ite_eq_right fun h => ha (funext fun i => funext fun hi => h i hi)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- On a nonempty mask `S` containing `i₀`, the entry of `maskDiagonal S α` tests whether every
site in `S` matches the label at `i₀`. -/
theorem maskDiagonal_entry_at [DecidableEq I] {S : Finset I} {i₀ : I} (hi₀ : i₀ ∈ S)
    {α : Type} [Fintype α] [DecidableEq α] (x : ∀ i, MaskLeg S α i) :
    (maskDiagonal S α).entry x = if ∀ i (hi : i ∈ S), x i hi = x i₀ hi₀ then 1 else 0 := by
  classical
  change (∑ t : α, if ∀ i (hi : i ∈ S), x i hi = t then (1 : ℂ) else 0) = _
  by_cases h : ∀ i (hi : i ∈ S), x i hi = x i₀ hi₀
  · rw [ite_eq_left h, Finset.sum_eq_single (x i₀ hi₀)]
    · exact ite_eq_left h
    · intro t _ ht
      exact ite_eq_right fun heq => ht (heq i₀ hi₀).symm
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun t _ => ite_eq_right fun heq => h fun i hi => ?_
    exact (heq i hi).trans (heq i₀ hi₀).symm

/-- Every partial diagonal on a nonempty mask over a nonempty alphabet has a nonzero entry. -/
theorem maskDiagonal_exists_ne_zero [DecidableEq I] {S : Finset I} (hS : S.Nonempty)
    (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] :
    ∃ x, (maskDiagonal S α).entry x ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hS
  let t₀ : α := Classical.arbitrary α
  refine ⟨fun _ _ => t₀, ?_⟩
  rw [maskDiagonal_entry_at hi₀]
  simp

/-- The Kronecker product of two nonzero party tensors over `ℂ` has a nonzero entry. -/
theorem mul_exists_ne_zero {X Y : PartyTensor ℂ I}
    (hX : ∃ x, X.entry x ≠ 0) (hY : ∃ y, Y.entry y ≠ 0) :
    ∃ z, (X * Y).entry z ≠ 0 := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := hY
  exact ⟨fun i => (a i, b i), mul_ne_zero ha hb⟩

/-- A partial diagonal over a smaller mask restricts from one over a larger mask. -/
theorem maskDiagonal_le_of_subset [Fintype I] [DecidableEq I] {S T : Finset I} (hST : S ⊆ T)
    (α : Type) [Fintype α] [DecidableEq α] :
    maskDiagonal S α ≤ maskDiagonal T α := by
  classical
  let f : LocalMap ℂ (maskDiagonal T α).Index (maskDiagonal S α).Index :=
    ⟨fun i => Matrix.of fun (y : MaskLeg S α i) (a : MaskLeg T α i) =>
      if ∀ h : i ∈ S, y h = a (hST h) then (1 : ℂ) else 0⟩
  refine ⟨f, funext fun y => ?_⟩
  rw [eval_maskDiagonal]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : ∀ i (hi : i ∈ S), y i hi = t
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fun hi' => hne (hi' hi))

/-- A partial diagonal over a nonempty mask `S` and finite alphabet `α` is mutually
restrictable with `PartyTensor.push Subtype.val (PartyTensor.unit ℂ S (Fintype.card α))`. -/
theorem antisymmRel_maskDiagonal_push_unit [Fintype I] [DecidableEq I]
    {S : Finset I} (hS : S.Nonempty) (α : Type) [Fintype α] [DecidableEq α] :
    AntisymmRel (· ≤ ·) (maskDiagonal S α)
      (PartyTensor.push (Subtype.val : S → I) (PartyTensor.unit ℂ S (Fintype.card α))) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hS
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let p := PartyTensor.push (Subtype.val : S → I) (PartyTensor.unit ℂ S (Fintype.card α))
  constructor
  · refine le_of_entry_eq (s := maskDiagonal S α) (t := p)
      (fun i (y : MaskLeg S α i) (j : {j : S // j.val = i}) => e (y (j.property ▸ j.val.property)))
      fun (x : ∀ i, MaskLeg S α i) => ?_
    refine (maskDiagonal_entry_at hi₀ x).trans ?_
    refine Eq.trans ?_ (push_entry (Subtype.val : S → I) (PartyTensor.unit ℂ S (Fintype.card α))
      (fun i j => e (x i (j.property ▸ j.val.property)))).symm
    by_cases h1 : ∀ i (hi : i ∈ S), x i hi = x i₀ hi₀
    · exact (ite_eq_left h1).trans (unit_entry_of fun a b =>
        congrArg e ((h1 a.val a.property).trans (h1 b.val b.property).symm)).symm
    · exact (ite_eq_right h1).trans (unit_entry_of_not fun h2 =>
        h1 fun i hi => e.injective (h2 ⟨i, hi⟩ ⟨i₀, hi₀⟩)).symm
  · refine le_of_entry_eq (s := p) (t := maskDiagonal S α)
      (fun i (y : p.Index i) (hi : i ∈ S) => e.symm (y ⟨⟨i, hi⟩, rfl⟩)) fun x => ?_
    refine (push_entry (Subtype.val : S → I) (PartyTensor.unit ℂ S (Fintype.card α)) x).trans ?_
    refine Eq.trans ?_
      (maskDiagonal_entry_at hi₀ (fun i hi => e.symm (x i ⟨⟨i, hi⟩, rfl⟩))).symm
    by_cases h1 : ∀ a b : S, x a.val ⟨a, rfl⟩ = x b.val ⟨b, rfl⟩
    · exact (unit_entry_of h1).trans (ite_eq_left fun i hi =>
        congrArg e.symm (h1 ⟨i, hi⟩ ⟨i₀, hi₀⟩)).symm
    · exact (unit_entry_of_not h1).trans (ite_eq_right fun h2 => h1 fun a b =>
        (e.symm.injective (h2 a.val a.property)).trans
          (e.symm.injective (h2 b.val b.property)).symm).symm

end MaskDiagonal

section SpectralPrices

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable (φ : AdditiveSpectralPoint ℂ I)

/-- The real value of an additive spectral point on a party tensor. -/
@[expose] noncomputable def spectralValue (T : PartyTensor ℂ I) : ℝ :=
  (φ T : ℝ)

/-- The base-two logarithmic price of a party tensor at an additive spectral point. -/
@[expose] noncomputable def logPrice (T : PartyTensor ℂ I) : ℝ :=
  Real.logb 2 (spectralValue φ T)

/-- The diagonal price of a subset `S` of sites at `φ`, reusing `SpectralPoint.unitExponent`. -/
@[expose] noncomputable def maskDiagonalPrice (S : Finset I) : ℝ :=
  φ.toSpectralPoint.unitExponent (Subtype.val : S → I)

/-- A tensor with a nonzero entry has strictly positive spectral value. -/
theorem spectralValue_pos {T : PartyTensor ℂ I} {x : ∀ i, T.Index i} (hx : T.entry x ≠ 0) :
    0 < spectralValue φ T :=
  zero_lt_one.trans_le (φ.toSpectralPoint.toUpperFunctional.one_le hx)

/-- Spectral value is multiplicative on tensor products. -/
@[simp, scoped grind =] theorem spectralValue_mul (S T : PartyTensor ℂ I) :
    spectralValue φ (S * T) = spectralValue φ S * spectralValue φ T :=
  φ.toSpectralPoint.map_mul S T

/-- Spectral value is additive on block direct sums. -/
@[simp, scoped grind =] theorem spectralValue_directSum (S T : PartyTensor ℂ I) :
    spectralValue φ (S.directSum T) = spectralValue φ S + spectralValue φ T := by
  simp only [spectralValue, φ.map_directSum, NNReal.coe_add]

/-- Spectral value is `1` on the unit tensor `1`. -/
@[simp, scoped grind =] theorem spectralValue_one : spectralValue φ 1 = 1 :=
  φ.toSpectralPoint.map_one

/-- Spectral value is `n` on the full unit tensor `unit ℂ I n`. -/
@[simp, scoped grind =] theorem spectralValue_unit (n : ℕ) :
    spectralValue φ (PartyTensor.unit ℂ I n) = n := by
  simp only [spectralValue, φ.map_unit, NNReal.coe_natCast]

/-- Spectral value is monotone under tensor restriction. -/
theorem spectralValue_mono {S T : PartyTensor ℂ I} (h : S ≤ T) :
    spectralValue φ S ≤ spectralValue φ T :=
  φ.toSpectralPoint.monotone h

/-- A tensor with strictly positive spectral value has a nonzero entry. -/
theorem exists_entry_ne_zero_of_spectralValue_pos {T : PartyTensor ℂ I}
    (hT : 0 < spectralValue φ T) : ∃ x, T.entry x ≠ 0 := by
  by_contra! hzero
  have hz : φ.toSpectralPoint T = 0 := φ.toSpectralPoint.toUpperFunctional.eq_zero hzero
  exact hT.ne' hz

/-- Log-price is additive on tensor products of nonzero tensors. -/
theorem logPrice_mul {S T : PartyTensor ℂ I} (hS : ∃ x, S.entry x ≠ 0)
    (hT : ∃ x, T.entry x ≠ 0) :
    logPrice φ (S * T) = logPrice φ S + logPrice φ T := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨y, hy⟩ := hT
  rw [logPrice, spectralValue_mul,
    Real.logb_mul (spectralValue_pos φ hx).ne' (spectralValue_pos φ hy).ne']
  rfl

/-- Log-price is monotone on nonzero tensors. -/
theorem logPrice_mono {S T : PartyTensor ℂ I} (hS : ∃ x, S.entry x ≠ 0) (h : S ≤ T) :
    logPrice φ S ≤ logPrice φ T := by
  obtain ⟨x, hx⟩ := hS
  exact Real.logb_le_logb_of_le (by norm_num) (spectralValue_pos φ hx) (spectralValue_mono φ h)

/-- Log-price of `1` is `0`. -/
@[simp, scoped grind =] theorem logPrice_one : logPrice φ 1 = 0 := by
  simp [logPrice]

/-- Log-price of the full unit tensor `unit ℂ I n` is `log₂ n`. -/
@[simp, scoped grind =] theorem logPrice_unit (n : ℕ) :
    logPrice φ (PartyTensor.unit ℂ I n) = Real.logb 2 n := by
  simp [logPrice]

/-- Spectral value of a partial diagonal over any nonempty finite alphabet. -/
theorem spectralValue_maskDiagonal {S : Finset I} (hS : S.Nonempty) (α : Type)
    [Fintype α] [DecidableEq α] [Nonempty α] :
    spectralValue φ (maskDiagonal S α) = (Fintype.card α : ℝ) ^ maskDiagonalPrice φ S := by
  change φ.toSpectralPoint (maskDiagonal S α) = _
  rw [φ.toSpectralPoint.congr (antisymmRel_maskDiagonal_push_unit hS α),
    φ.toSpectralPoint.apply_push_unit _ Fintype.card_pos]
  rfl

/-- Log-price of a partial diagonal over any nonempty finite alphabet. -/
theorem logPrice_maskDiagonal {S : Finset I} (hS : S.Nonempty) (α : Type)
    [Fintype α] [DecidableEq α] [Nonempty α] :
    logPrice φ (maskDiagonal S α) = maskDiagonalPrice φ S * Real.logb 2 (Fintype.card α) := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  rw [logPrice, spectralValue_maskDiagonal φ hS α, Real.logb_rpow_eq_mul_logb_of_pos hc]

/-- Diagonal price is nonnegative. -/
theorem maskDiagonalPrice_nonneg (S : Finset I) : 0 ≤ maskDiagonalPrice φ S :=
  φ.toSpectralPoint.unitExponent_nonneg _

/-- The full site set has diagonal price `1`. -/
@[simp, scoped grind =] theorem maskDiagonalPrice_univ :
    maskDiagonalPrice φ (Finset.univ : Finset I) = 1 :=
  φ.unitExponent_of_surjective fun i => ⟨⟨i, Finset.mem_univ i⟩, rfl⟩

/-- The empty site set has diagonal price `0`. -/
@[simp, scoped grind =] theorem maskDiagonalPrice_empty :
    maskDiagonalPrice φ ∅ = 0 := by
  have hconst : (Subtype.val : (∅ : Finset I) → I) = fun _ => Classical.arbitrary I :=
    Subsingleton.elim _ _
  simp only [maskDiagonalPrice, hconst, SpectralPoint.unitExponent_const]

/-- Every subset of sites has diagonal price at most `1`. -/
theorem maskDiagonalPrice_le_one (S : Finset I) : maskDiagonalPrice φ S ≤ 1 := by
  by_cases hS : S.Nonempty
  · have : Nonempty S := hS.to_subtype
    have hle : (φ.toSpectralPoint (PartyTensor.push (Subtype.val : S → I)
        (PartyTensor.unit ℂ S 2)) : ℝ) ≤ 2 := by
      exact_mod_cast φ.toSpectralPoint.toUpperFunctional.unit_le (Subtype.val : S → I) 2
    have hpos : (0 : ℝ) < φ.toSpectralPoint (PartyTensor.push (Subtype.val : S → I)
        (PartyTensor.unit ℂ S 2)) :=
      zero_lt_one.trans_le (by
        exact_mod_cast φ.toSpectralPoint.toUpperFunctional.one_le_unit (Subtype.val : S → I)
          (by decide : 1 ≤ 2))
    simpa [maskDiagonalPrice, SpectralPoint.unitExponent] using
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, maskDiagonalPrice_empty]
    norm_num

/-- The exact ratio recurrence for one equality-filter step on `PartyTensor.directSum`. -/
theorem spectralRatio_filter_step (R Q U V D : PartyTensor ℂ I)
    (hQ : ∃ x, Q.entry x ≠ 0) (hV : ∃ x, V.entry x ≠ 0) (hD : ∃ x, D.entry x ≠ 0) :
    spectralValue φ ((R * (V * D)).directSum (Q * U)) / spectralValue φ (Q * (V * D)) =
      spectralValue φ R / spectralValue φ Q +
        spectralValue φ U / (spectralValue φ V * spectralValue φ D) := by
  obtain ⟨xQ, hxQ⟩ := hQ
  obtain ⟨xV, hxV⟩ := hV
  obtain ⟨xD, hxD⟩ := hD
  simp only [spectralValue_directSum, spectralValue_mul]
  field_simp [(spectralValue_pos φ hxQ).ne', (spectralValue_pos φ hxV).ne',
    (spectralValue_pos φ hxD).ne']

end SpectralPrices

section Control

variable {I : Type} {C D : I → Type*} {A B E : I → Type}

/-- Sitewise local matrices indexed by classical controls, with output rows first. -/
abbrev ControlMap (C : I → Type*) (A B : I → Type) := ∀ i, C i → Matrix (B i) (A i) ℂ

namespace ControlMap

/-- Fix the classical controls `c` to obtain an ordinary `PartyTensor.LocalMap`. -/
@[expose] def localMap (M : ControlMap C A B) (c : ∀ i, C i) : LocalMap ℂ A B :=
  ⟨fun i => M i (c i)⟩

/-- Apply the control-selected local matrices to a tensor array. -/
@[expose] def eval [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
    (M : ControlMap C A B) (c : ∀ i, C i) (X : (∀ i, A i) → ℂ) (b : ∀ i, B i) : ℂ :=
  (M.localMap c).eval X b

/-- Precompose each site's control with a local map `f i`. -/
@[expose] def pre (f : ∀ i, D i → C i) (M : ControlMap C A B) : ControlMap D A B :=
  fun i d => M i (f i d)

/-- Evaluating a precomposed control map evaluates at the transformed controls. -/
@[simp, scoped grind =] theorem eval_pre [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
    (f : ∀ i, D i → C i) (M : ControlMap C A B) (d : ∀ i, D i)
    (X : (∀ i, A i) → ℂ) (b : ∀ i, B i) :
    (M.pre f).eval d X b = M.eval (fun i => f i (d i)) X b := rfl

/-- The identity local map on every control branch. -/
@[expose] def idMap {C : I → Type*} {A : I → Type} [∀ i, DecidableEq (A i)] : ControlMap C A A :=
  fun i _ => (LocalMap.id ℂ A).matrix i

/-- Evaluating `idMap` returns the input tensor unchanged. -/
@[simp, scoped grind =] theorem eval_idMap [Fintype I] [DecidableEq I]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (c : ∀ i, C i) (X : (∀ i, A i) → ℂ) (b : ∀ i, A i) :
    (idMap (C := C) (A := A)).eval c X b = X b :=
  congrFun (LocalMap.eval_id X) b

/-- Only the selected output rows affect an output entry. -/
theorem eval_congr_at [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
    {M : ControlMap C A B} {N : ControlMap D A B} {c : ∀ i, C i} {d : ∀ i, D i}
    (X : (∀ i, A i) → ℂ) {b : ∀ i, B i}
    (h : ∀ i a, M i (c i) (b i) a = N i (d i) (b i) a) :
    M.eval c X b = N.eval d X b := by
  simp only [eval, localMap, LocalMap.eval, h]

/-- Block-diagonal retention: keep a basis label in `C i` while using it to choose a matrix on
`A i → B i`. -/
@[expose] def retainMap {C : I → Type} [∀ i, DecidableEq (C i)]
    (M : ControlMap (fun i => D i × C i) A B) :
    ControlMap D (fun i => C i × A i) (fun i => C i × B i) :=
  fun i d => Matrix.of fun y x => if x.1 = y.1 then M i (d, y.1) y.2 x.2 else 0

/-- Evaluating `retainMap` applies the slice map at the retained basis labels. -/
theorem eval_retainMap [Fintype I] [DecidableEq I] {C : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (M : ControlMap (fun i => D i × C i) A B) (d : ∀ i, D i)
    (X : (∀ i, C i × A i) → ℂ) (y : ∀ i, C i × B i) :
    (retainMap M).eval d X y =
      M.eval (fun i => (d i, (y i).1))
        (fun a => X fun i => ((y i).1, a i)) (fun i => (y i).2) := by
  classical
  change (∑ x, (∏ i, if (x i).1 = (y i).1 then M i (d i, (y i).1) (y i).2 (x i).2 else 0) * X x) =
    _
  let e := Equiv.arrowProdEquivProdArrow I C A
  calc
    _ = ∑ p : (∀ i, C i) × (∀ i, A i),
        (∏ i, if p.1 i = (y i).1 then M i (d i, (y i).1) (y i).2 (p.2 i) else 0) *
          X fun i => (p.1 i, p.2 i) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Fintype.prod_ite_zero, ← funext_iff, ite_mul, zero_mul]
      simp [eval, localMap, LocalMap.eval]

/-- Kronecker product of two controlled local maps sharing the same control. -/
@[expose] def prodMap {A' B' : I → Type} (M : ControlMap C A B) (N : ControlMap C A' B') :
    ControlMap C (fun i => A i × A' i) (fun i => B i × B' i) :=
  fun i c => Matrix.of fun y x => M i c y.1 x.1 * N i c y.2 x.2

/-- Evaluating `prodMap` multiplies the evaluations of its factors. -/
theorem eval_prodMap [Fintype I] [DecidableEq I] {A' B' : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (A' i)]
    (M : ControlMap C A B) (N : ControlMap C A' B') (c : ∀ i, C i)
    (X : (∀ i, A i) → ℂ) (Y : (∀ i, A' i) → ℂ) (b : ∀ i, B i × B' i) :
    (prodMap M N).eval c (fun a => X (fun i => (a i).1) * Y (fun i => (a i).2)) b =
      M.eval c X (fun i => (b i).1) * N.eval c Y (fun i => (b i).2) := by
  -- `LocalMap.parallel` is opaque in `LocalMap.lean`, so `eval_parallel` cannot rewrite `prodMap`
  -- without modifying `LocalMap.lean`; unfold the sitewise product directly.
  simp only [eval, localMap, prodMap, LocalMap.eval, Matrix.of_apply]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow I A A') _ _ fun a => ?_
  simp only [Equiv.arrowProdEquivProdArrow_apply, Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

/-- Block difference map on `PartyTensor.directSum`, negating the second block at a designated
site `j`. -/
@[expose] def diffMap [DecidableEq I] {A' : I → Type} (j : I)
    (M : ControlMap C A B) (N : ControlMap C A' B) :
    ControlMap C (fun i => A i ⊕ A' i) B :=
  fun i c => Matrix.fromCols (M i c) ((if i = j then (-1 : ℂ) else 1) • N i c)

/-- Evaluating `diffMap` on a block direct sum subtracts the second evaluation from the first. -/
theorem eval_diffMap [Fintype I] [DecidableEq I] (j : I)
    (R S : PartyTensor ℂ I)
    (M : ControlMap C R.Index B) (N : ControlMap C S.Index B) (c : ∀ i, C i) (b : ∀ i, B i) :
    (diffMap j M N).eval c (R.directSum S).entry b = M.eval c R.entry b - N.eval c S.entry b := by
  have hds := LocalMap.eval_directSum R S ((diffMap j M N).localMap c) b
  have hleft : LocalMap.eval (X := R.Index)
      ⟨fun i => (((diffMap j M N).localMap c).matrix i).submatrix (fun a => a) Sum.inl⟩
      R.entry b = M.eval c R.entry b := by
    simp [eval, localMap, diffMap, LocalMap.eval]
  have hright : LocalMap.eval (X := S.Index)
      ⟨fun i => (((diffMap j M N).localMap c).matrix i).submatrix (fun a => a) Sum.inr⟩
      S.entry b = -(N.eval c S.entry b) := by
    simp only [eval, localMap, diffMap, LocalMap.eval, Matrix.submatrix_apply,
      Matrix.fromCols_apply_inr, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true, neg_mul, one_mul, Finset.sum_neg_distrib]
  exact hds.trans ((congrArg₂ (· + ·) hleft hright).trans (sub_eq_add_neg _ _).symm)

/-- Fixed controls matching `Q.entry` witness `Q ≤ R` in `PartyTensor ℂ I`. -/
theorem le_of_eval [Fintype I] [DecidableEq I] {R Q : PartyTensor ℂ I}
    (M : ControlMap C R.Index Q.Index) (c : ∀ i, C i)
    (h : ∀ b, M.eval c R.entry b = Q.entry b) : Q ≤ R :=
  ⟨M.localMap c, funext h⟩

end ControlMap

end Control

section Fourier

variable {I : Type} [Fintype I] [DecidableEq I]
variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] {C : I → Type*} {B : I → Type}

-- mono-type: AddChar Γ ℂ is a PartyTensor ℂ I index, fixing Γ to Type 0
/-- Controlled local character matrices implementing a zero-sum check over a finite abelian group
`Γ` on the sites in `K`, with normalization at site `i₀`. -/
@[expose] noncomputable def fourierMatrix (K : Finset I) (i₀ : I)
    (phase : ∀ i, C i → B i → Γ) :
    ControlMap C (maskDiagonal K (AddChar Γ ℂ)).Index B :=
  fun i c => Matrix.of fun x (a : MaskLeg K (AddChar Γ ℂ) i) =>
    (if i = i₀ then (Fintype.card Γ : ℂ)⁻¹ else 1) *
    if h : i ∈ K then a h (phase i c x) else 1

-- mono-type: AddChar Γ ℂ is a PartyTensor ℂ I index, fixing Γ to Type 0
/-- Contracting `fourierMatrix` against the character-labeled partial diagonal evaluates the
indicator that `∑ i ∈ K, phase i (c i) (x i) = 0`. -/
theorem eval_fourierMatrix (K : Finset I) (i₀ : I) (phase : ∀ i, C i → B i → Γ)
    (c : ∀ i, C i) (x : ∀ i, B i) :
    (fourierMatrix K i₀ phase).eval c (maskDiagonal K (AddChar Γ ℂ)).entry x =
      if (∑ i ∈ K, phase i (c i) (x i)) = 0 then (1 : ℂ) else 0 := by
  classical
  rw [ControlMap.eval, eval_maskDiagonal]
  have hterm (χ : AddChar Γ ℂ) :
      (∏ i, ((fourierMatrix K i₀ phase).localMap c).matrix i (x i) (fun _ => χ)) =
        (Fintype.card Γ : ℂ)⁻¹ * χ (∑ i ∈ K, phase i (c i) (x i)) := by
    change (∏ i, (if i = i₀ then (Fintype.card Γ : ℂ)⁻¹ else 1) *
      if h : i ∈ K then χ (phase i (c i) (x i)) else 1) = _
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      Cslib.ForMathlib.AddChar.map_sum_eq_prod]
    congr 1
    simp [Finset.prod_ite_mem]
  simp_rw [hterm]
  rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  split_ifs <;> simp [Fintype.card_ne_zero]

end Fourier

section Copy

/-- Length-`n` Boolean strings used by the single-target convex-hull copying construction. -/
abbrev CopyBits (n : ℕ) := Fin n → Bool

/-- Sign encoding of a bit in the convex-hull copying device. -/
@[expose] def copySign (b : Bool) : ℂ := if b then -1 else 1

private theorem copySign_average {n : ℕ} (i j : Fin (n + 1)) (v : CopyBits n) :
    (∑ b : Bool, copySign b / 2 * copySign ((i.insertNth (α := fun _ => Bool) b v) j)) =
      if i = j then 1 else 0 := by
  cases j using i.succAboveCases with
  | x => norm_num [Fintype.sum_bool, copySign]
  | p j =>
    simp only [Fin.insertNth_apply_succAbove, Fin.ne_succAbove, ite_false, Fintype.sum_bool]
    cases v j <;> norm_num [copySign]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Input partial diagonal for copying a label from `P` to target site `z`. -/
abbrev copyInput (P : Finset I) (z : I) (n : ℕ) : PartyTensor ℂ I :=
  maskDiagonal (insert z P) (CopyBits (n + 1))

/-- Returned partial diagonal after copying a label from `P`. -/
abbrev copyReturned (P : Finset I) (n : ℕ) : PartyTensor ℂ I :=
  maskDiagonal P (CopyBits n)

/-- Local control matrices for the single-target convex-hull equality test. -/
@[expose] def copyMatrix (P : Finset I) (z s₀ : I) (n : ℕ) :
    ControlMap (fun _ : I => Fin (n + 1)) (copyInput P z n).Index (copyReturned P n).Index :=
  fun s label => Matrix.of fun (x : MaskLeg P (CopyBits n) s)
      (y : MaskLeg (insert z P) (CopyBits (n + 1)) s) =>
    let t : CopyBits (n + 1) := if h : s ∈ insert z P then y h else fun _ => false
    (if (∀ h : s ∈ P, x h = label.removeNth t) then 1 else 0) *
      (if s = s₀ then copySign (t label) / 2 else 1) *
      (if s = z then copySign (t label) else 1)

private theorem copy_basis_product {P : Finset I} {z s₀ : I} (h₀ : s₀ ∈ P)
    {n : ℕ} (control : I → Fin (n + 1)) (i : Fin (n + 1)) (hc : ∀ s ∈ P, control s = i)
    (x : ∀ s, MaskLeg P (CopyBits n) s) (t : CopyBits (n + 1)) :
    (∏ s, ((copyMatrix P z s₀ n).localMap control).matrix s (x s) (fun _ => t)) =
      (if ∀ s (h : s ∈ P), x s h = i.removeNth t then 1 else 0) *
        (copySign (t i) / 2) * copySign (t (control z)) := by
  classical
  have hlocal (s : I) :
      ((copyMatrix P z s₀ n).localMap control).matrix s (x s) (fun _ => t) =
        (if (∀ h : s ∈ P, x s h = i.removeNth t) then 1 else 0) *
        (if s = s₀ then copySign (t i) / 2 else 1) *
        (if s = z then copySign (t (control z)) else 1) := by
    change (if ∀ h : s ∈ P, x s h = (control s).removeNth (if _ : s ∈ insert z P then t else _)
        then (1 : ℂ) else 0) *
      (if s = s₀ then copySign ((if _ : s ∈ insert z P then t else _) (control s)) / 2 else 1) *
      (if s = z then copySign ((if _ : s ∈ insert z P then t else _) (control s)) else 1) = _
    by_cases h : s ∈ P
    · have hi := hc s h
      have h' : s ∈ insert z P := Finset.mem_insert_of_mem h
      by_cases hz : s = z
      · subst s
        simp [hi, h']
      · simp [hi, h', hz]
    · have hne : s ≠ s₀ := fun he => h (he ▸ h₀)
      by_cases hz : s = z
      · subst s
        simp [h, hne]
      · simp [h, hne, hz]
  simp_rw [hlocal]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_boole]
  simp

private theorem copy_sum_delete {n : ℕ} (i j : Fin (n + 1)) (u : CopyBits n → ℂ) :
    (∑ t : CopyBits (n + 1), u (i.removeNth t) * (copySign (t i) / 2) * copySign (t j)) =
      (if i = j then 1 else 0) * ∑ v, u v := by
  classical
  let term (t : CopyBits (n + 1)) := u (i.removeNth t) * (copySign (t i) / 2) * copySign (t j)
  let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) => Bool) i
  calc
    _ = ∑ bv : Bool × CopyBits n, term (e bv) := (e.sum_comp term).symm
    _ = ∑ v : CopyBits n, ∑ b : Bool, term (e (b, v)) :=
      (Fintype.sum_prod_type _).trans Finset.sum_comm
    _ = ∑ v : CopyBits n, u v * (if i = j then 1 else 0) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      calc
        _ = ∑ b : Bool, u v *
              (copySign b / 2 * copySign ((i.insertNth (α := fun _ => Bool) b v) j)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          change u (i.removeNth (i.insertNth (α := fun _ => Bool) b v)) *
            (copySign ((i.insertNth (α := fun _ => Bool) b v) i) / 2) * _ = _
          simp only [Fin.removeNth_insertNth, Fin.insertNth_apply_same, mul_assoc]
          rfl
        _ = _ := by rw [← Finset.mul_sum, copySign_average]
    _ = _ := (Finset.sum_mul _ _ _).symm.trans (mul_comm _ _)

/-- Evaluating `copyMatrix` under the common-source promise tests whether `control z = i` and
returns `copyReturned P n`. -/
theorem eval_copyMatrix {P : Finset I} {z s₀ : I} (h₀ : s₀ ∈ P) {n : ℕ}
    (control : I → Fin (n + 1)) (i : Fin (n + 1)) (hc : ∀ s ∈ P, control s = i)
    (x : ∀ s, (copyReturned P n).Index s) :
    (copyMatrix P z s₀ n).eval control (copyInput P z n).entry x =
      (if i = control z then 1 else 0) * (copyReturned P n).entry x := by
  classical
  rw [ControlMap.eval, eval_maskDiagonal]
  let u (v : CopyBits n) : ℂ := if ∀ s (h : s ∈ P), x s h = v then 1 else 0
  have h1 : (∑ t : CopyBits (n + 1),
      ∏ s, ((copyMatrix P z s₀ n).localMap control).matrix s (x s) (fun _ => t)) =
      ∑ t : CopyBits (n + 1), u (i.removeNth t) * (copySign (t i) / 2) * copySign (t (control z)) :=
    Finset.sum_congr rfl fun t _ => (copy_basis_product h₀ control i hc x t).trans (by
      congr 2
      dsimp only [u]
      split_ifs <;> rfl)
  have h2 : (copyReturned P n).entry x = ∑ v : CopyBits n, u v := by
    change (∑ v : CopyBits n, _) = _
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [u]
    split_ifs <;> rfl
  rw [h1, copy_sum_delete i (control z) u, h2]

/-- When adjoining target `z` preserves the diagonal price of `P`, the single-target copying
device has log-price cost `maskDiagonalPrice φ P`, uniformly in `n`. -/
theorem copy_cost_eq [Nonempty I] {P : Finset I} {z : I}
    (φ : AdditiveSpectralPoint ℂ I) (hP : P.Nonempty)
    (h : maskDiagonalPrice φ (insert z P) = maskDiagonalPrice φ P) (n : ℕ) :
    logPrice φ (copyInput P z n) - logPrice φ (copyReturned P n) = maskDiagonalPrice φ P := by
  rw [copyInput, copyReturned, logPrice_maskDiagonal φ (Finset.insert_nonempty z P),
    logPrice_maskDiagonal φ hP, h]
  simp only [CopyBits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  push_cast
  ring

end Copy

end

end Cslib.Combinatorics.Sunflowers
