/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetentionDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.PolynomialAtomCutoffs
import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyNumExpr
import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumFunctions

/-!
# Outputs from the final clamped row

The last compression group always has slack one. Its rank is computed from its
retained positions and padded with its own default. The row outputs read the two
signals and this rank in the same fixed dyadic unit.

## Main definitions

* `HierarchyParams.H4RankEnvironment.RetentionInputDigits.finalRankDigits`: the digits of the
  padded rank of the final clamped row.
* `HierarchyParams.H4RankEnvironment.RetentionInputDigits.rowOutputDigits`: the digits of
  a row output.
* `HierarchyParams.H4RankEnvironment.unitRowExpr`,
  `HierarchyParams.H4RankEnvironment.rowDecoderExpr`,
  `HierarchyParams.H4RankEnvironment.correctionEntryExpr`: the arithmetic of the row outputs and
  of the correction cutoff.

## Main results

* `HierarchyParams.H4RankEnvironment.RetentionInputDigits.finalRankDigits_spec`: the rank digits
  represent the padded rank.
* `HierarchyParams.H4RankEnvironment.RetentionInputDigits.unitRowDigits_value`: the digits
  represent the detector score, preparation and auxiliary rows of the estimator.
* `HierarchyParams.H4RankEnvironment.rowDecoderExpr_value`: the general row decoder represents
  the estimator's entry output in the output unit.
* `HierarchyParams.H4RankEnvironment.correctionEntryExpr_spec`: the correction cutoff fits in
  half the output unit.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.RowCompression Cslib.SignedDigitStream
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow

/-- The clamped-row rank takes the maximum of the stored default and the rank of the
listed first coordinates. -/
@[expose] def finalRankExpr : NumExpr Bool := .maximum (.leaf false) (.leaf true)

namespace RetentionInputDigits

variable {ι : Type*} (x : RetentionInputDigits ι)

/-- The final rank reads the default and an order statistic of the listed positions. -/
@[expose] def finalRankDigits (pos : ℕ → Option ι) (K count t : ℕ) : Dig :=
  let operand : Bool → ℕ → Dig := fun useRank =>
    if useRank then rankDigits K count (x.firstRankOperand pos) else x.oldDefault
  finalRankExpr.digits operand t

/-- The rank digits represent the mathematical rank padded with default copies, including
when fewer than `K` positions are listed. Only the default and the first signals of the listed
positions are read. -/
theorem finalRankDigits_spec {s : Finset ι} {z U : ℝ} {w : ι → Fin 2 → ℝ}
    {pos : ℕ → Option ι} {K count : ℕ} (hlist : PosList s z w count pos)
    (hK : 0 < K) (hU : 0 ≤ U) (hz0 : 0 ≤ z)
    (hnorm : ∀ i < count, ∀ y, pos i = some y → (streamVal fun t => (x.entry y 0 t).val) ≤ 1)
    (hw : ∀ i < count, ∀ y, pos i = some y →
      U * streamVal (fun t => (x.entry y 0 t).val) = w y 0)
    (hzNorm : |streamVal (fun t => (x.oldDefault t).val)| ≤ 1)
    (hz : U * streamVal (fun t => (x.oldDefault t).val) = z) :
    let r := streamVal fun t => (x.finalRankDigits pos K count t).val
    |r| ≤ 1 ∧ U * r = firstRank s K z w := by
  obtain ⟨hrNorm, hr⟩ := x.firstRankDigits_spec hU hnorm hw K
  let operand : Bool → ℕ → Dig := fun useRank =>
    if useRank then rankDigits K count (x.firstRankOperand pos) else x.oldDefault
  have hv : finalRankExpr.Valid (fun i => streamVal (fun t => (operand i t).val)) :=
    ⟨hzNorm, hrNorm⟩
  change |streamVal (fun t => (finalRankExpr.digits operand t).val)| ≤ 1 ∧
    U * streamVal (fun t => (finalRankExpr.digits operand t).val) = _
  rw [NumExpr.streamVal_digits _ hv]
  refine ⟨NumExpr.abs_eval_le_one hv, ?_⟩
  simp only [finalRankExpr, NumExpr.eval, operand, Bool.false_eq_true, ↓reduceIte,
    mul_max_of_nonneg _ _ hU]
  rw [hz, hr, hlist.firstRank_eq hz0 hK]

end RetentionInputDigits

/-- The final clamped row signals and the padded rank. -/
inductive RowOutputInput where
  /-- The first coordinate. -/
  | first
  /-- The second coordinate. -/
  | second
  /-- The padded rank of first coordinates. -/
  | rank
  deriving DecidableEq

/-- Row functions whose values lie in the unit interval before any column operations. -/
inductive UnitRowOutput where
  /-- The detector score. -/
  | score
  /-- The preparation row. -/
  | preparation
  /-- The auxiliary row used for incoming gates. -/
  | auxiliary
  deriving DecidableEq

/-- The fixed-scale arithmetic for the detector score, preparation and auxiliary row. -/
def unitRowExpr (s : ℕ) (kind : UnitRowOutput) : NumExpr RowOutputInput :=
  let first : NumExpr RowOutputInput := .leaf .first
  let rank : NumExpr RowOutputInput := .leaf .rank
  match kind with
  | .score => .mul (exprϕ s first) (exprρ s rank)
  | .preparation => .mul (.switch (1 / 4096) (3 / 8192) s first) (exprρ s rank)
  | .auxiliary => .mul (.switch (1 / 16384) (1 / 8192) s first)
      (.coSwitch (1 / 204800) (1 / 102400) s rank)

private theorem theta_value : concreteParams.θ = 1 / 2048 := by
  rw [concreteParams, concrete_θ]
  norm_num

/-- The three row functions evaluate on the clamped signals in their original units. -/
theorem unitRowExpr_spec (s : ℕ) (kind : UnitRowOutput) {a : RowOutputInput → ℝ}
    (hx : |a .first| ≤ 1) (hr : |a .rank| ≤ 1) :
    (unitRowExpr s kind).Valid a ∧
      (unitRowExpr s kind).eval a =
        match kind with
        | .score => concreteParams.ϕ (2 ^ s * a .first) * concreteParams.ρ (2 ^ s * a .rank)
        | .preparation =>
          polynomialPrepCutoff4 concreteParams.θ (2 ^ s * a .first) *
            concreteParams.ρ (2 ^ s * a .rank)
        | .auxiliary =>
          polynomialAuxCutoff4 concreteParams.θ (2 ^ s * a .first) (2 ^ s * a .rank) := by
  have hfirst : (NumExpr.leaf RowOutputInput.first).Valid a := hx
  have hrank : (NumExpr.leaf RowOutputInput.rank).Valid a := hr
  have hpow : (1 : ℚ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hpow' : (1 : ℚ) ≤ 2 ^ (s + 1) := one_le_pow₀ (by norm_num)
  obtain ⟨hρ, hρval⟩ := exprρ_spec s hrank
  cases kind with
  | score =>
    obtain ⟨hϕ, hϕval⟩ := exprϕ_spec s hfirst
    exact ⟨⟨hϕ, hρ⟩, by rw [unitRowExpr, NumExpr.eval, hϕval, hρval]; rfl⟩
  | preparation =>
    refine ⟨⟨NumExpr.valid_switch hfirst (by norm_num) (by linarith)
      (by linarith), hρ⟩, ?_⟩
    rw [unitRowExpr, NumExpr.eval, NumExpr.eval_switch (by norm_num), hρval,
      polynomialPrepCutoff4, theta_value]
    norm_num [NumExpr.eval]
  | auxiliary =>
    refine ⟨⟨NumExpr.valid_switch hfirst (by norm_num) (by linarith) (by linarith),
      NumExpr.valid_coSwitch hrank (by norm_num) (by linarith) (by linarith)⟩, ?_⟩
    rw [unitRowExpr, NumExpr.eval, NumExpr.eval_switch (by norm_num),
      NumExpr.eval_coSwitch (by norm_num), polynomialAuxCutoff4, theta_value]
    norm_num [NumExpr.eval]

/-- The arithmetic expression for the general entry decoder. The supplied entry expression
represents the entry cutoff divided by the eventual output unit. -/
def rowDecoderExpr (s ζBits : ℕ) (entry : NumExpr RowOutputInput) : NumExpr RowOutputInput :=
  let den : NumExpr RowOutputInput := .maximum (.const 1 2)
    (.clip 0 (2 ^ (s + ζBits)) (.leaf .second))
  .scale 64 (.mul (.mul entry (exprρ s (.leaf .rank))) (.recip den))

/-- If the supplied entry expression fits in half the output unit, the decoder is normalized
and applies the row gate and the clipped denominator. -/
theorem rowDecoderExpr_spec (s ζBits : ℕ) {entry : NumExpr RowOutputInput}
    {a : RowOutputInput → ℝ} (he : entry.Valid a) (heBound : |entry.eval a| ≤ 1 / 2)
    (hv : |a .second| ≤ 1) (hr : |a .rank| ≤ 1) :
    (rowDecoderExpr s ζBits entry).Valid a ∧
      (rowDecoderExpr s ζBits entry).eval a =
        entry.eval a * concreteParams.ρ (2 ^ s * a .rank) /
          clip (2 ^ (s + ζBits) * a .second) := by
  let y : NumExpr RowOutputInput := .leaf .second
  let den : NumExpr RowOutputInput := .maximum (.const 1 2) (.clip 0 (2 ^ (s + ζBits)) y)
  have hy : y.Valid a := hv
  have hpow : (1 : ℚ) ≤ 2 ^ (s + ζBits) := one_le_pow₀ (by norm_num)
  have hdenValid : den.Valid a :=
    ⟨⟨by decide, by decide⟩, NumExpr.valid_clip hy (by norm_num) (by linarith)⟩
  have hden : den.eval a = clip (2 ^ (s + ζBits) * a .second) := by
    change max _ ((NumExpr.clip 0 (2 ^ (s + ζBits)) y).eval a) = _
    rw [NumExpr.eval_clip (by positivity)]
    simp only [NumExpr.eval, Nat.cast_one, Nat.cast_ofNat, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_zero, sub_zero, ← max_assoc, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), clip, y]
  obtain ⟨hgate, hgateVal⟩ := exprρ_spec s (show (NumExpr.leaf RowOutputInput.rank).Valid a from hr)
  have hd := clip_bounds (2 ^ (s + ζBits) * a .second)
  have hrec : den.eval a ∈ Set.Icc (1 / 4 : ℝ) 1 := hden ▸ ⟨by linarith [hd.1], hd.2⟩
  let inner : NumExpr RowOutputInput := .mul (.mul entry (exprρ s (.leaf .rank))) (.recip den)
  have hi : inner.Valid a := ⟨⟨he, hgate⟩, hdenValid, hrec⟩
  have hval : (64 : ℝ) * inner.eval a =
      entry.eval a * concreteParams.ρ (2 ^ s * a .rank) / den.eval a := by
    simp only [inner, NumExpr.eval, hgateVal]
    field_simp [show den.eval a ≠ 0 by linarith [hrec.1]]
  have ha : |entry.eval a * concreteParams.ρ (2 ^ s * a .rank)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (concreteParams.ρ_nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (concreteParams.ρ_le_one _)).trans heBound
  have hdenlo : 1 / 2 ≤ den.eval a := hden.symm ▸ hd.1
  have hdenpos : 0 < den.eval a := by linarith
  have hb : |(64 : ℝ) * inner.eval a| ≤ 1 := by
    rw [hval, abs_div, abs_of_pos hdenpos, div_le_one hdenpos]
    exact ha.trans hdenlo
  have hvalid : (NumExpr.scale 64 inner).Valid a :=
    NumExpr.valid_scale hi (by exact_mod_cast hb)
  refine ⟨hvalid, ?_⟩
  change (NumExpr.scale 64 inner).eval a = _
  rw [NumExpr.eval_scale]
  norm_num
  rw [hval, hden]

/-- **The row decoder in the output unit.** If the entry expression represents `φ` of the first
signal in the unit `2 ^ c` and fits in half of it, the decoder represents the estimator's entry
output in the same unit, at the signals and rank in the unit `2 ^ s` and the sensitivity
`ζ = 2 ^ -ζBits`. -/
theorem rowDecoderExpr_value (s c ζBits : ℕ) {ζ : ℝ} (hζ : ζ = ((2 : ℝ) ^ ζBits)⁻¹)
    {entry : NumExpr RowOutputInput} {a : RowOutputInput → ℝ} (φ : ℝ → ℝ)
    (h : entry.Valid a ∧ |entry.eval a| ≤ 1 / 2 ∧ (2 : ℝ) ^ c * entry.eval a = φ (2 ^ s * a .first))
    (hv : |a .second| ≤ 1) (hr : |a .rank| ≤ 1) :
    (rowDecoderExpr s ζBits entry).Valid a ∧
      (2 : ℝ) ^ c * (rowDecoderExpr s ζBits entry).eval a =
        entryOutput concreteParams φ ζ (2 ^ s * a .first) (2 ^ s * a .second)
          (2 ^ s * a .rank) := by
  obtain ⟨hvalid, hval⟩ := rowDecoderExpr_spec s ζBits h.1 h.2.1 hv hr
  have hden : (2 : ℝ) ^ (s + ζBits) * a .second = 2 ^ s * a .second / ζ := by
    rw [hζ, div_eq_mul_inv, inv_inv, pow_add]
    ring
  refine ⟨hvalid, ?_⟩
  rw [hval, hden, entryOutput, ← mul_div_assoc, ← mul_assoc, h.2.2]

/-- The correction cutoff in the row output unit, with the source atom cap. -/
def correctionEntryExpr (s c rounds : ℕ) : NumExpr RowOutputInput :=
  let x : NumExpr RowOutputInput := .leaf .first
  let bounded := NumExpr.minimum (.const (rounds + 2) (2 ^ s)) (.maximum (.const 0 1) x)
  .scale (2 ^ s / 2 ^ c) (exprQ s bounded)

private theorem concrete_atomCap :
    concreteParams.toHierarchyParams.atomCap = (concreteParams.k : ℝ) + 2 := by
  have hθ : concreteParams.θ₂ = 1 / 1024 := by
    rw [concreteParams, concrete_θ₂]
    norm_num
  have hp : (0 : ℝ) ≤ concreteParams.k := Nat.cast_nonneg _
  change max ((concreteParams.k : ℝ) + 1) concreteParams.θ₂ + 1 = _
  rw [hθ, max_eq_left (by linarith)]
  ring

/-- The correction entry uses the concrete bounded atom cutoff and occupies at most half the
output unit, as required by the row decoder. -/
theorem correctionEntryExpr_spec (s c : ℕ) {a : RowOutputInput → ℝ}
    (hx : |a .first| ≤ 1) (hs : concreteParams.k + 2 ≤ 2 ^ s)
    (hc : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c) :
    let expr := correctionEntryExpr s c concreteParams.k
    expr.Valid a ∧ |expr.eval a| ≤ 1 / 2 ∧
      (2 : ℝ) ^ c * expr.eval a =
        concreteParams.toHierarchyParams.atomCutoff (2 ^ s * a .first) := by
  let x : NumExpr RowOutputInput := .leaf .first
  let k := concreteParams.k
  let bounded : NumExpr RowOutputInput :=
    .minimum (.const (k + 2) (2 ^ s)) (.maximum (.const 0 1) x)
  have hv : bounded.Valid a := ⟨⟨hs, by positivity⟩, ⟨by decide, by decide⟩, hx⟩
  have hb : (2 : ℝ) ^ s * bounded.eval a =
      min concreteParams.toHierarchyParams.atomCap (max 0 (2 ^ s * a .first)) := by
    simp only [bounded, NumExpr.eval, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_zero,
      Nat.cast_one, zero_div, mul_min_of_nonneg _ _ (by positivity : 0 ≤ (2 : ℝ) ^ s),
      mul_max_of_nonneg _ _ (by positivity : 0 ≤ (2 : ℝ) ^ s), mul_zero, concrete_atomCap, x]
    rw [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨hQ, hval⟩ := exprQ_spec s hv
  let cutoff := concreteParams.toHierarchyParams.atomCutoff (2 ^ s * a .first)
  have hcut : (exprQ s bounded).eval a = cutoff / 2 ^ s := by
    rw [hval, hb]
    rfl
  have hcut' : (2 : ℝ) ^ s * (exprQ s bounded).eval a = cutoff := by
    rw [hcut, mul_div_cancel₀ _ (by positivity)]
  refine NumExpr.scale_two_pow_spec hQ hcut' ?_
  rw [abs_of_nonneg (concreteParams.toHierarchyParams.atomCutoff_nonneg _)]
  linarith [concreteParams.toHierarchyParams.atomCutoff_le (2 ^ s * a .first)]

namespace RetentionInputDigits

variable {ι : Type*} (x : RetentionInputDigits ι)

/-- Read both coordinates and the padded rank in the last clamp unit. A hole
has zero coordinates and uses the same padded rank as every present ordinal. -/
@[expose] def rowOutputOperand (pos : ℕ → Option ι) (K count : ℕ)
    (endpoint : Option ι) : RowOutputInput → ℕ → Dig
  | .first, t => endpoint.elim zeroDig fun y => x.entry y 0 t
  | .second, t => endpoint.elim zeroDig fun y => x.entry y 1 t
  | .rank, t => x.finalRankDigits pos K count t

/-- The arithmetic digits of the row output. -/
@[expose] def rowOutputDigits (expr : NumExpr RowOutputInput) (pos : ℕ → Option ι)
    (K count : ℕ) (endpoint : Option ι) (t : ℕ) : Dig :=
  expr.digits (x.rowOutputOperand pos K count endpoint) t

/-- The final clamped row supplies the digit streams for a detector score, preparation row,
or auxiliary row in the unit `2 ^ s`. This describes the row output before any column operation.
Only the default, the first signals of the listed positions and the queried first signal are
read. -/
theorem unitRowDigits_value (s : ℕ) (kind : UnitRowOutput) {mask : Finset ι}
    {z : ℝ} {w : ι → Fin 2 → ℝ} {pos : ℕ → Option ι} {K count : ℕ}
    (hlist : PosList mask z w count pos) (hK : 0 < K) (hz0 : 0 ≤ z)
    (hnorm : ∀ i < count, ∀ y, pos i = some y → streamVal (fun t => (x.entry y 0 t).val) ≤ 1)
    (hw : ∀ i < count, ∀ y, pos i = some y →
      (2 : ℝ) ^ s * streamVal (fun t => (x.entry y 0 t).val) = w y 0)
    (hzNorm : |streamVal (fun t => (x.oldDefault t).val)| ≤ 1)
    (hz : (2 : ℝ) ^ s * streamVal (fun t => (x.oldDefault t).val) = z) (y : ι)
    (hy : |streamVal (fun t => (x.entry y 0 t).val)| ≤ 1)
    (hy' : (2 : ℝ) ^ s * streamVal (fun t => (x.entry y 0 t).val) = w y 0) :
    let q := firstRank mask K z w
    (streamVal fun t => (x.rowOutputDigits (unitRowExpr s kind) pos K count (some y) t).val) =
      match kind with
      | .score => concreteParams.ϕ (w y 0) * concreteParams.ρ q
      | .preparation => polynomialPrepCutoff4 concreteParams.θ (w y 0) * concreteParams.ρ q
      | .auxiliary => polynomialAuxCutoff4 concreteParams.θ (w y 0) q := by
  intro q
  obtain ⟨hrNorm, hr⟩ := x.finalRankDigits_spec hlist hK (by positivity) hz0 hnorm hw hzNorm hz
  let a i := streamVal fun t => (x.rowOutputOperand pos K count (some y) i t).val
  have hx : |a .first| ≤ 1 := hy
  have hr' : |a .rank| ≤ 1 := hrNorm
  obtain ⟨hvalid, hval⟩ := unitRowExpr_spec s kind hx hr'
  unfold rowOutputDigits
  rw [NumExpr.streamVal_digits _ hvalid, hval]
  have h1 : (2 : ℝ) ^ s * a .first = w y 0 := hy'
  have h2 : (2 : ℝ) ^ s * a .rank = q := hr
  cases kind <;> simp only [h1, h2]

end RetentionInputDigits

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
