/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.Majorant.Interval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Ring

/-!
# Box semantics, domain clamping, and non-planar leaf verifier soundness

This module defines the real semantics of six-dimensional fixed-point boxes (`MemBox`, `BoxValid`),
the derived Gram quantities (`pairVx`, `pairVy`, `pairD`, `pairU1`, `pairU2`, `pairX1`, `pairX2`,
`pairP`, `pairDetM`, `pairDetM2`, `pairK00`, `pairK11`, `pairK01`, `pairDetK`), and proves
soundness of domain clamping (`clampBox_sound`) and the three non-planar leaf checkers
(`chkSchur_sound`, `chkGram_sound`, `chkShep_sound`).

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.MemBox`: `Prop`-valued structure witnessing
  that the six Gram coordinates of `u : Fin 4 → E` lie in a fixed-point box `b : Cert.BoxI`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.BoxValid`: validity predicate asserting
  `pairCost u 0 ≤ 27735 / 100000` for every canonical admissible tuple in `b`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.CrossBounds`: lower and upper bounds on
  the four cross inner products of `u` derived from `MemBox u b`.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.clampBox_sound`: every accepted domain
  clamping step preserves `MemBox`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.chkSchur_sound`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.chkGram_sound`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.chkShep_sound`: soundness of the Schur,
  Gram PSD, and Sheppard/Hadamard leaf checkers.

## Implementation notes

Representing `MemBox` and `CrossBounds` as `Prop`-valued structures eliminates nested conjunction
projections across both the leaf checkers here and the planar certificate stages in
`PlanarModels.lean` and `PlanarCert.lean`. Clamping and leaf soundness depend on `Interval.lean`'s
scoped `memI_auto` tactic.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Derived Gram quantities and box semantics -/

/-- Squared norm `(1 + pairSab u) / 2` of the midpoint `(u 0 + u 1) / 2`. -/
noncomputable abbrev pairVx (u : Fin 4 → E) : ℝ := (1 + pairSab u) / 2

/-- Squared norm `(1 + pairScd u) / 2` of the midpoint `(u 2 + u 3) / 2`. -/
noncomputable abbrev pairVy (u : Fin 4 → E) : ℝ := (1 + pairScd u) / 2

/-- Gram determinant `pairVx u * pairVy u - pairRb u ^ 2` of the two midpoints. -/
noncomputable abbrev pairD (u : Fin 4 → E) : ℝ := pairVx u * pairVy u - pairRb u ^ 2

/-- Scaled cross-projection coefficient `pairO1 u / pairD u`. -/
noncomputable abbrev pairU1 (u : Fin 4 → E) : ℝ := pairO1 u / pairD u

/-- Scaled cross-projection coefficient `pairO2 u / pairD u`. -/
noncomputable abbrev pairU2 (u : Fin 4 → E) : ℝ := pairO2 u / pairD u

/-- Dimensionless coupling parameter `pairU1 u * pairRb u`. -/
noncomputable abbrev pairX1 (u : Fin 4 → E) : ℝ := pairU1 u * pairRb u

/-- Dimensionless coupling parameter `pairU2 u * pairRb u`. -/
noncomputable abbrev pairX2 (u : Fin 4 → E) : ℝ := pairU2 u * pairRb u

/-- Product term `pairU1 u * pairU2 u * pairVx u * pairVy u` in the planar matrix determinant. -/
noncomputable abbrev pairP (u : Fin 4 → E) : ℝ :=
  pairU1 u * pairU2 u * pairVx u * pairVy u

/-- Exterior planar determinant `(1 - pairX1 u) * (1 - pairX2 u) - pairP u`. -/
noncomputable abbrev pairDetM (u : Fin 4 → E) : ℝ :=
  (1 - pairX1 u) * (1 - pairX2 u) - pairP u

/-- Interior planar determinant `(1 - pairX1 u) * (1 - pairX2 u) - 2 * pairP u`. -/
noncomputable abbrev pairDetM2 (u : Fin 4 → E) : ℝ :=
  (1 - pairX1 u) * (1 - pairX2 u) - 2 * pairP u

/-- Residual squared norm `(1 - pairSab u) / 2 - pairO1 u ^ 2 * pairVx u / pairD u`. -/
noncomputable abbrev pairK00 (u : Fin 4 → E) : ℝ :=
  (1 - pairSab u) / 2 - pairO1 u ^ 2 * pairVx u / pairD u

/-- Residual squared norm `(1 - pairScd u) / 2 - pairO2 u ^ 2 * pairVy u / pairD u`. -/
noncomputable abbrev pairK11 (u : Fin 4 → E) : ℝ :=
  (1 - pairScd u) / 2 - pairO2 u ^ 2 * pairVy u / pairD u

/-- Residual inner product `pairTau u + pairO1 u * pairO2 u * pairRb u / pairD u`. -/
noncomputable abbrev pairK01 (u : Fin 4 → E) : ℝ :=
  pairTau u + pairO1 u * pairO2 u * pairRb u / pairD u

/-- Determinant `pairK00 u * pairK11 u - pairK01 u ^ 2` of the residual `2 × 2` Gram matrix. -/
noncomputable abbrev pairDetK (u : Fin 4 → E) : ℝ :=
  pairK00 u * pairK11 u - pairK01 u ^ 2

/-- Membership of the six Gram coordinates of `u : Fin 4 → E` in the fixed-point box `b`. -/
structure MemBox (u : Fin 4 → E) (b : Cert.BoxI) : Prop where
  /-- `pairSab u ∈ [b.a0, b.a1]`. -/
  sab : MemI (pairSab u) ⟨b.a0, b.a1⟩
  /-- `pairScd u ∈ [b.b0, b.b1]`. -/
  scd : MemI (pairScd u) ⟨b.b0, b.b1⟩
  /-- `pairRb u ∈ [b.r0, b.r1]`. -/
  rb : MemI (pairRb u) ⟨b.r0, b.r1⟩
  /-- `pairO1 u ∈ [b.o10, b.o11]`. -/
  o1 : MemI (pairO1 u) ⟨b.o10, b.o11⟩
  /-- `pairO2 u ∈ [b.o20, b.o21]`. -/
  o2 : MemI (pairO2 u) ⟨b.o20, b.o21⟩
  /-- `pairTau u ∈ [b.t0, b.t1]`. -/
  tau : MemI (pairTau u) ⟨b.t0, b.t1⟩

/-- Every canonical admissible `4`-tuple inside box `b` satisfies the certified zero-threshold
pair-cost bound `pairCost u 0 ≤ 27735 / 100000`. -/
@[expose] def BoxValid (b : Cert.BoxI) : Prop :=
  ∀ u : Fin 4 → E, IsAdmissiblePair u → 0 ≤ pairO1 u → pairO1 u ≤ pairO2 u →
    MemBox u b → pairCost u 0 ≤ 27735 / 100000

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pairSab_le_one {u : Fin 4 → E} (hadm : IsAdmissiblePair u) : pairSab u ≤ 1 :=
  (real_inner_le_norm (u 0) (u 1)).trans_eq (by rw [hadm.1 0, hadm.1 1, mul_one])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pairScd_le_one {u : Fin 4 → E} (hadm : IsAdmissiblePair u) : pairScd u ≤ 1 :=
  (real_inner_le_norm (u 2) (u 3)).trans_eq (by rw [hadm.1 2, hadm.1 3, mul_one])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pairVx_nonneg {u : Fin 4 → E} (hadm : IsAdmissiblePair u) : 0 ≤ pairVx u := by
  obtain ⟨_, hab, _⟩ := hadm
  dsimp only [pairVx, pairSab]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pairVy_nonneg {u : Fin 4 → E} (hadm : IsAdmissiblePair u) : 0 ≤ pairVy u := by
  obtain ⟨_, _, hcd, _⟩ := hadm
  dsimp only [pairVy, pairScd]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pairRb_pos {u : Fin 4 → E} (hadm : IsAdmissiblePair u) : 0 < pairRb u := by
  obtain ⟨_, _, _, hac, had, hbc, hbd, _⟩ := hadm
  dsimp only [pairRb]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pairDetM_sub_pairP (u : Fin 4 → E) : pairDetM u - pairP u = pairDetM2 u := by
  dsimp only [pairDetM, pairDetM2]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem not_memBox_of_isEmptyBox {b : Cert.BoxI} (hemp : Cert.isEmptyBox b = true)
    (u : Fin 4 → E) : ¬MemBox u b := by
  intro ⟨ha, hb, hr, ho1, ho2, ht⟩
  simp only [Cert.isEmptyBox, Bool.or_eq_true, iblt_iff] at hemp
  rcases hemp with ((((h | h) | h) | h) | h) | h <;>
    linarith [ha.lo_le, ha.le_hi, hb.lo_le, hb.le_hi, hr.lo_le, hr.le_hi,
      ho1.lo_le, ho1.le_hi, ho2.lo_le, ho2.le_hi, ht.lo_le, ht.le_hi, valI_lt h]

omit [BorelSpace E] in
theorem boxValid_of_isEmptyBox {b : Cert.BoxI} (hemp : Cert.isEmptyBox b = true) :
    BoxValid (E := E) b :=
  fun u _ _ _ hm => (not_memBox_of_isEmptyBox hemp u hm).elim

/-! ### Residual Gram PSD bounds and Schur-complement inequalities -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pair_k00_k11_k01_psd {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (hD_pos : 0 < pairD u) :
    0 ≤ pairK00 u ∧ 0 ≤ pairK11 u ∧ pairK01 u ^ 2 ≤ pairK00 u * pairK11 u := by
  obtain ⟨_, _, _, _, _, _, _, hwu_sq, hwv_sq, hwuv, _⟩ := pair_orth_residuals hadm.1 hD_pos
  dsimp only [pairK00, pairK11, pairK01, pairVx, pairVy, pairD]
  refine ⟨hwu_sq ▸ sq_nonneg _, hwv_sq ▸ sq_nonneg _, ?_⟩
  rw [← hwuv, ← hwu_sq, ← hwv_sq]
  simpa only [sq_abs, mul_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem schur_mul2_eq (a b : ℝ) (sig : Int) :
    2 * (3 / 14 * a + (sig : ℝ) * (8 / 35) * b) =
      ((15 : Int) * a + (sig * 16 : Int) * b) / (35 : Int) := by
  push_cast
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem schur_mul2_sq (a b : ℝ) (sig : Int) :
    (2 * (3 / 14 * a + (sig : ℝ) * (8 / 35) * b)) ^ 2 =
      ((15 : Int) * a + (sig * 16 : Int) * b) ^ 2 / (1225 : Int) := by
  rw [schur_mul2_eq]
  push_cast
  ring

private structure SchurBoxData (u : Fin 4 → E) (b : Cert.BoxI) (sig : Int) : Prop where
  ha1_m : MemI (1322905 / 1000000 - pairSab u) ⟨Cert.c2I - b.a1, Cert.c2I - b.a0⟩
  ha2_m : MemI (1322905 / 1000000 + pairSab u) ⟨Cert.c2I + b.a0, Cert.c2I + b.a1⟩
  hd1_m : MemI (1322905 / 1000000 - pairScd u) ⟨Cert.c2I - b.b1, Cert.c2I - b.b0⟩
  hd2_m : MemI (1322905 / 1000000 + pairScd u) ⟨Cert.c2I + b.b0, Cert.c2I + b.b1⟩
  hm11_35 : MemI ((15 : Int) * pairRb u + (sig * 16 : Int) * pairTau u)
    (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.r0, b.r1⟩) (Cert.ivScaleInt (sig * 16) ⟨b.t0, b.t1⟩))
  hm22_35 : MemI ((15 : Int) * pairTau u + (sig * 16 : Int) * pairRb u)
    (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.t0, b.t1⟩) (Cert.ivScaleInt (sig * 16) ⟨b.r0, b.r1⟩))
  hm12_35 : MemI ((15 : Int) * pairO2 u + (sig * 16 : Int) * pairO1 u)
    (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o20, b.o21⟩) (Cert.ivScaleInt (sig * 16) ⟨b.o10, b.o11⟩))
  hm21_35 : MemI ((15 : Int) * pairO1 u + (sig * 16 : Int) * pairO2 u)
    (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o10, b.o11⟩) (Cert.ivScaleInt (sig * 16) ⟨b.o20, b.o21⟩))
  hx1_m : MemI ((1322905 / 1000000 + pairSab u) *
      ((1322905 / 1000000 - pairSab u) * (1322905 / 1000000 - pairScd u) -
        (2 * (3 / 14 * pairRb u + (sig : ℝ) * (8 / 35) * pairTau u)) ^ 2) -
      (1322905 / 1000000 - pairSab u) *
        (2 * (3 / 14 * pairO1 u + (sig : ℝ) * (8 / 35) * pairO2 u)) ^ 2)
    (Cert.ivSub
      (Cert.ivMul ⟨Cert.c2I + b.a0, Cert.c2I + b.a1⟩
        (Cert.ivSub (Cert.ivMul ⟨Cert.c2I - b.a1, Cert.c2I - b.a0⟩
            ⟨Cert.c2I - b.b1, Cert.c2I - b.b0⟩)
          (Cert.ivDivInt (Cert.ivSq (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.r0, b.r1⟩)
            (Cert.ivScaleInt (sig * 16) ⟨b.t0, b.t1⟩))) 1225)))
      (Cert.ivMul ⟨Cert.c2I - b.a1, Cert.c2I - b.a0⟩
        (Cert.ivDivInt (Cert.ivSq (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o10, b.o11⟩)
          (Cert.ivScaleInt (sig * 16) ⟨b.o20, b.o21⟩))) 1225)))
  hx2_m : MemI ((1322905 / 1000000 + pairSab u) *
      ((1322905 / 1000000 - pairSab u) * (1322905 / 1000000 + pairScd u) -
        (2 * (3 / 14 * pairO2 u + (sig : ℝ) * (8 / 35) * pairO1 u)) ^ 2) -
      (1322905 / 1000000 - pairSab u) *
        (2 * (3 / 14 * pairTau u + (sig : ℝ) * (8 / 35) * pairRb u)) ^ 2)
    (Cert.ivSub
      (Cert.ivMul ⟨Cert.c2I + b.a0, Cert.c2I + b.a1⟩
        (Cert.ivSub (Cert.ivMul ⟨Cert.c2I - b.a1, Cert.c2I - b.a0⟩
            ⟨Cert.c2I + b.b0, Cert.c2I + b.b1⟩)
          (Cert.ivDivInt (Cert.ivSq (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o20, b.o21⟩)
            (Cert.ivScaleInt (sig * 16) ⟨b.o10, b.o11⟩))) 1225)))
      (Cert.ivMul ⟨Cert.c2I - b.a1, Cert.c2I - b.a0⟩
        (Cert.ivDivInt (Cert.ivSq (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.t0, b.t1⟩)
          (Cert.ivScaleInt (sig * 16) ⟨b.r0, b.r1⟩))) 1225)))
  hy_m : MemI ((1322905 / 1000000 + pairSab u) *
        |2 * (3 / 14 * pairRb u + (sig : ℝ) * (8 / 35) * pairTau u)| *
        |2 * (3 / 14 * pairO2 u + (sig : ℝ) * (8 / 35) * pairO1 u)| +
      (1322905 / 1000000 - pairSab u) *
        |2 * (3 / 14 * pairO1 u + (sig : ℝ) * (8 / 35) * pairO2 u)| *
        |2 * (3 / 14 * pairTau u + (sig : ℝ) * (8 / 35) * pairRb u)|)
    (Cert.ivDivInt (Cert.ivAdd
      (Cert.ivMul ⟨Cert.c2I + b.a0, Cert.c2I + b.a1⟩
        (Cert.ivMul
          (Cert.ivAbs (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.r0, b.r1⟩)
            (Cert.ivScaleInt (sig * 16) ⟨b.t0, b.t1⟩)))
          (Cert.ivAbs (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o20, b.o21⟩)
            (Cert.ivScaleInt (sig * 16) ⟨b.o10, b.o11⟩)))))
      (Cert.ivMul ⟨Cert.c2I - b.a1, Cert.c2I - b.a0⟩
        (Cert.ivMul
          (Cert.ivAbs (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o10, b.o11⟩)
            (Cert.ivScaleInt (sig * 16) ⟨b.o20, b.o21⟩)))
          (Cert.ivAbs (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.t0, b.t1⟩)
            (Cert.ivScaleInt (sig * 16) ⟨b.r0, b.r1⟩)))))) 1225)
  hsq21_m : MemI ((2 * (3 / 14 * pairO1 u + (sig : ℝ) * (8 / 35) * pairO2 u)) ^ 2)
    (Cert.ivDivInt (Cert.ivSq (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o10, b.o11⟩)
      (Cert.ivScaleInt (sig * 16) ⟨b.o20, b.o21⟩))) 1225)
  hsch : schurPairIneq (pairSab u) (pairScd u) ⟪u 0, u 2⟫ ⟪u 1, u 3⟫
    ⟪u 0, u 3⟫ ⟪u 1, u 2⟫ (sig : ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem schurBoxData_of_memBox {u : Fin 4 → E} {b : Cert.BoxI} {sig : Int}
    (hadm : IsAdmissiblePair u) (hm : MemBox u b) (hsig : sig = 1 ∨ sig = -1) :
    SchurBoxData u b sig := by
  rcases hm with ⟨ha, hcd, hr, ho1, ho2, ht⟩
  have mkSub {x : ℝ} {lo hi : Int} (h : MemI x ⟨lo, hi⟩) :
      MemI (1322905 / 1000000 - x) ⟨Cert.c2I - hi, Cert.c2I - lo⟩ := by
    rw [← valI_c2I]
    simpa only [Cert.ivSub, Cert.ivConst, intSub_eq] using memI_sub (memI_const Cert.c2I) h
  have mkAdd {x : ℝ} {lo hi : Int} (h : MemI x ⟨lo, hi⟩) :
      MemI (1322905 / 1000000 + x) ⟨Cert.c2I + lo, Cert.c2I + hi⟩ := by
    rw [← valI_c2I]
    simpa only [Cert.ivAdd, Cert.ivConst, intAdd_eq] using memI_add (memI_const Cert.c2I) h
  have ha1_m := mkSub ha
  have hd1_m := mkSub hcd
  have ha2_m := mkAdd ha
  have hd2_m := mkAdd hcd
  have hm11_35 := memI_add (memI_scaleInt 15 hr) (memI_scaleInt (sig * 16) ht)
  have hm22_35 := memI_add (memI_scaleInt 15 ht) (memI_scaleInt (sig * 16) hr)
  have hm12_35 := memI_add (memI_scaleInt 15 ho2) (memI_scaleInt (sig * 16) ho1)
  have hm21_35 := memI_add (memI_scaleInt 15 ho1) (memI_scaleInt (sig * 16) ho2)
  have mk_sq {x y : ℝ} {v : Cert.Ival}
      (hm_xy : MemI ((15 : Int) * x + (sig * 16 : Int) * y) v) :
      MemI ((2 * (3 / 14 * x + (sig : ℝ) * (8 / 35) * y)) ^ 2)
        (Cert.ivDivInt (Cert.ivSq v) 1225) :=
    schur_mul2_sq x y sig ▸ memI_divInt (k := 1225) (by norm_num) (memI_sq hm_xy)
  have hsq21_m := mk_sq hm21_35
  have hx1_m := memI_sub (memI_mul ha2_m (memI_sub (memI_mul ha1_m hd1_m) (mk_sq hm11_35)))
    (memI_mul ha1_m hsq21_m)
  have hx2_m := memI_sub (memI_mul ha2_m (memI_sub (memI_mul ha1_m hd2_m) (mk_sq hm12_35)))
    (memI_mul ha1_m (mk_sq hm22_35))
  have hdiv1225 (x y a b c d : ℝ) :
      (x * (35 * a * (35 * b)) + y * (35 * c * (35 * d))) / ((1225 : Int) : ℝ) =
      x * a * b + y * c * d := by
    push_cast
    ring
  have habs35 (x y : ℝ) :
      |(15 : Int) * x + (sig * 16 : Int) * y| =
        35 * |2 * (3 / 14 * x + (sig : ℝ) * (8 / 35) * y)| := by
    rw [schur_mul2_eq x y sig, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < ((35 : Int) : ℝ))]
    push_cast
    ring
  have hy_m := memI_divInt (k := 1225) (by norm_num) (memI_add
    (memI_mul ha2_m (memI_mul (memI_abs hm11_35) (memI_abs hm12_35)))
    (memI_mul ha1_m (memI_mul (memI_abs hm21_35) (memI_abs hm22_35))))
  rw [habs35 (pairRb u), habs35 (pairO2 u), habs35 (pairO1 u), habs35 (pairTau u),
    hdiv1225] at hy_m
  have hsch : schurPairIneq (pairSab u) (pairScd u) ⟪u 0, u 2⟫ ⟪u 1, u 3⟫
      ⟪u 0, u 3⟫ ⟪u 1, u 2⟫ (sig : ℝ) := by
    rcases hadm with ⟨_, _, _, _, _, _, _, hs1, hs2, _, _⟩
    rcases hsig with rfl | rfl
    · simpa only [Int.cast_one, pairSab, pairScd] using hs1
    · simpa only [Int.cast_neg, Int.cast_one, pairSab, pairScd] using hs2
  exact ⟨ha1_m, ha2_m, hd1_m, hd2_m, hm11_35, hm22_35, hm12_35, hm21_35,
    hx1_m, hx2_m, hy_m, hsq21_m, hsch⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem calcSchurRhsHi_sound {u : Fin 4 → E} {b : Cert.BoxI} {sig : Int}
    (hadm : IsAdmissiblePair u) (hm : MemBox u b)
    (hsig : sig = 1 ∨ sig = -1) (hok : 0 ≤ Cert.calcSchurRhsHi b sig) :
    0 ≤ (pairSab u + pairScd u) / 2 + 3 / 7 * pairRb u +
      (sig : ℝ) * (16 / 35) * pairTau u - 1322905 / 1000000 +
      valI (Cert.calcSchurRhsHi b sig) := by
  unfold Cert.calcSchurRhsHi at hok ⊢
  cases hpre : Cert.schurPre b sig with
  | none =>
    simp only [hpre] at hok
    omega
  | some sp =>
    simp only [hpre, bindIval_eq] at hok ⊢
    unfold Cert.schurPre at hpre
    simp only [bindIval_eq] at hpre
    split_ifs at hpre with hc1 hc2
    injection hpre with hsp
    subst hsp
    split_ifs at hok ⊢ with hc3 hc4
    · omega
    · omega
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, ible_false_iff] at hc1 hc2 hc3 hc4
      obtain ⟨ha1_m, ha2_m, _, _, hm11_35, _, _, _, _, hx2_m, hy_m, hsq21_m, hsch⟩ :=
        schurBoxData_of_memBox hadm hm hsig
      have hden_m := memI_add (memI_sub (memI_const Cert.c2I)
        (memI_div_ofNat 2 (memI_add hm.sab hm.scd)))
        (memI_divInt (k := 35) (by norm_num) hm11_35)
      rw [valI_c2I, ← schur_mul2_eq (pairRb u) (pairTau u) sig] at hden_m
      have hrhs_m := memI_divPos (memI_add (memI_sq (memI_div_ofNat 2 (memI_sub hm.sab hm.scd)))
        (memI_add (memI_divPos (memI_mul ha1_m hsq21_m) ha2_m hc1.1.2)
          (memI_divPos (memI_sq hy_m) (memI_mul ha2_m hx2_m) hc4.2))) hden_m hc4.1
      have hrhs_le := hrhs_m.le_hi
      rw [← add_assoc (((pairSab u - pairScd u) / 2) ^ 2)] at hrhs_le
      exact schurPairIneq_linear_rhs hsch
        ((valI_pos hc1.1.1).le.trans ha1_m.lo_le)
        (lt_of_lt_of_le (valI_pos hc1.1.2) ha2_m.lo_le)
        (schur_mul2_eq (pairRb u) (pairTau u) sig ▸
          div_pos (lt_of_lt_of_le (valI_pos hc2) hm11_35.lo_le) (by norm_num))
        (lt_of_lt_of_le (valI_pos hc3) hx2_m.lo_le)
        (lt_of_lt_of_le (valI_pos hc4.1) hden_m.lo_le) hrhs_le

/-! ### Soundness of box clamping (`clampBox`) -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem clampStep1_sound {b0 b1 : Cert.BoxI} (h1 : Cert.clampStep1 b0 = some b1)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b0) :
    MemBox u b1 := by
  simp only [Cert.clampStep1, bindInt_eq, imax_eq, imin_eq, Option.some.injEq] at h1
  subst h1
  rcases hm with ⟨ha, hb, hr, h_o1, h_o2, ht⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, heq02, heq13, heq03, heq12,
    _, h02_1, h13_0, _, h03_0, _, _, h12_1⟩ := admissiblePair_root_bounds hadm ho1 ho12
  set o20 := max b0.o20 b0.o10
  set o11 := min b0.o11 b0.o21
  set dlo := max 0 (o20 - o11)
  have ho20_le : valI o20 ≤ pairO2 u :=
    valI_max _ _ ▸ max_le h_o2.lo_le (h_o1.lo_le.trans ho12)
  have ho11_ge : pairO1 u ≤ valI o11 :=
    valI_min _ _ ▸ le_min h_o1.le_hi (ho12.trans h_o2.le_hi)
  have hdlo_le : valI dlo ≤ pairO2 u - pairO1 u := by
    rw [valI_max, valI_zero, valI_sub]
    exact max_le (by linarith) (by linarith)
  refine ⟨ha, hb, hr, ⟨h_o1.lo_le, ho11_ge⟩, ⟨ho20_le, h_o2.le_hi⟩, ?_, ?_⟩
  · simp only [valI_max, valI_add, valI_sub, valI_cminI, valI_certScale]
    exact max_le ht.lo_le (max_le (by linarith [hr.le_hi, h_o1.lo_le]) (by linarith [hr.lo_le]))
  · simp only [valI_min, valI_sub, valI_cminI, valI_certScale]
    exact le_min ht.le_hi (le_min (by linarith [hr.lo_le, h_o1.lo_le]) (by linarith [hr.le_hi]))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem clampStep2_sound {b1 : Cert.BoxI} {cs2 : Cert.ClampS2}
    (h2 : Cert.clampStep2 b1 = some cs2)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u) (hm1 : MemBox u b1) :
    MemBox u cs2.b ∧ cs2.srM = Cert.calcSchurRhsHi b1 (-1) ∧
    cs2.srP = Cert.calcSchurRhsHi b1 1 := by
  simp only [Cert.clampStep2, bindInt_eq, imin_eq, imax_eq, Option.some.injEq] at h2
  subst h2
  rcases hm1 with ⟨ha, hb, hr, ho1, ho2, ht⟩
  have hsp_le : (pairSab u + pairScd u) / 2 ≤ valI (Cert.cdiv (b1.a1 + b1.b1) 2) :=
    (show _ ≤ valI (b1.a1 + b1.b1) / (2 : Int) by
      rw [valI_add]
      cast_linarith [ha.le_hi, hb.le_hi]).trans (valI_le_cdiv _ 2 (by norm_num))
  have hr_le : 3 / 7 * pairRb u ≤ valI (Cert.cdiv (3 * b1.r1) 7) :=
    (show _ ≤ valI (3 * b1.r1) / (7 : Int) by
      rw [valI_int_mul]
      cast_linarith [hr.le_hi]).trans (valI_le_cdiv _ 7 (by norm_num))
  have htau_schur {sig : Int} (hsig : sig = 1 ∨ sig = -1)
      (hok : 0 ≤ Cert.calcSchurRhsHi b1 sig) :
      -(sig : ℝ) * pairTau u ≤ valI (Cert.cdiv (35 * (Cert.cdiv (b1.a1 + b1.b1) 2 +
        Cert.cdiv (3 * b1.r1) 7 - Cert.c2I + Cert.calcSchurRhsHi b1 sig)) 16) := by
    have hsch := calcSchurRhsHi_sound hadm ⟨ha, hb, hr, ho1, ho2, ht⟩ hsig hok
    refine (show _ ≤ valI (35 * (Cert.cdiv (b1.a1 + b1.b1) 2 +
        Cert.cdiv (3 * b1.r1) 7 - Cert.c2I + Cert.calcSchurRhsHi b1 sig)) / (16 : Int) by
      simp only [valI_int_mul, valI_add, valI_sub, valI_c2I]
      cast_linarith).trans (valI_le_cdiv _ 16 (by norm_num))
  refine ⟨⟨ha, hb, hr, ho1, ho2, ?_, ?_⟩, rfl, rfl⟩
  · dsimp only
    split_ifs with hp
    · rw [valI_max, valI_neg_int]
      exact max_le ht.lo_le (by cast_linarith [htau_schur (Or.inl rfl) ((ible_iff _ _).mp hp)])
    · exact ht.lo_le
  · dsimp only
    split_ifs with hm
    · rw [valI_min]
      exact le_min ht.le_hi (by cast_linarith [htau_schur (Or.inr rfl) ((ible_iff _ _).mp hm)])
    · exact ht.le_hi

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem clamp_tau_comb {u : Fin 4 → E} {b1 : Cert.BoxI}
    {sig sr pB gramC uqLo : Int}
    (hadm : IsAdmissiblePair u) (hm1 : MemBox u b1)
    (hsig : sig = 1 ∨ sig = -1) (hsr : sr = Cert.calcSchurRhsHi b1 sig) (hok : 0 ≤ sr)
    (habs : -(sig : ℝ) * pairK01 u ≤ (pairK00 u + pairK11 u) / 2)
    (hpB : (sig : ℝ) * (pairO1 u * pairO2 u * pairRb u / pairD u) ≤ valI pB)
    (hgramc_eq : valI gramC = 1 / 2 - valI uqLo)
    (huq_lo : valI uqLo ≤
      (pairO1 u ^ 2 * pairVx u / pairD u + pairO2 u ^ 2 * pairVy u / pairD u) / 2) :
    -(sig : ℝ) * pairTau u ≤
      valI (Cert.cdiv (35 * (Cert.cdiv (3 * b1.r1) 7 - Cert.c2I + sr)) 86) +
      valI (Cert.cdiv (35 * (gramC + pB)) 43) := by
  have hgram_id : (pairK00 u + pairK11 u) / 2 =
      1 / 2 - (pairSab u + pairScd u) / 4 -
        (pairO1 u ^ 2 * pairVx u / pairD u + pairO2 u ^ 2 * pairVy u / pairD u) / 2 := by
    dsimp only [pairK00, pairK11]
    ring
  have hr1_le : 3 / 7 * pairRb u ≤ valI (Cert.cdiv (3 * b1.r1) 7) :=
    (show _ ≤ valI (3 * b1.r1) / (7 : Int) by
      rw [valI_int_mul]
      cast_linarith only [hm1.rb.le_hi]).trans (valI_le_cdiv _ 7 (by norm_num))
  have hsch := calcSchurRhsHi_sound hadm hm1 hsig (hsr ▸ hok)
  have hcomb : -(sig : ℝ) * pairTau u ≤
      valI (35 * (Cert.cdiv (3 * b1.r1) 7 - Cert.c2I + sr)) / (86 : Int) +
      valI (35 * (gramC + pB)) / (43 : Int) := by
    simp only [valI_int_mul, valI_add, valI_sub, valI_c2I, hgramc_eq, hsr]
    dsimp only [pairK01] at habs
    cast_linarith only [hsch, hgram_id, habs, hpB, hr1_le, huq_lo]
  linarith only [hcomb,
    valI_le_cdiv (35 * (Cert.cdiv (3 * b1.r1) 7 - Cert.c2I + sr)) 86 (by norm_num),
    valI_le_cdiv (35 * (gramC + pB)) 43 (by norm_num)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem clampStep34_sound {b1 : Cert.BoxI} {cs2 : Cert.ClampS2} {cs3 : Cert.ClampS3}
    {b4 : Cert.BoxI}
    (hsrM : cs2.srM = Cert.calcSchurRhsHi b1 (-1))
    (hsrP : cs2.srP = Cert.calcSchurRhsHi b1 1)
    (h3 : Cert.clampStep3 cs2.b = some cs3) (h4 : Cert.clampStep4 b1 cs2 cs3 = some b4)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u) (hm1 : MemBox u b1) (hm2 : MemBox u cs2.b) :
    MemBox u b4 := by
  unfold Cert.clampStep3 at h3
  simp only [bindIval_eq] at h3
  split_ifs at h3 with hd_le
  rw [Bool.not_eq_true, ible_false_iff] at hd_le
  rcases hm2 with ⟨ha, hb, hr, ho1, ho2, ht⟩
  rcases cs3 with ⟨vxIv, vyIv, dIv, k00Iv, k11Iv⟩
  simp only [Option.some.injEq, Cert.ClampS3.mk.injEq] at h3
  rcases h3 with ⟨hvx_eq, hvy_eq, hdIv_eq, hk00_eq, hk11_eq⟩
  have hvx_m : MemI (pairVx u) vxIv := hvx_eq ▸ by memI_auto
  have hvy_m : MemI (pairVy u) vyIv := hvy_eq ▸ by memI_auto
  have hd_m : MemI (pairD u) dIv := hdIv_eq ▸ hvx_eq ▸ hvy_eq ▸ by memI_auto
  have hd_pos_i : 0 < dIv.lo := hdIv_eq ▸ hd_le
  have hD_pos : 0 < pairD u := lt_of_lt_of_le (valI_pos hd_pos_i) hd_m.lo_le
  have hk00_m : MemI (pairK00 u) k00Iv := hk00_eq ▸ hdIv_eq ▸ hvx_eq ▸ by memI_auto
  have hk11_m : MemI (pairK11 u) k11Iv := hk11_eq ▸ hdIv_eq ▸ hvy_eq ▸ by memI_auto
  obtain ⟨hK00_nn, hK11_nn, hK01_sq⟩ := pair_k00_k11_k01_psd hadm hD_pos
  have hK01_abs : |pairK01 u| ≤ (pairK00 u + pairK11 u) / 2 := by
    have hsq : (2 * pairK01 u) ^ 2 ≤ (pairK00 u + pairK11 u) ^ 2 := by
      nlinarith only [hK01_sq, sq_nonneg (pairK00 u - pairK11 u)]
    exact abs_le.mpr ⟨by nlinarith only [hsq, hK00_nn, hK11_nn],
      by nlinarith only [hsq, hK00_nn, hK11_nn]⟩
  unfold Cert.clampStep4 at h4
  dsimp only at h4
  split at h4
  · rename_i hneg_k
    rw [Bool.or_eq_true, iblt_iff, iblt_iff] at hneg_k
    rcases hneg_k with hk | hk
    · linarith only [hK00_nn, hk00_m.le_hi, valI_neg hk]
    · linarith only [hK11_nn, hk11_m.le_hi, valI_neg hk]
  · simp only [bindIval_eq, bindInt_eq, imin_eq, imax_eq, Option.some.injEq] at h4
    subst h4
    set sKK := Cert.cdiv (k00Iv.hi + k11Iv.hi) 2
    set prod := Cert.ivDivPos (Cert.ivMul
      (Cert.ivMul ⟨cs2.b.o10, cs2.b.o11⟩ ⟨cs2.b.o20, cs2.b.o21⟩) ⟨cs2.b.r0, cs2.b.r1⟩) dIv
    set uqIv := Cert.ivDivInt (Cert.ivAdd
      (Cert.ivDivPos (Cert.ivMul (Cert.ivSq ⟨cs2.b.o10, cs2.b.o11⟩) vxIv) dIv)
      (Cert.ivDivPos (Cert.ivMul (Cert.ivSq ⟨cs2.b.o20, cs2.b.o21⟩) vyIv) dIv)) 2
    set gramC := Cert.certScale / 2 - uqIv.lo
    have hprod_m : MemI (pairO1 u * pairO2 u * pairRb u / pairD u) prod := by memI_auto
    have huq_m : MemI ((pairO1 u ^ 2 * pairVx u / pairD u +
        pairO2 u ^ 2 * pairVy u / pairD u) / 2) uqIv := by memI_auto
    have hsKK_le : (pairK00 u + pairK11 u) / 2 ≤ valI sKK :=
      (show _ ≤ valI (k00Iv.hi + k11Iv.hi) / (2 : Int) by
        rw [valI_add]
        cast_linarith only [hk00_m.le_hi, hk11_m.le_hi]).trans (valI_le_cdiv _ 2 (by norm_num))
    have hgramc_eq : valI gramC = 1 / 2 - valI uqIv.lo := by
      dsimp only [gramC]
      unfold valI Cert.certScale
      push_cast
      ring
    refine ⟨ha, hb, hr, ho1, ho2, ?_, ?_⟩
    · dsimp only
      have ht0c_ok : valI (max cs2.b.t0 (-sKK - prod.hi)) ≤ pairTau u := by
        rw [valI_max, valI_sub, valI_neg_int]
        have habs := (abs_le.mp hK01_abs).1
        exact max_le ht.lo_le (by linarith only [habs, hsKK_le, hprod_m.le_hi])
      split_ifs with hp
      · rw [valI_max, valI_sub, valI_neg_int]
        have h := clamp_tau_comb hadm hm1 (Or.inl rfl) hsrP ((ible_iff _ _).mp hp)
          (by cast_linarith only [(abs_le.mp hK01_abs).1])
          (by cast_linarith only [hprod_m.le_hi]) hgramc_eq huq_m.lo_le
        exact max_le ht0c_ok (by cast_linarith only [h])
      · exact ht0c_ok
    · dsimp only
      have ht1c_ok : pairTau u ≤ valI (min cs2.b.t1 (sKK - prod.lo)) := by
        rw [valI_min, valI_sub]
        have habs := (abs_le.mp hK01_abs).2
        exact le_min ht.le_hi (by linarith only [habs, hsKK_le, hprod_m.lo_le])
      split_ifs with hm
      · rw [valI_min, valI_add]
        have h := clamp_tau_comb hadm hm1 (Or.inr rfl) hsrM ((ible_iff _ _).mp hm)
          (by cast_linarith only [(abs_le.mp hK01_abs).2])
          (by rw [valI_neg_int]; cast_linarith only [hprod_m.lo_le]) hgramc_eq huq_m.lo_le
        refine le_min ht1c_ok ?_
        rw [sub_eq_add_neg gramC prod.lo]
        cast_linarith only [h]
      · exact ht1c_ok

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem clampBox_sound {b0 b : Cert.BoxI} (hcl : Cert.clampBox b0 = some b)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b0) :
    MemBox u b := by
  unfold Cert.clampBox at hcl
  rw [evalBox_eq] at hcl
  dsimp only at hcl
  split at hcl
  · cases hcl
  rename_i b1 h1
  have hm1 := clampStep1_sound h1 hadm ho1 ho12 hm
  split_ifs at hcl with hemp
  · exact Option.some.inj hcl ▸ hm1
  · split at hcl
    · cases hcl
    rename_i cs2 h2
    obtain ⟨hm2, hsrM, hsrP⟩ := clampStep2_sound h2 hadm hm1
    split_ifs at hcl with htem
    · exact Option.some.inj hcl ▸ hm2
    · cases h3 : Cert.clampStep3 cs2.b with
      | none =>
        rw [h3] at hcl
        exact Option.some.inj hcl ▸ hm2
      | some cs3 =>
        rw [h3] at hcl
        exact clampStep34_sound hsrM hsrP h3 hcl hadm hm1 hm2

/-! ### Non-planar leaf verifiers: Schur, Gram PSD, and Sheppard/Hadamard -/

omit [BorelSpace E] in
theorem chkSchur_sound {b : Cert.BoxI} {sigPos : Bool}
    (hok : Cert.chkSchur b sigPos = true) : BoxValid (E := E) b := by
  intro u hadm _ _ hm
  exfalso
  simp only [Cert.chkSchur, bindIval_eq, Bool.and_eq_true, iblt_iff] at hok
  set sig : Int := if sigPos then 1 else -1
  have hsig : sig = 1 ∨ sig = -1 := by dsimp only [sig]; split_ifs <;> simp
  have ha1_nn : 0 ≤ 1322905 / 1000000 - pairSab u := by linarith only [pairSab_le_one hadm]
  have ha2_pos : 0 < 1322905 / 1000000 + pairSab u := by
    have := hadm.2.1; dsimp only [pairSab]; linarith only [this]
  obtain ⟨_, _, _, _, _, _, _, _, hx1_m, hx2_m, hy_m, _, hsch⟩ :=
    schurBoxData_of_memBox hadm hm hsig
  have hy_le {a b c d e f : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
      (a * b * c + d * e * f) ^ 2 ≤ (a * |b| * |c| + d * |e| * |f|) ^ 2 := by
    refine (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_add_le _ _).trans_eq ?_) 2)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hd]
  exact not_lt_of_ge ((((memI_mul hx1_m hx2_m).lo_le).trans hsch).trans
    ((hy_le ha2_pos.le ha1_nn).trans (memI_sq hy_m).le_hi)) (valI_lt hok.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem pair_gram_psd_bounds {u : Fin 4 → E} (hadm : IsAdmissiblePair u) :
    0 ≤ pairD u ∧
    pairO1 u ^ 2 * pairVx u ≤ (1 - pairSab u) / 2 * pairD u ∧
    pairO2 u ^ 2 * pairVy u ≤ (1 - pairScd u) / 2 * pairD u := by
  rcases hadm with ⟨hu, hab, hcd, _⟩
  let p_x := (1 / 2 : ℝ) • (u 0 + u 1)
  let p_y := (1 / 2 : ℝ) • (u 2 + u 3)
  let d_x := (1 / 2 : ℝ) • (u 0 - u 1)
  let d_y := (1 / 2 : ℝ) • (u 2 - u 3)
  have hpx : ‖p_x‖ ^ 2 = pairVx u := by
    simp only [p_x, pairVx, pairSab, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_add_sq_real, hu]; ring
  have hpy : ‖p_y‖ ^ 2 = pairVy u := by
    simp only [p_y, pairVy, pairScd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_add_sq_real, hu]; ring
  have hdx : ‖d_x‖ ^ 2 = (1 - pairSab u) / 2 := by
    simp only [d_x, pairSab, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_sub_sq_real, hu]; ring
  have hdy : ‖d_y‖ ^ 2 = (1 - pairScd u) / 2 := by
    simp only [d_y, pairScd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_sub_sq_real, hu]; ring
  have hpxy : ⟪p_x, p_y⟫ = pairRb u := by
    simp only [p_x, p_y, pairRb, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right]; ring
  have hpd_yx : ⟪p_y, d_x⟫ = pairO1 u := by
    simp only [p_y, d_x, pairO1, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_sub_right, real_inner_comm (u 2), real_inner_comm (u 3)]; ring
  have hpd_xy : ⟪p_x, d_y⟫ = pairO2 u := by
    simp only [p_x, d_y, pairO2, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_sub_right]; ring
  have horth {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      ⟪(1 / 2 : ℝ) • (a + b), (1 / 2 : ℝ) • (a - b)⟫ = 0 := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      real_inner_self_eq_norm_sq, ha, hb, real_inner_comm b a]; ring
  have hD_nn : 0 ≤ pairD u := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p_x p_y) 2
    rw [sq_abs, mul_pow, hpx, hpy, hpxy] at hsq
    linarith
  have hproj {a b d : E} (ha : 0 < ‖a‖ ^ 2) (had : ⟪a, d⟫ = 0) :
      ⟪b, d⟫ ^ 2 * ‖a‖ ^ 2 ≤ ‖d‖ ^ 2 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) := by
    let q := (‖a‖ ^ 2) • b - ⟪a, b⟫ • a
    have hq_sq : ‖q‖ ^ 2 = ‖a‖ ^ 2 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) := by
      simp only [q, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm b a]; ring
    have hq_in : ⟪q, d⟫ = ‖a‖ ^ 2 * ⟪b, d⟫ := by
      simp only [q, inner_sub_left, real_inner_smul_left, had]; ring
    have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm q d) 2
    rw [sq_abs, mul_pow, hq_in, hq_sq] at hcs
    exact le_of_mul_le_mul_left (by linarith) ha
  have ho1_le := hproj (a := p_x) (b := p_y) (d := d_x)
    (by rw [hpx]; dsimp only [pairVx, pairSab]; linarith) (horth (hu 0) (hu 1))
  have ho2_le := hproj (a := p_y) (b := p_x) (d := d_y)
    (by rw [hpy]; dsimp only [pairVy, pairScd]; linarith) (horth (hu 2) (hu 3))
  rw [hpx, hpy, hdx, hpxy, hpd_yx] at ho1_le
  rw [hpx, hpy, hdy, real_inner_comm p_x p_y, hpxy, hpd_xy] at ho2_le
  exact ⟨hD_nn, ho1_le, by simpa only [mul_comm (pairVy u) (pairVx u)] using ho2_le⟩

omit [BorelSpace E] in
theorem chkGram_sound {b : Cert.BoxI} (hok : Cert.chkGram b = true) :
    BoxValid (E := E) b := by
  intro u hadm _ _ hm
  exfalso
  rcases hm with ⟨ha, hcd, hr, h_o1, h_o2, ht⟩
  obtain ⟨hD_nn, ho1_le, ho2_le⟩ := pair_gram_psd_bounds hadm
  dsimp only [pairD, pairVx, pairVy] at hD_nn ho1_le ho2_le
  have hvx_m := memI_div_ofNat 2 (memI_add memI_one ha)
  have hvy_m := memI_div_ofNat 2 (memI_add memI_one hcd)
  have hd_m := memI_sub (memI_mul hvx_m hvy_m) (memI_sq hr)
  have hh1a_m := memI_div_ofNat 2 (memI_sub memI_one ha)
  have hh1b_m := memI_div_ofNat 2 (memI_sub memI_one hcd)
  unfold Cert.chkGram at hok
  simp only [bindIval_eq] at hok
  split_ifs at hok with c1 c2 c3 c4 c5
  · linarith [hD_nn, hd_m.le_hi, valI_neg ((iblt_iff _ _).mp c1)]
  · linarith [ho1_le, (memI_mul hh1a_m hd_m).le_hi, (memI_mul (memI_sq h_o1) hvx_m).lo_le,
      valI_lt ((iblt_iff _ _).mp c2)]
  · linarith [ho2_le, (memI_mul hh1b_m hd_m).le_hi, (memI_mul (memI_sq h_o2) hvy_m).lo_le,
      valI_lt ((iblt_iff _ _).mp c3)]
  · rw [iblt_iff] at c4
    obtain ⟨hK00_nn, hK11_nn, _⟩ :=
      pair_k00_k11_k01_psd hadm (lt_of_lt_of_le (valI_pos c4) hd_m.lo_le)
    dsimp only [pairK00, pairK11, pairD, pairVx, pairVy] at hK00_nn hK11_nn
    have hk00_m := memI_sub hh1a_m (memI_divPos (memI_mul (memI_sq h_o1) hvx_m) hd_m c4)
    have hk11_m := memI_sub hh1b_m (memI_divPos (memI_mul (memI_sq h_o2) hvy_m) hd_m c4)
    rw [Bool.or_eq_true, iblt_iff, iblt_iff] at c5
    rcases c5 with c5 | c5
    · linarith [hK00_nn, hk00_m.le_hi, valI_neg c5]
    · linarith [hK11_nn, hk11_m.le_hi, valI_neg c5]
  · rw [iblt_iff] at c4 hok
    obtain ⟨hK00_nn, hK11_nn, hK01_sq⟩ :=
      pair_k00_k11_k01_psd hadm (lt_of_lt_of_le (valI_pos c4) hd_m.lo_le)
    dsimp only [pairK00, pairK11, pairK01, pairD, pairVx, pairVy] at hK00_nn hK11_nn hK01_sq
    have hk00_m := memI_sub hh1a_m (memI_divPos (memI_mul (memI_sq h_o1) hvx_m) hd_m c4)
    have hk11_m := memI_sub hh1b_m (memI_divPos (memI_mul (memI_sq h_o2) hvy_m) hd_m c4)
    have hk01_m := memI_add ht (memI_divPos (memI_mul (memI_mul h_o1 h_o2) hr) hd_m c4)
    have hprod_m := memI_mul (memI_imax_zero_of_nonneg hK00_nn hk00_m)
      (memI_imax_zero_of_nonneg hK11_nn hk11_m)
    exact not_lt_of_ge (((memI_sq hk01_m).lo_le.trans hK01_sq).trans hprod_m.le_hi) (valI_lt hok)

/-- Clamped integer lower bound on `⟪u 0, u 2⟫` for box `b`. -/
abbrev crossS0 (b : Cert.BoxI) : Int :=
  Cert.imin Cert.certScale (Cert.imax Cert.cminI (b.r0 + b.o10 + b.o20 + b.t0))

/-- Clamped integer lower bound on `⟪u 1, u 3⟫` for box `b`. -/
abbrev crossS1 (b : Cert.BoxI) : Int :=
  Cert.imin Cert.certScale (Cert.imax Cert.cminI (b.r0 - b.o11 - b.o21 + b.t0))

/-- Clamped integer lower bound on `⟪u 0, u 3⟫` for box `b`. -/
abbrev crossS2 (b : Cert.BoxI) : Int :=
  Cert.imin Cert.certScale (Cert.imax Cert.cminI (b.r0 - (b.o21 - b.o10) - b.t1))

/-- Clamped integer lower bound on `⟪u 1, u 2⟫` for box `b`. -/
abbrev crossS3 (b : Cert.BoxI) : Int :=
  Cert.imin Cert.certScale (Cert.imax Cert.cminI (b.r0 + Cert.imax 0 (b.o20 - b.o11) - b.t1))

/-- Lower and upper bounds on the four cross inner products of `u` inside box `b`. -/
structure CrossBounds (u : Fin 4 → E) (b : Cert.BoxI) : Prop where
  /-- Lower bound `valI (crossS0 b) ≤ ⟪u 0, u 2⟫`. -/
  s0_le : valI (crossS0 b) ≤ ⟪u 0, u 2⟫
  /-- Upper bound `⟪u 0, u 2⟫ ≤ 1`. -/
  u02_le_one : ⟪u 0, u 2⟫ ≤ 1
  /-- Lower bound `valI (crossS1 b) ≤ ⟪u 1, u 3⟫`. -/
  s1_le : valI (crossS1 b) ≤ ⟪u 1, u 3⟫
  /-- Upper bound `⟪u 1, u 3⟫ ≤ 1`. -/
  u13_le_one : ⟪u 1, u 3⟫ ≤ 1
  /-- Lower bound `valI (crossS2 b) ≤ ⟪u 0, u 3⟫`. -/
  s2_le : valI (crossS2 b) ≤ ⟪u 0, u 3⟫
  /-- Upper bound `⟪u 0, u 3⟫ ≤ 1`. -/
  u03_le_one : ⟪u 0, u 3⟫ ≤ 1
  /-- Lower bound `valI (crossS3 b) ≤ ⟪u 1, u 2⟫`. -/
  s3_le : valI (crossS3 b) ≤ ⟪u 1, u 2⟫
  /-- Upper bound `⟪u 1, u 2⟫ ≤ 1`. -/
  u12_le_one : ⟪u 1, u 2⟫ ≤ 1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem crossBounds_of_memBox {u : Fin 4 → E} {b : Cert.BoxI}
    (hadm : IsAdmissiblePair u) (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u)
    (hm : MemBox u b) :
    CrossBounds u b := by
  rcases hm with ⟨_, _, hr, h_o1, h_o2, ht⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, heq02, heq13, heq03, heq12,
    h02_0, h02_1, h13_0, h13_1, h03_0, h03_1, h12_0, h12_1⟩ :=
    admissiblePair_root_bounds hadm ho1 ho12
  have hdlo_le : valI (Cert.imax 0 (b.o20 - b.o11)) ≤ pairO2 u - pairO1 u := by
    rw [valI_imax, valI_zero, valI_sub]
    exact max_le (by linarith) (by linarith [h_o1.le_hi, h_o2.lo_le])
  have clamp_le {x : ℝ} {raw : Int} (hlo1 : 79998000 / 100000000 ≤ x) (hlo2 : valI raw ≤ x) :
      valI (Cert.imin Cert.certScale (Cert.imax Cert.cminI raw)) ≤ x :=
    imin_eq .. ▸ (valI_mono (min_le_right _ _)).trans (valI_imax .. ▸ valI_cminI ▸ max_le hlo1 hlo2)
  refine ⟨clamp_le h02_0 ?_, h02_1, clamp_le h13_0 ?_, h13_1,
    clamp_le h03_0 ?_, h03_1, clamp_le h12_0 ?_, h12_1⟩
  all_goals simp only [valI_add, valI_sub]
  all_goals linarith [hr.lo_le, h_o1.lo_le, h_o1.le_hi, h_o2.lo_le, h_o2.le_hi, ht.lo_le, ht.le_hi]

theorem chkShep_sound {b : Cert.BoxI} {mode ia ib ic0 ic1 ic2 ic3 : Nat}
    (hok : Cert.chkShep b mode ia ib ic0 ic1 ic2 ic3 = true) :
    BoxValid (E := E) b := by
  intro u hadm ho1 ho12 hm
  unfold Cert.chkShep at hok
  obtain ⟨qa, qb, qc0, qc1, qc2, qc3, hqa, hqb, hqc0, hqc1, hqc2, hqc3, hok⟩ :=
    match_quad6 (by decide : (true : Bool) ≠ false) ia ib ic0 ic1 ic2 ic3 _ hok
  split at hok
  · cases hok
  rename_i sp hsp
  simp only [bindInt_eq] at hok
  unfold Cert.shepPre at hsp
  simp only [bindIval_eq, bindInt_eq] at hsp
  split_ifs at hsp with g1 g2 g3
  injection hsp with hsp_eq
  subst hsp_eq
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, iblt_false_iff] at g1 g2 g3
  have hcb := crossBounds_of_memBox hadm ho1 ho12 hm
  have endBnd {q : Cert.QuadI} {r : ℝ}
      (table : valI q.rmin ≤ r → r ≤ 1 → 0 ≤ (q.c2 : ℝ) ∧ arccos r ≤ quadEval q r)
      (s_lo : Int) (hr_min : q.rmin ≤ s_lo)
      (hsl : 0 ≤ (Cert.ivQslope q (Cert.ivConst s_lo)).lo)
      (hlo : valI s_lo ≤ r) (hhi : r ≤ 1) :
      arccos r ≤ valI (Cert.ivQeval q (Cert.ivConst s_lo)).hi := by
    obtain ⟨hc2, harc⟩ := table ((valI_mono hr_min).trans hlo) hhi
    exact (harc.trans (quadEval_anti_on hc2
      ((valI_nonneg hsl).trans (memI_qslope q (memI_const s_lo)).lo_le) hlo)).trans
      (memI_qeval q (memI_const s_lo)).le_hi
  rcases g3 with ⟨⟨⟨⟨⟨⟨⟨gc0_r, gc0_s⟩, gc1_r⟩, gc1_s⟩, gc2_r⟩, gc2_s⟩, gc3_r⟩, gc3_s⟩
  have hva := endBnd (arccos_le_starQI hqa) b.a0 g1.1 g2.1 hm.sab.lo_le (pairSab_le_one hadm)
  have hvb := endBnd (arccos_le_starQI hqb) b.b0 g1.2 g2.2 hm.scd.lo_le (pairScd_le_one hadm)
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ :=
    pairCost_zero_le_shep_mode hadm.1 hva hvb
      (endBnd (arccos_le_crossQI hqc0) _ gc0_r gc0_s hcb.s0_le hcb.u02_le_one)
      (endBnd (arccos_le_crossQI hqc1) _ gc1_r gc1_s hcb.s1_le hcb.u13_le_one)
      (endBnd (arccos_le_crossQI hqc2) _ gc2_r gc2_s hcb.s2_le hcb.u03_le_one)
      (endBnd (arccos_le_crossQI hqc3) _ gc3_r gc3_s hcb.s3_le hcb.u12_le_one)
  have finish_lhs {lhs : Int} (hpc : pairCost u 0 ≤ valI lhs / (4 * π))
      (htgt : Cert.ible (Cert.ivDivPos (Cert.ivConst lhs) Cert.ivFourPi).hi Cert.targetI = true) :
      pairCost u 0 ≤ 27735 / 100000 :=
    (hpc.trans (by memI_auto : MemI (valI lhs / (4 * π)) _).le_hi).trans
      ((valI_mono ((ible_iff _ _).mp htgt)).trans_eq valI_targetI)
  have finish_mode {lhs : Int} {r : ℝ} (hm_bound : pairCost u 0 ≤ r / (4 * π))
      (htgt : Cert.ible (Cert.ivDivPos (Cert.ivConst lhs) Cert.ivFourPi).hi Cert.targetI = true)
      (heq : r = valI lhs := by simp only [valI_add, valI_int_mul, Int.cast_ofNat]) :
      pairCost u 0 ≤ 27735 / 100000 :=
    finish_lhs (heq ▸ hm_bound) htgt
  match mode with
  | 0 =>
    dsimp only at hok
    split_ifs at hok with hm0
    simp only [bindIval_eq] at hok
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, iblt_false_iff] at hm0
    obtain ⟨hm0_0, hm0_1, hm0_2, hm0_3⟩ := imin4_le _ _ _ _
    have cq {r : ℝ} {s : Int} (hs : qc0.rmin ≤ s) (hlo : valI s ≤ r) (hhi : r ≤ 1) :=
      arccos_le_crossQI hqc0 ((valI_mono hs).trans hlo) hhi
    have aq0 := cq (hm0.1.1.trans hm0_0) hcb.s0_le hcb.u02_le_one
    have hhad := pairCost_zero_le_hadamard hadm.1 hva hvb qc0 aq0.2
      (cq (hm0.1.1.trans hm0_1) hcb.s1_le hcb.u13_le_one).2
      (cq (hm0.1.1.trans hm0_2) hcb.s2_le hcb.u03_le_one).2
      (cq (hm0.1.1.trans hm0_3) hcb.s3_le hcb.u12_le_one).2
    have hqe_le := quadEval_anti_on aq0.1
      ((valI_nonneg hm0.2).trans (memI_qslope qc0 (memI_const b.r0)).lo_le) hm.rb.lo_le
    refine finish_lhs (hhad.trans (div_le_div_of_nonneg_right ?_
      (mul_nonneg zero_le_four pi_pos.le))) hok
    simp only [valI_add, valI_int_mul]
    have h4_le : 4 * (quadEval qc0 (pairRb u) -
        valI qc0.c2 * ((pairO1 u ^ 2 + pairO2 u ^ 2) + pairTau u ^ 2)) ≤
        4 * (quadEval qc0 (valI b.r0) -
          valI qc0.c2 * ((pairO1 u ^ 2 + pairO2 u ^ 2) + pairTau u ^ 2)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hqe_le _) (by norm_num)
    exact add_le_add le_rfl (h4_le.trans (by memI_auto [hm.o1, hm.o2, hm.tau] : MemI _ _).le_hi)
  | 1 => exact finish_mode m1 hok
  | 2 => exact finish_mode m2 hok
  | 3 => exact finish_mode m3 hok
  | 4 => exact finish_mode m4 hok
  | 5 => exact finish_mode m5 hok
  | 6 => exact finish_mode m6 hok
  | 7 => exact finish_mode m7 hok
  | 8 => exact finish_mode m8 hok
  | 9 => exact finish_mode m9 hok
  | 10 => exact finish_mode m10 hok
  | 11 => exact finish_mode m11 hok
  | n + 12 => cases hok

end Space

end Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant
