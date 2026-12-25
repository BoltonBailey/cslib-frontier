/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.EdgeScores
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Matching
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Tactic.FinsetCard

/-!
# Raw-sum edge vectors and local Gram-matrix profiles

For a finite loopless cubic multigraph `G` (parallel edges allowed), fix the rational decay rate
`rawRatio = 7071 / 10000` (`2 * rawRatio ^ 2 = 49999041 / 50000000 < 1`) and define the
*raw-sum* edge vector

`rawEdgeVector G q R e = ‖kernelRow H q R (G.src e) + kernelRow H q R (G.tgt e)‖⁻¹ •`
`  (kernelRow H q R (G.src e) + kernelRow H q R (G.tgt e))`

where `H = G.toSimpleGraph`. Normalizing *after* summing the unnormalized vertex kernel rows keeps
coordinate ratios invariant on non-vertex-transitive graphs.

At every interior coordinate `z` (`H.edist u z ≤ R - 2`), the triangle inequality along the edges
of a `3`-edge star around `v` or the `5` edges of an `H`-configuration around a matched edge
`e = (u, v)` restricts the relative distances to `{-1, 0, 1}`, yielding `3 ^ 3 = 27` star profiles
and `3 ^ 5 = 243` matched-pair profiles in exact integer arithmetic. Outside `H.edist u z ≤ R - 2`,
the support lies in at most four spheres `H.edist u z ∈ {R - 1, R, R + 1, R + 2}` of total `ℓ²`
weight `O((2 * rawRatio ^ 2) ^ R) → 0`. Choosing a single universal radius `R` absorbs this
truncation error into the strict rational slack of `7071 / 10000`, producing clean `R`-independent
polynomial Gram-matrix bounds (`IsAdmissibleStar`, `IsAdmissiblePair`) after eliminating vertex
norms via `3 × 3` and `2 × 2` completions of squares.

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.rawRatio`: rational decay ratio `7071 / 10000`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.rawSum`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.rawEdgeVector`: unnormalized sum of endpoint kernel
  rows and its unit vector.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.IsAdmissibleStar`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.IsAdmissiblePair`: Gram-matrix constraints satisfied
  by the three incident edge vectors of a vertex and the four outer edge vectors of an edge.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.norm_rawEdgeVector`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.rawEdgeVector_apply_eq_zero`: unit norm and
  `R + 1`-locality of `rawEdgeVector`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.exists_radius_admissible`: existence of a universal
  radius `R` at which every finite loopless cubic multigraph satisfies `IsAdmissibleStar` at every
  vertex and `IsAdmissiblePair` at every edge.
-/

public section

open Filter Finset Real Set
open scoped RealInnerProductSpace Topology

open SimpleGraph (closedBall)

namespace Cslib.Circuits.Frontier.Gaussian.PairBound

/-! ### Raw-sum edge vectors -/

/-- Rational kernel decay ratio `7071 / 10000` (`≈ 1 / √2`, with `2 * rawRatio ^ 2 < 1`). -/
@[expose] noncomputable def rawRatio : ℝ := 7071 / 10000

theorem rawRatio_pos : 0 < rawRatio := by norm_num [rawRatio]

private theorem profileScale_pos (d : ℕ) :
    0 < (7071 : ℝ) ^ 2 * (10000 : ℝ) ^ 2 / rawRatio ^ d :=
  div_pos (by norm_num) (pow_pos rawRatio_pos _)

/-- Unnormalized sum of the kernel rows of the two endpoints of `e` in `G.toSimpleGraph`. -/
noncomputable def rawSum {V E : Type*} (G : Multigraph V E) (q : ℝ) (R : ℕ) (e : E) :
    EuclideanSpace ℝ V :=
  kernelRow G.toSimpleGraph q R (G.src e) + kernelRow G.toSimpleGraph q R (G.tgt e)

/-- Unit vector in the direction of `rawSum G q R e`. -/
noncomputable def rawEdgeVector {V E : Type*} [Fintype V] (G : Multigraph V E) (q : ℝ) (R : ℕ)
    (e : E) : EuclideanSpace ℝ V :=
  ‖rawSum G q R e‖⁻¹ • rawSum G q R e

section RawBasic

variable {V E : Type*} [Fintype V] {G : Multigraph V E}

omit [Fintype V] in
private theorem rawSum_nonneg {q : ℝ} (hq : 0 ≤ q) (R : ℕ) (e : E) (z : V) :
    0 ≤ rawSum G q R e z :=
  add_nonneg (kernelRow_nonneg hq R _ z) (kernelRow_nonneg hq R _ z)

private theorem one_le_norm_rawSum {q : ℝ} (hq : 0 ≤ q) (R : ℕ) (e : E) :
    1 ≤ ‖rawSum G q R e‖ := by
  have h1 : 1 ≤ rawSum G q R e (G.src e) := by
    rw [rawSum, PiLp.add_apply, kernelRow_self]
    linarith [kernelRow_nonneg (G := G.toSimpleGraph) hq R (G.tgt e) (G.src e)]
  have hsq : rawSum G q R e (G.src e) ^ 2 ≤ ‖rawSum G q R e‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq (rawSum G q R e)).symm ▸
      single_le_sum (f := fun z => rawSum G q R e z ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  nlinarith [norm_nonneg (rawSum G q R e)]

/-- **Unit norm.** For every `q ≥ 0` and every `R : ℕ`, `rawEdgeVector G q R e` is a unit vector. -/
theorem norm_rawEdgeVector {q : ℝ} (hq : 0 ≤ q) (R : ℕ) (e : E) :
    ‖rawEdgeVector G q R e‖ = 1 := by
  have h := one_le_norm_rawSum (G := G) hq R e
  rw [rawEdgeVector, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

/-- **Locality.** At an incident vertex `v` of `e`, `rawEdgeVector G q R e` vanishes outside the
closed ball of radius `R + 1` around `v`. -/
theorem rawEdgeVector_apply_eq_zero {q : ℝ} {R : ℕ} {v : V} {e : E} (he : e ∈ G.incidenceSet v)
    {z : V} (hz : z ∉ closedBall G.toSimpleGraph v (R + 1)) :
    rawEdgeVector G q R e z = 0 := by
  have hend (w : V) (hw : e ∈ G.incidenceSet w) : kernelRow G.toSimpleGraph q R w z = 0 := by
    rw [kernelRow_apply, ite_eq_right_iff]
    exact fun hle => (hz (closedBall_subset_of_mem_incidenceSet he hw R hle)).elim
  simp [rawEdgeVector, rawSum, hend _ (.inl rfl), hend _ (.inr rfl)]

end RawBasic

/-! ### Admissible star and matched-pair Gram conditions -/

section Conditions

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Gram-matrix constraints satisfied by the three `rawEdgeVector`s at a degree-`3` vertex. -/
@[expose] def IsAdmissibleStar (u : Fin 3 → F) : Prop :=
  (∀ i, ‖u i‖ = 1) ∧
  (9428 / 10000 : ℝ) ≤ ⟪u 0, u 1⟫ ∧
  (9428 / 10000 : ℝ) ≤ ⟪u 0, u 2⟫ ∧
  (9428 / 10000 : ℝ) ≤ ⟪u 1, u 2⟫ ∧
  4 * (9571 / 10000 : ℝ) ^ 3 -
      (9571 / 10000) * (⟪u 0, u 1⟫ ^ 2 + ⟪u 0, u 2⟫ ^ 2 + ⟪u 1, u 2⟫ ^ 2) -
      ⟪u 0, u 1⟫ * ⟪u 0, u 2⟫ * ⟪u 1, u 2⟫ ≤ 0

/-- Polynomial `2 × 2` Schur determinant inequality for a sign `σ ∈ {+1, -1}` at
`(α, β, c₂) = (3 / 14, 8 / 35, 1322905 / 1000000)`. -/
@[expose] def schurPairIneq (sab scd sac sbd sad sbc σ : ℝ) : Prop :=
  let c2 : ℝ := 1322905 / 1000000
  let a : ℝ := 3 / 14
  let b : ℝ := 8 / 35
  let rbar := (sac + sbd + sad + sbc) / 4
  let o1 := (sac - sbd + sad - sbc) / 4
  let o2 := (sac - sbd - sad + sbc) / 4
  let tau0 := (sac + sbd - sad - sbc) / 4
  let A1 := c2 - sab
  let A2 := c2 + sab
  let D1 := c2 - scd
  let D2 := c2 + scd
  let M11 := 2 * (a * rbar + σ * b * tau0)
  let M12 := 2 * (a * o2 + σ * b * o1)
  let M21 := 2 * (a * o1 + σ * b * o2)
  let M22 := 2 * (a * tau0 + σ * b * rbar)
  (A2 * (A1 * D1 - M11 ^ 2) - A1 * M21 ^ 2) * (A2 * (A1 * D2 - M12 ^ 2) - A1 * M22 ^ 2) ≤
    (A2 * M11 * M12 + A1 * M21 * M22) ^ 2

/-- Gram-matrix constraints satisfied by the four outer `rawEdgeVector`s `0, 1` (at `src e`) and
`2, 3` (at `tgt e`) of an edge `e` in a loopless cubic multigraph. -/
@[expose] def IsAdmissiblePair (u : Fin 4 → F) : Prop :=
  (∀ i, ‖u i‖ = 1) ∧
  (9428 / 10000 : ℝ) ≤ ⟪u 0, u 1⟫ ∧
  (9428 / 10000 : ℝ) ≤ ⟪u 2, u 3⟫ ∧
  (79998 / 100000 : ℝ) ≤ ⟪u 0, u 2⟫ ∧
  (79998 / 100000 : ℝ) ≤ ⟪u 0, u 3⟫ ∧
  (79998 / 100000 : ℝ) ≤ ⟪u 1, u 2⟫ ∧
  (79998 / 100000 : ℝ) ≤ ⟪u 1, u 3⟫ ∧
  schurPairIneq ⟪u 0, u 1⟫ ⟪u 2, u 3⟫ ⟪u 0, u 2⟫ ⟪u 1, u 3⟫ ⟪u 0, u 3⟫ ⟪u 1, u 2⟫ 1 ∧
  schurPairIneq ⟪u 0, u 1⟫ ⟪u 2, u 3⟫ ⟪u 0, u 2⟫ ⟪u 1, u 3⟫ ⟪u 0, u 3⟫ ⟪u 1, u 2⟫ (-1) ∧
  schurPairIneq ⟪u 2, u 3⟫ ⟪u 0, u 1⟫ ⟪u 0, u 2⟫ ⟪u 1, u 3⟫ ⟪u 1, u 2⟫ ⟪u 0, u 3⟫ 1 ∧
  schurPairIneq ⟪u 2, u 3⟫ ⟪u 0, u 1⟫ ⟪u 0, u 2⟫ ⟪u 1, u 3⟫ ⟪u 1, u 2⟫ ⟪u 0, u 3⟫ (-1)

end Conditions

/-! ### Exact integer profile tables (`27` star profiles and `243` `H`-profiles) -/

/-- Cleared integer powers `7071 ^ 2 * 10000 ^ 2 * (7071 / 10000) ^ (k - 2)` for `k ∈ {0..4}`
corresponding to exponent `d = k - 2 ∈ {-2, -1, 0, 1, 2}`. -/
private def pkInt : Fin 5 → ℤ
  | 0 => 10000000000000000
  | 1 => 7071000000000000
  | 2 => 4999904100000000
  | 3 => 3535432189110000
  | 4 => 2499904100919681

private theorem pkInt_cast (k : Fin 5) :
    (pkInt k : ℝ) = (7071 : ℝ) ^ 2 * (10000 : ℝ) ^ 2 * rawRatio ^ ((k : ℤ) - 2) := by
  fin_cases k <;> norm_num [pkInt, rawRatio, zpow_neg, zpow_ofNat]

private def starEntry (d : Fin 3) : ℤ :=
  pkInt 2 + pkInt ⟨(d : ℕ) + 1, by omega⟩

private theorem star27_int :
    ∀ d1 d2 d3 : Fin 3,
      957104 * (starEntry d1 ^ 2 + starEntry d2 ^ 2 + starEntry d3 ^ 2) ≤
        1000000 * (starEntry d1 * starEntry d2 + starEntry d1 * starEntry d3 +
          starEntry d2 * starEntry d3) := by
  decide

private theorem samePair9_int :
    ∀ d1 d2 : Fin 3,
      942806 * (starEntry d1 ^ 2 + starEntry d2 ^ 2) ≤
        2000000 * (starEntry d1 * starEntry d2) := by
  decide

private def shiftEntry (dv d : Fin 3) : ℤ :=
  pkInt ⟨(dv : ℕ) + 1, by omega⟩ + pkInt ⟨(dv : ℕ) + (d : ℕ), by omega⟩

private theorem crossPair27_int :
    ∀ dv d1 d3 : Fin 3,
      799990 * (starEntry d1 ^ 2 + shiftEntry dv d3 ^ 2) ≤
        2000000 * (starEntry d1 * shiftEntry dv d3) := by
  decide

private theorem h243_int : ∀ dv d1 d2 d3 d4 : Fin 3,
    let a := starEntry d1
    let b := starEntry d2
    let c := shiftEntry dv d3
    let d := shiftEntry dv d4
    70 * 1322909 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ≤
      2000000 * (70 * (a * b + c * d) + 15 * (a + b) * (c + d) - 16 * |(a - b) * (c - d)|) := by
  decide

/-! ### Pointwise interior coordinate identities at `q = rawRatio` -/

private def diffToFin3 (a b : ℕ) : Fin 3 :=
  if b + 1 = a then 0 else if b = a then 1 else 2

private theorem diffToFin3_sub {a b : ℕ} (h : b ≤ a + 1 ∧ a ≤ b + 1) :
    ((diffToFin3 a b : ℕ) : ℤ) - 1 = (b : ℤ) - a := by
  unfold diffToFin3
  split_ifs <;> simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] <;> omega

private theorem pkInt_cast_sub {du dw : ℕ} (k : Fin 5) (hk : (k : ℤ) - 2 = (dw : ℤ) - du) :
    (pkInt k : ℝ) = (7071 : ℝ) ^ 2 * (10000 : ℝ) ^ 2 * rawRatio ^ dw / rawRatio ^ du := by
  have hr := rawRatio_pos
  rw [pkInt_cast k, hk, zpow_sub₀ hr.ne', zpow_natCast, zpow_natCast]
  ring

private theorem pkInt_step {du dw : ℕ} (h : dw ≤ du + 1 ∧ du ≤ dw + 1) :
    (pkInt ⟨(diffToFin3 du dw : ℕ) + 1, by omega⟩ : ℝ) =
      (7071 : ℝ) ^ 2 * (10000 : ℝ) ^ 2 * rawRatio ^ dw / rawRatio ^ du :=
  pkInt_cast_sub _ (by
    have := diffToFin3_sub h
    dsimp only
    omega)

private theorem pkInt_two_step {du dv dw : ℕ}
    (huv : dv ≤ du + 1 ∧ du ≤ dv + 1) (hvw : dw ≤ dv + 1 ∧ dv ≤ dw + 1) :
    (pkInt ⟨(diffToFin3 du dv : ℕ) + (diffToFin3 dv dw : ℕ), by omega⟩ : ℝ) =
      (7071 : ℝ) ^ 2 * (10000 : ℝ) ^ 2 * rawRatio ^ dw / rawRatio ^ du :=
  pkInt_cast_sub _ (by
    have := diffToFin3_sub huv
    have := diffToFin3_sub hvw
    dsimp only
    omega)

private theorem starEntry_eq {du dw : ℕ} (h : dw ≤ du + 1 ∧ du ≤ dw + 1) :
    (starEntry (diffToFin3 du dw) : ℝ) =
      ((7071 : ℝ) ^ 2 * (10000 : ℝ) ^ 2 / rawRatio ^ du) * (rawRatio ^ du + rawRatio ^ dw) := by
  have hr := rawRatio_pos
  rw [starEntry, Int.cast_add, pkInt_cast 2, show ((2 : Fin 5) : ℤ) - 2 = 0 by decide, zpow_zero,
    mul_one, pkInt_step h]
  field_simp

private theorem shiftEntry_eq {du dv dw : ℕ}
    (huv : dv ≤ du + 1 ∧ du ≤ dv + 1) (hvw : dw ≤ dv + 1 ∧ dv ≤ dw + 1) :
    (shiftEntry (diffToFin3 du dv) (diffToFin3 dv dw) : ℝ) =
      ((7071 : ℝ) ^ 2 * (10000 : ℝ) ^ 2 / rawRatio ^ du) * (rawRatio ^ dv + rawRatio ^ dw) := by
  have hr := rawRatio_pos
  rw [shiftEntry, Int.cast_add, pkInt_step huv, pkInt_two_step huv hvw]
  field_simp

/-! ### Norm elimination by completing squares (`3 × 3` star and `2 × 2` pair) -/

private theorem star_cubic_of_quad {r1 r2 r3 s1 s2 s3 : ℝ}
    (hr1_lo : 0 ≤ r1) (hr1_hi : r1 ≤ 1) (hs3 : 0 < s3)
    (hq : (9571 / 10000 : ℝ) * (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) ≤
      r1 * s1 * s2 + r2 * s1 * s3 + r3 * s2 * s3) :
    4 * (9571 / 10000 : ℝ) ^ 3 - (9571 / 10000) * (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) -
      r1 * r2 * r3 ≤ 0 := by
  set a : ℝ := 2 * (9571 / 10000)
  have ha2 : 0 < a ^ 2 - r1 ^ 2 := by
    nlinarith only [hr1_lo, hr1_hi, show (1 : ℝ) < a by norm_num [a]]
  have hdiv := nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_left
    (show a * (a ^ 3 - a * (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) - 2 * r1 * r2 * r3) * s3 ^ 2 ≤ 0 by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num [a] : 0 ≤ a) ha2.le)
          (show a * (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) - 2 * (r1 * s1 * s2 + r2 * s1 * s3 + r3 * s2 * s3) ≤
            0 by
              dsimp only [a]
              linarith only [hq]),
        mul_nonneg ha2.le (sq_nonneg (a * s1 - r1 * s2 - r2 * s3)),
        sq_nonneg ((a ^ 2 - r1 ^ 2) * s2 - (r1 * r2 + a * r3) * s3),
        show (a ^ 2 - r1 ^ 2) * (a * s1 - r1 * s2 - r2 * s3) ^ 2 + ((a ^ 2 - r1 ^ 2) * s2 -
          (r1 * r2 + a * r3) * s3) ^ 2 + a * (a ^ 3 - a * (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) -
          2 * r1 * r2 * r3) * s3 ^ 2 = a * (a ^ 2 - r1 ^ 2) * (a * (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) -
          2 * (r1 * s1 * s2 + r2 * s1 * s3 + r3 * s2 * s3)) by ring])
    (sq_pos_of_pos hs3)) (by norm_num [a] : 0 < a)
  dsimp only [a] at hdiv
  linarith only [hdiv]

private theorem schur_2x2_elim {A1 A2 D1 D2 M11 M12 M21 M22 p1 q1 p2 q2 : ℝ}
    (hA1 : 0 < A1) (hA2 : 0 < A2)
    (hV : 0 < A2 * (A1 * D2 - M12 ^ 2) - A1 * M22 ^ 2)
    (hp2 : 0 < p2)
    (hlin : A1 * p1 ^ 2 + A2 * q1 ^ 2 + D1 * p2 ^ 2 + D2 * q2 ^ 2 -
      2 * (M11 * p1 * p2 + M12 * p1 * q2 + M21 * q1 * p2 + M22 * q1 * q2) ≤ 0) :
    (A2 * (A1 * D1 - M11 ^ 2) - A1 * M21 ^ 2) * (A2 * (A1 * D2 - M12 ^ 2) - A1 * M22 ^ 2) ≤
      (A2 * M11 * M12 + A1 * M21 * M22) ^ 2 := by
  set U := A2 * (A1 * D1 - M11 ^ 2) - A1 * M21 ^ 2
  set V := A2 * (A1 * D2 - M12 ^ 2) - A1 * M22 ^ 2
  set W := A2 * M11 * M12 + A1 * M21 * M22
  have hquad2 : U * p2 ^ 2 - 2 * W * p2 * q2 + V * q2 ^ 2 ≤ 0 := by
    nlinarith only [show A2 * (A1 * p1 - (M11 * p2 + M12 * q2)) ^ 2 +
        A1 * (A2 * q1 - (M21 * p2 + M22 * q2)) ^ 2 +
        (U * p2 ^ 2 - 2 * W * p2 * q2 + V * q2 ^ 2) =
        A1 * A2 * (A1 * p1 ^ 2 + A2 * q1 ^ 2 + D1 * p2 ^ 2 + D2 * q2 ^ 2 -
          2 * (M11 * p1 * p2 + M12 * p1 * q2 + M21 * q1 * p2 + M22 * q1 * q2)) by
        dsimp only [U, V, W]
        ring,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hA1.le hA2.le) hlin,
      mul_nonneg hA2.le (sq_nonneg (A1 * p1 - (M11 * p2 + M12 * q2))),
      mul_nonneg hA1.le (sq_nonneg (A2 * q1 - (M21 * p2 + M22 * q2)))]
  linarith only [nonpos_of_mul_nonpos_left (show (U * V - W ^ 2) * p2 ^ 2 ≤ 0 by
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hV.le hquad2, sq_nonneg (V * q2 - W * p2)])
    (sq_pos_of_pos hp2)]

private theorem schurPairIneq_of_quad {sab scd sac sbd sad sbc σ sa sb sc sd : ℝ}
    (hsab_lo : (9428 / 10000 : ℝ) ≤ sab) (hsab_hi : sab ≤ 1)
    (hscd_lo : (9428 / 10000 : ℝ) ≤ scd)
    (hsac_lo : (79998 / 100000 : ℝ) ≤ sac) (hsac_hi : sac ≤ 1)
    (hsbd_lo : (79998 / 100000 : ℝ) ≤ sbd) (hsbd_hi : sbd ≤ 1)
    (hsad_lo : (79998 / 100000 : ℝ) ≤ sad) (hsad_hi : sad ≤ 1)
    (hsbc_lo : (79998 / 100000 : ℝ) ≤ sbc) (hsbc_hi : sbc ≤ 1)
    (hσ : σ = 1 ∨ σ = -1) (hsc_pos : 1 ≤ sc) (hsd_pos : 1 ≤ sd)
    (hq : (1322905 / 1000000 : ℝ) / 2 * (sa ^ 2 + sb ^ 2 + sc ^ 2 + sd ^ 2) ≤
      (sa * sb * sab + sc * sd * scd) +
      (3 / 14 : ℝ) * (sa * sc * sac + sa * sd * sad + sb * sc * sbc + sb * sd * sbd) +
      σ * (8 / 35 : ℝ) * (sa * sc * sac - sa * sd * sad - sb * sc * sbc + sb * sd * sbd)) :
    schurPairIneq sab scd sac sbd sad sbc σ := by
  unfold schurPairIneq
  intro c2 a b rbar o1 o2 tau0 A1 A2 D1 D2 M11 M12 M21 M22
  refine schur_2x2_elim (p1 := sa + sb) (q1 := sa - sb) (p2 := sc + sd) (q2 := sc - sd)
    (show 0 < (1322905 / 1000000 : ℝ) - sab by linarith only [hsab_hi])
    (show 0 < (1322905 / 1000000 : ℝ) + sab by linarith only [hsab_lo]) ?_ (by linarith) ?_
  · have sq_bnd {x B : ℝ} (h : -B ≤ x ∧ x ≤ B) : x ^ 2 ≤ B ^ 2 := by nlinarith
    have hm12 : M12 ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := sq_bnd (by
      dsimp only [M12, a, b, o1, o2]
      rcases hσ with rfl | rfl <;> exact ⟨by linarith, by linarith⟩)
    have hm22 : M22 ^ 2 ≤ (51 / 100 : ℝ) ^ 2 := sq_bnd (by
      dsimp only [M22, a, b, rbar, tau0]
      rcases hσ with rfl | rfl <;> exact ⟨by linarith, by linarith⟩)
    dsimp only [A1, A2, D2, c2] at hm12 hm22 ⊢
    nlinarith [show (73 / 100 : ℝ) ≤ (1322905 / 1000000 - sab) * (1322905 / 1000000 + scd) by
      nlinarith, show (1322905 / 1000000 - sab) * M22 ^ 2 ≤ 11 / 100 by nlinarith]
  · linarith only [hq, show A1 * (sa + sb) ^ 2 + A2 * (sa - sb) ^ 2 + D1 * (sc + sd) ^ 2 +
        D2 * (sc - sd) ^ 2 - 2 * (M11 * (sa + sb) * (sc + sd) + M12 * (sa + sb) * (sc - sd) +
        M21 * (sa - sb) * (sc + sd) + M22 * (sa - sb) * (sc - sd)) =
        4 * ((1322905 / 1000000 : ℝ) / 2 * (sa ^ 2 + sb ^ 2 + sc ^ 2 + sd ^ 2) -
          ((sa * sb * sab + sc * sd * scd) + (3 / 14 : ℝ) * (sa * sc * sac + sa * sd * sad +
            sb * sc * sbc + sb * sd * sbd) + σ * (8 / 35 : ℝ) * (sa * sc * sac - sa * sd * sad -
            sb * sc * sbc + sb * sd * sbd))) by
      dsimp only [A1, A2, D1, D2, M11, M12, M21, M22, rbar, o1, o2, tau0, c2, a, b]
      ring]

/-! ### Boundary shell `ℓ²` bound and existence of a universal radius -/

section GraphBounds

variable {V E : Type*} [Fintype V] {G : Multigraph V E}

omit [Fintype V] in
private theorem other_adj_of_mem_incidenceSet (hloop : G.Loopless) {w : V} {e : E}
    (he : e ∈ G.incidenceSet w) :
    ∃ w' : V, G.toSimpleGraph.Adj w w' ∧
      ∀ q R, rawSum G q R e =
        kernelRow G.toSimpleGraph q R w + kernelRow G.toSimpleGraph q R w' := by
  rcases he with rfl | rfl
  · exact ⟨G.tgt e, Multigraph.toSimpleGraph_adj.mpr ⟨hloop e, e, rfl⟩, fun _ _ => rfl⟩
  · refine ⟨G.src e, (Multigraph.toSimpleGraph_adj.mpr ⟨hloop e, e, rfl⟩).symm, fun q R => ?_⟩
    rw [rawSum, add_comm]

omit [Fintype V] in
private theorem edist_adj_le {H : SimpleGraph V} {x y z : V} {k : ℕ}
    (hadj : H.Adj x y) (hx : H.edist x z ≤ k) :
    H.edist y z ≤ ((k + 1 : ℕ) : ℕ∞) :=
  (hadj.symm.edist_le_edist_add_one z).trans (by
    simpa [Nat.cast_add, Nat.cast_one] using add_le_add hx (le_rfl : (1 : ℕ∞) ≤ 1))

omit [Fintype V] in
private theorem dist_step_of_adj {H : SimpleGraph V} {x y z : V} {R : ℕ}
    (hadj : H.Adj x y) (hx : H.edist x z ≤ R) (hy : H.edist y z ≤ R) :
    H.dist y z ≤ H.dist x z + 1 ∧ H.dist x z ≤ H.dist y z + 1 := by
  have ed {w : V} (hw : H.edist w z ≤ R) : H.edist w z = H.dist w z :=
    (SimpleGraph.reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hw)).coe_dist_eq_edist.symm
  have h1 := hadj.symm.edist_le_edist_add_one z
  have h2 := hadj.edist_le_edist_add_one z
  rw [ed hx, ed hy] at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Outside `edist u z ≤ R - 2` (`R ≥ 3`), any edge `e'` with an endpoint at distance `≤ 1` from
`u` has `∑_{z ∉ IntSet} (rawSum G rawRatio R e' z) ^ 2 ≤ 360 * (2 * rawRatio ^ 2) ^ (R - 3)`. -/
private theorem sum_ext_rawSum_sq_le [Finite E] (hloop : G.Loopless) (hdeg : G.MaxDegreeLE 3)
    {R : ℕ} (hR : 3 ≤ R) (u : V) {w : V} (huw : G.toSimpleGraph.edist u w ≤ 1)
    {e' : E} (he' : e' ∈ G.incidenceSet w) :
    ∑ z ∈ univ.filter (fun z => ¬G.toSimpleGraph.edist u z ≤ ((R - 2 : ℕ) : ℕ∞)),
      rawSum G rawRatio R e' z ^ 2 ≤ 360 * (2 * rawRatio ^ 2) ^ (R - 3) := by
  classical
  set H := G.toSimpleGraph
  obtain ⟨w', hww', hraw⟩ := other_adj_of_mem_incidenceSet hloop he'
  have huw' : H.edist u w' ≤ 2 := SimpleGraph.edist_triangle.trans ((add_le_add huw
    (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (.inl hww'))).trans_eq (by norm_num))
  let sp (k : ℕ) : Finset V := univ.filter fun z => H.edist u z = (k : ℕ∞)
  let S4 : Finset V := sp (R - 2 + 1) ∪ sp (R - 2 + 2) ∪ sp (R - 2 + 3) ∪ sp (R - 2 + 4)
  have hpt (z : V) (hz : ¬H.edist u z ≤ ((R - 2 : ℕ) : ℕ∞)) :
      rawSum G rawRatio R e' z ^ 2 ≤
        (if z ∈ S4 then (1 : ℝ) else 0) * (4 * (rawRatio ^ 2) ^ (R - 3)) := by
    by_cases hle : H.edist u z ≤ ((R + 2 : ℕ) : ℕ∞)
    · have ed {x : V} {k : ℕ} (h : H.edist x z ≤ k) : H.edist x z = H.dist x z :=
        (SimpleGraph.reachable_of_edist_ne_top
          (ne_top_of_le_ne_top (ENat.natCast_ne_top k) h)).coe_dist_eq_edist.symm
      have hed := ed hle
      rw [hed, Nat.cast_le] at hz hle
      have hzS4 : z ∈ S4 := by
        simp only [S4, sp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hed,
          Nat.cast_inj]
        omega
      have hkw {x : V} (hux : H.edist u x ≤ 2) :
          kernelRow H rawRatio R x z ≤ rawRatio ^ (R - 3) := by
        rw [kernelRow_apply]
        split_ifs with hxz
        · have : H.dist u z ≤ 2 + H.dist x z := by
            exact_mod_cast (hed ▸ ed hxz ▸
              SimpleGraph.edist_triangle.trans (add_le_add hux le_rfl) : (H.dist u z : ℕ∞) ≤ _)
          exact pow_le_pow_of_le_one rawRatio_pos.le (by norm_num [rawRatio]) (by omega)
        · exact pow_nonneg rawRatio_pos.le _
      simp only [hzS4, ↓reduceIte, one_mul]
      exact (pow_le_pow_left₀ (rawSum_nonneg rawRatio_pos.le R e' z) (b := 2 * rawRatio ^ (R - 3))
        (by rw [hraw, PiLp.add_apply]
            linarith [hkw (huw.trans (by norm_num)), hkw huw']) 2).trans_eq (by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
        norm_num)
    · have hzero {x : V} (hux : H.edist u x ≤ 2) : kernelRow H rawRatio R x z = 0 :=
        kernelRow_apply .. ▸ ite_eq_right fun hxz => (hle (SimpleGraph.edist_triangle.trans
          ((add_le_add hux hxz).trans_eq (by exact_mod_cast (by omega : 2 + R = R + 2))))).elim
      rw [hraw, PiLp.add_apply, hzero (huw.trans (by norm_num)), hzero huw', add_zero,
        zero_pow two_ne_zero]
      split_ifs <;> positivity
  have hsp (j : ℕ) : (sp (R - 2 + j)).card ≤ 3 * 2 ^ j * 2 ^ (R - 3) := by
    simpa only [sp, show ((R - 3 + j : ℕ) : ℕ∞) + 1 = ((R - 2 + j : ℕ) : ℕ∞) by
        exact_mod_cast (by omega), show (3 : ℕ) - 1 = 2 by rfl, pow_add,
      mul_comm (2 ^ (R - 3)), ← mul_assoc] using
      SimpleGraph.card_edist_eq_add_one_le hdeg.degree_toSimpleGraph_le u (R - 3 + j)
  have hcardS4 : S4.card ≤ 90 * 2 ^ (R - 3) := by
    have h1 : S4.card ≤ (sp (R - 2 + 1)).card + (sp (R - 2 + 2)).card +
        (sp (R - 2 + 3)).card + (sp (R - 2 + 4)).card := by
      dsimp only [S4]
      finset_card
    linarith only [h1, hsp 1, hsp 2, hsp 3, hsp 4]
  refine ((sum_le_sum fun z hz => hpt z (mem_filter.mp hz).2).trans
    (sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> positivity)).trans ?_
  rw [← sum_mul, sum_boole, filter_mem_eq_inter, Finset.univ_inter]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcardS4) (by positivity)).trans_eq ?_
  push_cast
  rw [mul_pow]
  ring

open Classical in
private noncomputable def intBall (G : Multigraph V E) (R : ℕ) (u : V) : Finset V :=
  univ.filter fun z => G.toSimpleGraph.edist u z ≤ ((R - 2 : ℕ) : ℕ∞)

open Classical in
private noncomputable def extBall (G : Multigraph V E) (R : ℕ) (u : V) : Finset V :=
  univ.filter fun z => ¬G.toSimpleGraph.edist u z ≤ ((R - 2 : ℕ) : ℕ∞)

private theorem mem_intBall_iff {R : ℕ} {u z : V} :
    z ∈ intBall G R u ↔ G.toSimpleGraph.edist u z ≤ ((R - 2 : ℕ) : ℕ∞) := by
  classical
  simp only [intBall, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem starEntry_rawSum_eq {R : ℕ} (hR : 3 ≤ R) {u w z : V} {e : E}
    (hz : z ∈ intBall G R u) (hw : G.toSimpleGraph.Adj u w)
    (hr : ∀ q R, rawSum G q R e =
      kernelRow G.toSimpleGraph q R u + kernelRow G.toSimpleGraph q R w) :
    (starEntry (diffToFin3 (G.toSimpleGraph.dist u z) (G.toSimpleGraph.dist w z)) : ℝ) =
      ((7071 : ℝ) ^ 2 * (10000 : ℝ) ^ 2 / rawRatio ^ G.toSimpleGraph.dist u z) *
        rawSum G rawRatio R e z := by
  have hzu : G.toSimpleGraph.edist u z ≤ ((R - 2 : ℕ) : ℕ∞) := mem_intBall_iff.mp hz
  have hzuR : G.toSimpleGraph.edist u z ≤ R :=
    hzu.trans (by exact_mod_cast (by omega : R - 2 ≤ R))
  have hzwR : G.toSimpleGraph.edist w z ≤ R :=
    (edist_adj_le hw hzu).trans (by exact_mod_cast (by omega : R - 2 + 1 ≤ R))
  rw [starEntry_eq (dist_step_of_adj hw hzuR hzwR), hr, PiLp.add_apply,
    kernelRow_of_le hzuR, kernelRow_of_le hzwR]

private theorem shiftEntry_rawSum_eq {R : ℕ} (hR : 3 ≤ R) {u v w z : V} {e : E}
    (hz : z ∈ intBall G R u) (huv : G.toSimpleGraph.Adj u v) (hw : G.toSimpleGraph.Adj v w)
    (hr : ∀ q R, rawSum G q R e =
      kernelRow G.toSimpleGraph q R v + kernelRow G.toSimpleGraph q R w) :
    (shiftEntry (diffToFin3 (G.toSimpleGraph.dist u z) (G.toSimpleGraph.dist v z))
        (diffToFin3 (G.toSimpleGraph.dist v z) (G.toSimpleGraph.dist w z)) : ℝ) =
      ((7071 : ℝ) ^ 2 * (10000 : ℝ) ^ 2 / rawRatio ^ G.toSimpleGraph.dist u z) *
        rawSum G rawRatio R e z := by
  have hzu : G.toSimpleGraph.edist u z ≤ ((R - 2 : ℕ) : ℕ∞) := mem_intBall_iff.mp hz
  have hzuR : G.toSimpleGraph.edist u z ≤ R :=
    hzu.trans (by exact_mod_cast (by omega : R - 2 ≤ R))
  have hzv1 : G.toSimpleGraph.edist v z ≤ ((R - 1 : ℕ) : ℕ∞) :=
    (edist_adj_le huv hzu).trans (by exact_mod_cast (by omega : R - 2 + 1 ≤ R - 1))
  have hzvR : G.toSimpleGraph.edist v z ≤ R :=
    hzv1.trans (by exact_mod_cast (by omega : R - 1 ≤ R))
  have hzwR : G.toSimpleGraph.edist w z ≤ R :=
    (edist_adj_le hw hzv1).trans (by exact_mod_cast (by omega : R - 1 + 1 ≤ R))
  rw [shiftEntry_eq (dist_step_of_adj huv hzuR hzvR) (dist_step_of_adj hw hzvR hzwR),
    hr, PiLp.add_apply, kernelRow_of_le hzvR, kernelRow_of_le hzwR]

private theorem sum_intBall_add_extBall (R : ℕ) (u : V) (g : V → ℝ) :
    ∑ z : V, g z = ∑ z ∈ intBall G R u, g z + ∑ z ∈ extBall G R u, g z := by
  classical
  exact (sum_filter_add_sum_filter_not univ
    (fun z => G.toSimpleGraph.edist u z ≤ ((R - 2 : ℕ) : ℕ∞)) g).symm

private theorem inner_rawEdgeVector_mul_norms (R : ℕ) (e1 e2 : E) :
    ⟪rawEdgeVector G rawRatio R e1, rawEdgeVector G rawRatio R e2⟫ *
        (‖rawSum G rawRatio R e1‖ * ‖rawSum G rawRatio R e2‖) =
      ∑ z : V, rawSum G rawRatio R e1 z * rawSum G rawRatio R e2 z := by
  have h1 := one_le_norm_rawSum (G := G) rawRatio_pos.le R e1
  have h2 := one_le_norm_rawSum (G := G) rawRatio_pos.le R e2
  have hlhs : ⟪rawEdgeVector G rawRatio R e1, rawEdgeVector G rawRatio R e2⟫ *
        (‖rawSum G rawRatio R e1‖ * ‖rawSum G rawRatio R e2‖) =
      ⟪rawSum G rawRatio R e1, rawSum G rawRatio R e2⟫ := by
    rw [rawEdgeVector, rawEdgeVector, real_inner_smul_left, real_inner_smul_right]
    field_simp
  rw [hlhs, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem norm_rawSum_sq_split (R : ℕ) (w : V) (e : E) :
    ‖rawSum G rawRatio R e‖ ^ 2 = ∑ z ∈ intBall G R w, rawSum G rawRatio R e z ^ 2 +
      ∑ z ∈ extBall G R w, rawSum G rawRatio R e z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_intBall_add_extBall R w]

private theorem inner_rawEdgeVector_split (R : ℕ) (w : V) (e1 e2 : E) :
    ⟪rawEdgeVector G rawRatio R e1, rawEdgeVector G rawRatio R e2⟫ *
        (‖rawSum G rawRatio R e1‖ * ‖rawSum G rawRatio R e2‖) =
      ∑ z ∈ intBall G R w, rawSum G rawRatio R e1 z * rawSum G rawRatio R e2 z +
        ∑ z ∈ extBall G R w, rawSum G rawRatio R e1 z * rawSum G rawRatio R e2 z := by
  rw [inner_rawEdgeVector_mul_norms, sum_intBall_add_extBall R w]

private theorem inner_rawEdgeVector_le_one (R : ℕ) (e1 e2 : E) :
    ⟪rawEdgeVector G rawRatio R e1, rawEdgeVector G rawRatio R e2⟫ ≤ 1 := by
  simpa [norm_rawEdgeVector rawRatio_pos.le R] using
    real_inner_le_norm (rawEdgeVector G rawRatio R e1) (rawEdgeVector G rawRatio R e2)

omit [Fintype V] in
private theorem pair_scale_of_int {k a b : ℤ} {sc fa fb : ℝ} (hsc : 0 < sc)
    (h : k * (a ^ 2 + b ^ 2) ≤ 2000000 * (a * b)) (ha : (a : ℝ) = sc * fa)
    (hb : (b : ℝ) = sc * fb) :
    (k : ℝ) / 1000000 * (fa ^ 2 + fb ^ 2) ≤ 2 * (fa * fb) := by
  have hscaled := (Int.cast_le (R := ℝ)).mpr h
  push_cast at hscaled
  rw [ha, hb] at hscaled
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hsc)).mp
  linarith only [hscaled]

private theorem sum_extBall_rawSum_sq_le [Finite E] (hloop : G.Loopless) (hdeg : G.MaxDegreeLE 3)
    {R : ℕ} (hR : 3 ≤ R) (hsmall : (2 * rawRatio ^ 2) ^ (R - 3) ≤ (1 : ℝ) / 10 ^ 9)
    (w : V) {v : V} (hv : G.toSimpleGraph.edist w v ≤ 1) {e : E} (he : e ∈ G.incidenceSet v) :
    ∑ z ∈ extBall G R w, rawSum G rawRatio R e z ^ 2 ≤ 36 / 10 ^ 8 := by
  classical
  exact (sum_ext_rawSum_sq_le hloop hdeg hR w hv he).trans (by linarith only [hsmall])

private theorem sum_extBall_mul_nonneg (R : ℕ) (w : V) (e1 e2 : E) :
    0 ≤ ∑ z ∈ extBall G R w, rawSum G rawRatio R e1 z * rawSum G rawRatio R e2 z :=
  sum_nonneg fun z _ =>
    mul_nonneg (rawSum_nonneg rawRatio_pos.le R e1 z) (rawSum_nonneg rawRatio_pos.le R e2 z)

private theorem le_inner_rawEdgeVector_of_intBall [Finite E] (hloop : G.Loopless)
    (hdeg : G.MaxDegreeLE 3) {R : ℕ} (hR : 3 ≤ R)
    (hsmall : (2 * rawRatio ^ 2) ^ (R - 3) ≤ (1 : ℝ) / 10 ^ 9)
    {w u v : V} {e1 e2 : E} (hu : G.toSimpleGraph.edist w u ≤ 1) (he1 : e1 ∈ G.incidenceSet u)
    (hv : G.toSimpleGraph.edist w v ≤ 1) (he2 : e2 ∈ G.incidenceSet v)
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hint_z : ∀ z ∈ intBall G R w,
      c * (rawSum G rawRatio R e1 z ^ 2 + rawSum G rawRatio R e2 z ^ 2) ≤
        2 * (rawSum G rawRatio R e1 z * rawSum G rawRatio R e2 z)) :
    c - 36 / 10 ^ 8 ≤ ⟪rawEdgeVector G rawRatio R e1, rawEdgeVector G rawRatio R e2⟫ := by
  have hsum_int := sum_le_sum hint_z
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hsum_int
  have hscaled := mul_le_mul_of_nonneg_left
    (two_mul_le_add_sq ‖rawSum G rawRatio R e1‖ ‖rawSum G rawRatio R e2‖) hc
  rw [norm_rawSum_sq_split R w e1, norm_rawSum_sq_split R w e2] at hscaled
  have htail := mul_le_mul_of_nonneg_left (add_le_add
    (sum_extBall_rawSum_sq_le hloop hdeg hR hsmall w hu he1)
    (sum_extBall_rawSum_sq_le hloop hdeg hR hsmall w hv he2)) hc
  have hp := one_le_mul_of_one_le_of_one_le
    (one_le_norm_rawSum (G := G) rawRatio_pos.le R e1)
    (one_le_norm_rawSum (G := G) rawRatio_pos.le R e2)
  refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hp)
  linarith only [hscaled, htail, hc1, hsum_int, sum_extBall_mul_nonneg (G := G) R w e1 e2,
    inner_rawEdgeVector_split (G := G) R w e1 e2, hp]

private theorem le_inner_rawEdgeVector_same [Finite E] (hloop : G.Loopless)
    (hdeg : G.MaxDegreeLE 3) {R : ℕ} (hR : 3 ≤ R)
    (hsmall : (2 * rawRatio ^ 2) ^ (R - 3) ≤ (1 : ℝ) / 10 ^ 9)
    {w : V} {e1 e2 : E} (he1 : e1 ∈ G.incidenceSet w) (he2 : e2 ∈ G.incidenceSet w) :
    (9428 / 10000 : ℝ) ≤ ⟪rawEdgeVector G rawRatio R e1, rawEdgeVector G rawRatio R e2⟫ := by
  obtain ⟨w1, hw1, hr1⟩ := other_adj_of_mem_incidenceSet hloop he1
  obtain ⟨w2, hw2, hr2⟩ := other_adj_of_mem_incidenceSet hloop he2
  exact le_trans (by norm_num) (le_inner_rawEdgeVector_of_intBall hloop hdeg hR hsmall
    (by simp) he1 (by simp) he2 (c := (942806 : ℤ) / 1000000) (by norm_num) (by norm_num)
    fun z hz => pair_scale_of_int (profileScale_pos _) (samePair9_int _ _)
      (starEntry_rawSum_eq hR hz hw1 hr1) (starEntry_rawSum_eq hR hz hw2 hr2))

private theorem isAdmissibleStar_rawEdgeVector [Finite E] (hloop : G.Loopless)
    (hdeg : G.MaxDegreeLE 3) {R : ℕ} (hR : 3 ≤ R)
    (hsmall : (2 * rawRatio ^ 2) ^ (R - 3) ≤ (1 : ℝ) / 10 ^ 9)
    (u : V) (f : Fin 3 → E) (hf : ∀ i, f i ∈ G.incidenceSet u) :
    IsAdmissibleStar (fun i => rawEdgeVector G rawRatio R (f i)) := by
  have hq0 := rawRatio_pos.le
  refine ⟨fun i => norm_rawEdgeVector hq0 R (f i),
    le_inner_rawEdgeVector_same hloop hdeg hR hsmall (hf 0) (hf 1),
    le_inner_rawEdgeVector_same hloop hdeg hR hsmall (hf 0) (hf 2),
    le_inner_rawEdgeVector_same hloop hdeg hR hsmall (hf 1) (hf 2), ?_⟩
  obtain ⟨w0, hw0, hr0⟩ := other_adj_of_mem_incidenceSet hloop (hf 0)
  obtain ⟨w1, hw1, hr1⟩ := other_adj_of_mem_incidenceSet hloop (hf 1)
  obtain ⟨w2, hw2, hr2⟩ := other_adj_of_mem_incidenceSet hloop (hf 2)
  have hsum_int : (957104 / 1000000 : ℝ) * (∑ z ∈ intBall G R u, rawSum G rawRatio R (f 0) z ^ 2 +
        ∑ z ∈ intBall G R u, rawSum G rawRatio R (f 1) z ^ 2 +
        ∑ z ∈ intBall G R u, rawSum G rawRatio R (f 2) z ^ 2) ≤
      ∑ z ∈ intBall G R u, rawSum G rawRatio R (f 0) z * rawSum G rawRatio R (f 1) z +
      ∑ z ∈ intBall G R u, rawSum G rawRatio R (f 0) z * rawSum G rawRatio R (f 2) z +
      ∑ z ∈ intBall G R u, rawSum G rawRatio R (f 1) z * rawSum G rawRatio R (f 2) z := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have hscaled := (Int.cast_le (R := ℝ)).mpr (star27_int
      (diffToFin3 (G.toSimpleGraph.dist u z) (G.toSimpleGraph.dist w0 z))
      (diffToFin3 (G.toSimpleGraph.dist u z) (G.toSimpleGraph.dist w1 z))
      (diffToFin3 (G.toSimpleGraph.dist u z) (G.toSimpleGraph.dist w2 z)))
    push_cast at hscaled
    rw [starEntry_rawSum_eq hR hz hw0 hr0, starEntry_rawSum_eq hR hz hw1 hr1,
      starEntry_rawSum_eq hR hz hw2 hr2] at hscaled
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos (profileScale_pos (G.toSimpleGraph.dist u z)))).mp
      (by linarith only [hscaled])
  have hext (i : Fin 3) := sum_extBall_rawSum_sq_le hloop hdeg hR hsmall u (by simp) (hf i)
  have hnorm (i : Fin 3) := one_le_norm_rawSum (G := G) hq0 R (f i)
  refine star_cubic_of_quad (s1 := ‖rawSum G rawRatio R (f 0)‖) (s2 := ‖rawSum G rawRatio R (f 1)‖)
    (s3 := ‖rawSum G rawRatio R (f 2)‖) (le_trans (by norm_num) (le_inner_rawEdgeVector_same hloop
      hdeg hR hsmall (hf 0) (hf 1))) (inner_rawEdgeVector_le_one R (f 0) (f 1))
    (zero_lt_one.trans_le (hnorm 2)) ?_
  have hsq_sum : 3 ≤ ‖rawSum G rawRatio R (f 0)‖ ^ 2 + ‖rawSum G rawRatio R (f 1)‖ ^ 2 +
      ‖rawSum G rawRatio R (f 2)‖ ^ 2 := by nlinarith [hnorm 0, hnorm 1, hnorm 2]
  nlinarith only [hsum_int, hsq_sum, hext 0, hext 1, hext 2,
    sum_extBall_mul_nonneg (G := G) R u (f 0) (f 1), sum_extBall_mul_nonneg (G := G) R u (f 0)
      (f 2), sum_extBall_mul_nonneg (G := G) R u (f 1) (f 2), norm_rawSum_sq_split (G := G) R u
      (f 0), norm_rawSum_sq_split (G := G) R u (f 1), norm_rawSum_sq_split (G := G) R u (f 2),
    inner_rawEdgeVector_split (G := G) R u (f 0) (f 1), inner_rawEdgeVector_split (G := G) R u
      (f 0) (f 2), inner_rawEdgeVector_split (G := G) R u (f 1) (f 2)]

private theorem le_inner_rawEdgeVector_adj [Finite E] (hloop : G.Loopless)
    (hdeg : G.MaxDegreeLE 3) {R : ℕ} (hR : 3 ≤ R)
    (hsmall : (2 * rawRatio ^ 2) ^ (R - 3) ≤ (1 : ℝ) / 10 ^ 9)
    {u v : V} (huv : G.toSimpleGraph.Adj u v)
    {eu ev : E} (heu : eu ∈ G.incidenceSet u) (hev : ev ∈ G.incidenceSet v) :
    (79998 / 100000 : ℝ) ≤ ⟪rawEdgeVector G rawRatio R eu, rawEdgeVector G rawRatio R ev⟫ := by
  obtain ⟨wu, hwu, hru⟩ := other_adj_of_mem_incidenceSet hloop heu
  obtain ⟨wv, hwv, hrv⟩ := other_adj_of_mem_incidenceSet hloop hev
  exact le_trans (by norm_num) (le_inner_rawEdgeVector_of_intBall hloop hdeg hR hsmall
    (by simp) heu (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (.inl huv)) hev
    (c := (799990 : ℤ) / 1000000) (by norm_num) (by norm_num)
    fun z hz => pair_scale_of_int (profileScale_pos _) (crossPair27_int _ _ _)
      (starEntry_rawSum_eq hR hz hwu hru) (shiftEntry_rawSum_eq hR hz huv hwv hrv))

omit [Fintype V] in
private theorem schur_bound_of_int {sc fa fb fc fd σ : ℝ} (hsc : 0 < sc) (hσ : σ = 1 ∨ σ = -1)
    {a b c d : ℤ} (h : 70 * 1322909 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ≤
      2000000 * (70 * (a * b + c * d) + 15 * (a + b) * (c + d) - 16 * |(a - b) * (c - d)|))
    (ha : (a : ℝ) = sc * fa) (hb : (b : ℝ) = sc * fb)
    (hc : (c : ℝ) = sc * fc) (hd : (d : ℝ) = sc * fd) :
    (1322909 / 1000000 : ℝ) / 2 * (fa ^ 2 + fb ^ 2 + fc ^ 2 + fd ^ 2) ≤
      (fa * fb + fc * fd) + (3 / 14 : ℝ) * (fa + fb) * (fc + fd) +
      σ * (8 / 35 : ℝ) * (fa - fb) * (fc - fd) := by
  have hscaled := (Int.cast_le (R := ℝ)).mpr h
  push_cast at hscaled
  rw [ha, hb, hc, hd, show |(sc * fa - sc * fb) * (sc * fc - sc * fd)| =
      sc ^ 2 * |(fa - fb) * (fc - fd)| by
    rw [show (sc * fa - sc * fb) * (sc * fc - sc * fd) = sc ^ 2 * ((fa - fb) * (fc - fd)) by ring,
      abs_mul, abs_of_pos (sq_pos_of_pos hsc)]] at hscaled
  have hsign : -|(fa - fb) * (fc - fd)| ≤ σ * (fa - fb) * (fc - fd) := by
    rcases hσ with rfl | rfl
    · linarith [neg_abs_le ((fa - fb) * (fc - fd))]
    · linarith [le_abs_self ((fa - fb) * (fc - fd))]
  have hdiv : (1322909 / 1000000 : ℝ) / 2 * (fa ^ 2 + fb ^ 2 + fc ^ 2 + fd ^ 2) ≤
      (fa * fb + fc * fd) + 3 / 14 * (fa + fb) * (fc + fd) - 8 / 35 * |(fa - fb) * (fc - fd)| :=
    (mul_le_mul_iff_right₀ (sq_pos_of_pos hsc)).mp (by linarith only [hscaled])
  linarith only [hdiv, hsign]

private theorem isAdmissiblePair_rawEdgeVector [Finite E] (hloop : G.Loopless)
    (hdeg : G.MaxDegreeLE 3) {R : ℕ} (hR : 3 ≤ R)
    (hsmall : (2 * rawRatio ^ 2) ^ (R - 3) ≤ (1 : ℝ) / 10 ^ 9)
    (e : E) (f : Fin 4 → E)
    (h0 : f 0 ∈ G.incidenceSet (G.src e)) (h1 : f 1 ∈ G.incidenceSet (G.src e))
    (h2 : f 2 ∈ G.incidenceSet (G.tgt e)) (h3 : f 3 ∈ G.incidenceSet (G.tgt e)) :
    IsAdmissiblePair (fun i => rawEdgeVector G rawRatio R (f i)) := by
  have huv := Multigraph.toSimpleGraph_adj.mpr ⟨hloop e, e, rfl⟩
  have hsame {u a b} := @le_inner_rawEdgeVector_same _ _ _ G _ hloop hdeg R hR hsmall u a b
  have hadj {a b} := @le_inner_rawEdgeVector_adj _ _ _ G _ hloop hdeg R hR hsmall _ _ huv a b
  obtain ⟨ua, hua, hra⟩ := other_adj_of_mem_incidenceSet hloop h0
  obtain ⟨ub, hub, hrb⟩ := other_adj_of_mem_incidenceSet hloop h1
  obtain ⟨vc, hvc, hrc⟩ := other_adj_of_mem_incidenceSet hloop h2
  obtain ⟨vd, hvd, hrd⟩ := other_adj_of_mem_incidenceSet hloop h3
  let r (i : Fin 4) := rawSum G rawRatio R (f i)
  let gram (i j : Fin 4) := ⟪rawEdgeVector G rawRatio R (f i), rawEdgeVector G rawRatio R (f j)⟫
  let en (z : V) := r 0 z ^ 2 + r 1 z ^ 2 + r 2 z ^ 2 + r 3 z ^ 2
  have nlo (i : Fin 4) : 1 ≤ ‖r i‖ := one_le_norm_rawSum (G := G) rawRatio_pos.le R (f i)
  have en_tail : ∑ z ∈ extBall G R (G.src e), en z ≤ 4 * (36 / 10 ^ 8) := by
    have hst := SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (.inl huv)
    have ht {v} := @sum_extBall_rawSum_sq_le _ _ _ G _ hloop hdeg R hR hsmall (G.src e) v
    simp only [en, sum_add_distrib]
    linarith only [ht (by simp) h0, ht (by simp) h1, ht hst h2, ht hst h3]
  have hschur (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      schurPairIneq (gram 0 1) (gram 2 3) (gram 0 2) (gram 1 3) (gram 0 3) (gram 1 2) σ ∧
      schurPairIneq (gram 2 3) (gram 0 1) (gram 0 2) (gram 1 3) (gram 1 2) (gram 0 3) σ := by
    let form (p : Fin 4 → Fin 4 → ℝ) := p 0 1 + p 2 3 + 3 / 14 * (p 0 2 + p 0 3 + p 1 2 + p 1 3) +
      σ * (8 / 35) * (p 0 2 - p 0 3 - p 1 2 + p 1 3)
    let quad (z : V) := form (fun i j => r i z * r j z)
    have hinside : (1322909 / 1000000 : ℝ) / 2 * ∑ z ∈ intBall G R (G.src e), en z ≤
        ∑ z ∈ intBall G R (G.src e), quad z := (mul_sum ..).trans_le (sum_le_sum fun z hz => by
      dsimp only [quad, form, en, r]
      linarith only [schur_bound_of_int (profileScale_pos _) hσ (h243_int _ _ _ _ _)
        (starEntry_rawSum_eq hR hz hua hra) (starEntry_rawSum_eq hR hz hub hrb)
        (shiftEntry_rawSum_eq hR hz huv hvc hrc) (shiftEntry_rawSum_eq hR hz huv hvd hrd)])
    have houtside : -(∑ z ∈ extBall G R (G.src e), quad z) ≤
        4 / 35 * ∑ z ∈ extBall G R (G.src e), en z :=
      (sum_neg_distrib (s := extBall G R (G.src e)) (f := quad)).symm.trans_le ((sum_le_sum fun
        z _ => by
          have nn (i : Fin 4) := rawSum_nonneg (G := G) rawRatio_pos.le R (f i) z
          dsimp only [quad, form, en]
          rcases hσ with rfl | rfl <;> nlinarith only [mul_nonneg (nn 0) (nn 1), mul_nonneg (nn 2)
            (nn 3), mul_nonneg (add_nonneg (nn 0) (nn 1)) (add_nonneg (nn 2) (nn 3)),
            sq_nonneg (r 0 z - r 1 z + (r 2 z - r 3 z)),
            sq_nonneg (r 0 z - r 1 z - (r 2 z - r 3 z))]).trans_eq (mul_sum ..).symm)
    have hquad : (1322905 / 1000000 : ℝ) / 2 * (‖r 0‖ ^ 2 + ‖r 1‖ ^ 2 + ‖r 2‖ ^ 2 + ‖r 3‖ ^ 2) ≤
        form (fun i j => ‖r i‖ * ‖r j‖ * gram i j) := by
      have hsum_en : ∑ z, en z = ‖r 0‖ ^ 2 + ‖r 1‖ ^ 2 + ‖r 2‖ ^ 2 + ‖r 3‖ ^ 2 := by
        simp only [en, sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq]
      have hsp (i j : Fin 4) : ∑ z, r i z * r j z = ‖r i‖ * ‖r j‖ * gram i j :=
        (inner_rawEdgeVector_mul_norms (G := G) R (f i) (f j)).symm.trans (by ring)
      rw [← hsum_en, show form (fun i j => ‖r i‖ * ‖r j‖ * gram i j) = ∑ z, quad z by
        simp only [quad, form, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsp]]
      linarith only [hinside, houtside, en_tail, hsum_en,
        (by nlinarith [nlo 0, nlo 1, nlo 2, nlo 3] : 4 ≤ ∑ z, en z),
        sum_intBall_add_extBall (G := G) R (G.src e) en,
        sum_intBall_add_extBall (G := G) R (G.src e) quad]
    have hi (i j : Fin 4) := inner_rawEdgeVector_le_one (G := G) R (f i) (f j)
    exact ⟨schurPairIneq_of_quad (hsame h0 h1) (hi 0 1) (hsame h2 h3) (hadj h0 h2) (hi 0 2) (hadj h1
      h3) (hi 1 3) (hadj h0 h3) (hi 0 3) (hadj h1 h2) (hi 1 2) hσ (nlo 2) (nlo 3) hquad,
      schurPairIneq_of_quad (sa := ‖r 2‖) (sb := ‖r 3‖) (hsame h2 h3) (hi 2 3) (hsame h0 h1) (hadj
      h0 h2) (hi 0 2) (hadj h1 h3) (hi 1 3) (hadj h1 h2) (hi 1 2) (hadj h0 h3) (hi 0 3) hσ (nlo 0)
      (nlo 1) ((by ring : _ = _).trans_le (hquad.trans_eq (by ring)))⟩
  exact ⟨fun i => norm_rawEdgeVector rawRatio_pos.le R (f i), hsame h0 h1, hsame h2 h3, hadj h0 h2,
    hadj h0 h3, hadj h1 h2, hadj h1 h3, (hschur 1 (.inl rfl)).1, (hschur (-1) (.inr rfl)).1,
    (hschur 1 (.inl rfl)).2, (hschur (-1) (.inr rfl)).2⟩

end GraphBounds

/-- **Universal admissibility radius.** There exists a single radius `R : ℕ` such that for *every*
finite loopless cubic multigraph `G`, every three incident edges at any vertex satisfy
`IsAdmissibleStar` and every four outer incident edges at any edge satisfy `IsAdmissiblePair` under
`rawEdgeVector G rawRatio R`. -/
theorem exists_radius_admissible :
    ∃ R : ℕ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
      G.Loopless → G.MaxDegreeLE 3 →
      (∀ (u : V) (f : Fin 3 → E), (∀ i, f i ∈ G.incidenceSet u) →
        IsAdmissibleStar (fun i => rawEdgeVector G rawRatio R (f i))) ∧
      (∀ (e : E) (f : Fin 4 → E),
        f 0 ∈ G.incidenceSet (G.src e) → f 1 ∈ G.incidenceSet (G.src e) →
        f 2 ∈ G.incidenceSet (G.tgt e) → f 3 ∈ G.incidenceSet (G.tgt e) →
        IsAdmissiblePair (fun i => rawEdgeVector G rawRatio R (f i))) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
    Real.eventually_mul_pow_lt 1 (2 * rawRatio ^ 2) (by norm_num [rawRatio])
      (by norm_num : (0 : ℝ) < 1 / 10 ^ 9)
  refine ⟨N + 3, fun V E _ _ G hloop hdeg => ?_⟩
  have hsmall : (2 * rawRatio ^ 2) ^ (N + 3 - 3) ≤ (1 : ℝ) / 10 ^ 9 := by
    simpa only [Nat.add_sub_cancel, one_mul] using (hN N le_rfl).le
  exact ⟨isAdmissibleStar_rawEdgeVector hloop hdeg (by omega) hsmall,
    isAdmissiblePair_rawEdgeVector hloop hdeg (by omega) hsmall⟩

end Cslib.Circuits.Frontier.Gaussian.PairBound
