/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.PolytopeLyapunovCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.RowMatrix
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SchurStable
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Kernel-checked Schur stability certificates for discrete-time linear systems

This module is the discrete-time counterpart of `Cslib.LinearAlgebra.LyapunovCert`. For the
recursion `x (k + 1) = Φ x k` with a rational `n × n` matrix `Φ`, given by its rows, a rational
`P` and the *Stein residual* `ρ ^ 2 P - Φᵀ P Φ` (`Cslib.LinearAlgebra.steinResidual`, recomputed
exactly from `Φ`, `ρ` and `P` by the checker), the certificates below are checked by the kernel
(`decide +kernel`) through the exact `LDLᵀ` checkers `LDLCert.checkPosDef` and
`LDLCert.checkPosSemidef`, and give, for `Φ` read over `ℝ`:

* **`Cslib.LinearAlgebra.SchurCert`**: witnesses for `P ≻ 0` and `P - Φᵀ P Φ ≻ 0` (the Stein
  inequality). Acceptance proves that `Φ` is Schur stable
  (`SchurCert.isSchurStable_of_check`), so its spectral radius is less than `1`
  (`Cslib.ForMathlib.Matrix.IsSchurStable.spectralRadius_lt_one`), and `‖Φ ^ k x‖ ≤ C ρ ^ k ‖x‖`
  for some `C` and `ρ < 1` (`Cslib.ForMathlib.Matrix.IsSchurStable.exists_norm_le_pow`). The
  checker is complete: a rational
  `Φ` has an accepted certificate iff it is Schur stable
  (`SchurCert.exists_check_iff_isSchurStable`).
* **`Cslib.LinearAlgebra.PolytopeSchurCert`**: a rate `ρ ≥ 0`, a witness for `P ≻ 0` and, at each
  vertex `Φᵢ` of a list, a witness for `ρ ^ 2 P - Φᵢᵀ P Φᵢ ⪰ 0`. The inequality is convex in `Φ`
  (`Cslib.ForMathlib.Matrix.posSemidef_stein_of_mem_convexHull`), so acceptance gives, for every
  `Φ` in the convex hull of the vertices, the inequality itself
  (`PolytopeSchurCert.posSemidef_of_check`), hence the energy bound `‖Φ ^ k x‖_P ≤ ρ ^ k ‖x‖_P`
  (`Cslib.ForMathlib.Matrix.dotProduct_mulVec_pow_le`), the spectral
  bound `ρ(Φ) ≤ ρ` (`PolytopeSchurCert.spectralRadius_le_of_check`), and Schur stability when
  `ρ < 1`; and
  geometric decay with one constant for every time-varying recursion `x (k + 1) = Φ k x k` with
  `Φ k` in the hull (`PolytopeSchurCert.exists_norm_le_pow_of_check`). With one vertex this is the
  rate variant of `SchurCert`. `PolytopeSchurCert.checkBox` applies it to a matrix that depends
  multi-affinely on parameters in a box (`Cslib.LinearAlgebra.MultiaffineRows`, as for
  `PolytopeLyapunovCert.checkBox`).
* **`Cslib.LinearAlgebra.SchurInstabilityCert`**: for a symmetric, possibly indefinite `P`, a rate
  `μ > 0`, a vector `x₀` with `x₀ᵀ P x₀ < 0` and a witness for `μ ^ 2 P - Φᵀ P Φ ⪰ 0`. Acceptance
  proves these inequalities over `ℝ` (`SchurInstabilityCert.sound_of_check`), hence
  `‖Φ ^ k x₀‖ ≥ c μ ^ k` with `c > 0`
  (`Cslib.ForMathlib.Matrix.sqrt_mul_pow_le_norm_pow_mulVec`), and an eigenvalue of modulus at
  least `μ` (`SchurInstabilityCert.exists_mem_spectrum_le_norm_of_check`); with `μ ≥ 1`, `Φ` is not
  Schur stable. A `PolytopeSchurCert` with rate `ρ` and an instability certificate with rate `μ`
  bracket the spectral radius, `μ ≤ ρ(Φ) ≤ ρ`. `SchurInstabilityCert.checkSegment` covers a segment
  `[Φ₀, Φ₁]`, with one more witness, for `(Φ₀ - Φ₁)ᵀ P (Φ₀ - Φ₁) ⪰ 0`, since for an indefinite `P`
  the inequality is not convex in `Φ` without it
  (`Cslib.ForMathlib.Matrix.posSemidef_stein_of_mem_segment`).

As for the continuous checkers, a rejection says nothing about `Φ`: only the absence of every
certificate refutes stability.

## Cost

The residual is computed in rational arithmetic by `rowsMul` and `rowsMap₂`, and its witness is
checked by `LDLCert.checkPosDef`, which also checks the symmetry of the recomputed residual. The
fraction-free integer path of `LDLCert.factorsLyapunovResidual` is not used: the clients are
`3 × 3`.

## Main definitions

* `Cslib.LinearAlgebra.steinResidual`, through `Cslib.LinearAlgebra.rowsCongr`
* `Cslib.LinearAlgebra.SchurCert`, `SchurCert.check`
* `Cslib.LinearAlgebra.PolytopeSchurCert`, `PolytopeSchurCert.check`, `PolytopeSchurCert.checkBox`
* `Cslib.LinearAlgebra.SchurInstabilityCert`, `SchurInstabilityCert.check`,
  `SchurInstabilityCert.checkSegment`

## Main results

* `Cslib.LinearAlgebra.SchurCert.posDef_of_check`,
  `Cslib.LinearAlgebra.SchurCert.isSchurStable_of_check`: soundness.
* `Cslib.LinearAlgebra.SchurCert.exists_check_iff`,
  `Cslib.LinearAlgebra.SchurCert.exists_check_iff_isSchurStable`: completeness.
* `Cslib.LinearAlgebra.PolytopeSchurCert.posSemidef_of_check`,
  `Cslib.LinearAlgebra.PolytopeSchurCert.exists_norm_le_pow_of_check`,
  `Cslib.LinearAlgebra.PolytopeSchurCert.spectralRadius_le_of_check`,
  `Cslib.LinearAlgebra.PolytopeSchurCert.isSchurStable_of_check` and their `checkBox` forms.
* `Cslib.LinearAlgebra.SchurInstabilityCert.sound_of_check`,
  `Cslib.LinearAlgebra.SchurInstabilityCert.exists_mem_spectrum_le_norm_of_check`,
  `Cslib.LinearAlgebra.SchurInstabilityCert.not_isSchurStable_of_check` and their segment forms.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix
open Cslib.ForMathlib.Matrix (IsSchurStable exists_mem_spectrum_le_norm_of_posSemidef_stein
  exists_norm_le_pow_of_posDef isSchurStable_of_posDef_stein isSchurStable_of_posSemidef_stein
  not_isSchurStable_of_posSemidef_stein posSemidef_stein_of_mem_convexHull
  posSemidef_stein_of_mem_segment spectralRadius_le_of_posSemidef_stein)

namespace Cslib.LinearAlgebra

/-! ### Stein residuals -/

/-- The rows of the Stein residual `ρ ^ 2 P - Φᵀ P Φ` of the `n × n` matrices with rows `Φ` and
`P`, computed by the kernel. -/
@[expose] def steinResidual (n : ℕ) (ρ : ℚ) (Φ P : List (List ℚ)) : List (List ℚ) :=
  rowsMap₂ (fun x y => ρ * ρ * x - y) n n P (rowsCongr n n Φ P)

variable {n : ℕ}

/-- `steinResidual` computes `ρ ^ 2 P - Φᵀ P Φ` over `ℝ`, with no shape hypothesis. -/
theorem map_ofLists_steinResidual (ρ : ℚ) (Φ P : List (List ℚ)) :
    realOfRows n n (steinResidual n ρ Φ P) =
      (ρ : ℝ) ^ 2 • realOfRows n n P -
        (realOfRows n n Φ)ᵀ * realOfRows n n P * realOfRows n n Φ := by
  have h : ofLists n n (steinResidual n ρ Φ P) =
      (ρ * ρ) • ofLists n n P - (ofLists n n Φ)ᵀ * ofLists n n P * ofLists n n Φ := by
    rw [steinResidual, ofLists_rowsMap₂, ofLists_rowsCongr]
    rfl
  simp only [realOfRows]
  rw [h, Matrix.map_sub _ Rat.cast_sub, Matrix.map_smul' _ _ _ (fun _ _ => Rat.cast_mul _ _),
    Matrix.map_mul_ratCast, Matrix.map_mul_ratCast, transpose_map, Rat.cast_mul, sq]

/-- The Stein residual has `n` rows of `n` entries. -/
private theorem isShape_steinResidual (ρ : ℚ) (Φ P : List (List ℚ)) :
    isShape n n (steinResidual n ρ Φ P) = true :=
  isShape_rowsMap₂ _ _ _ _ _

/-! ### Schur stability certificates -/

/-- Witnesses for the two inequalities of a Stein (discrete Lyapunov) certificate for
`x (k + 1) = Φ x k`: `P ≻ 0` and `P - Φᵀ P Φ ≻ 0`. -/
structure SchurCert where
  /-- An `LDLᵀ` witness for `P`. -/
  P : LDLCert
  /-- An `LDLᵀ` witness for `P - Φᵀ P Φ`. -/
  Q : LDLCert

namespace SchurCert

/-- Whether `c` certifies `P ≻ 0` and `P - Φᵀ P Φ ≻ 0` for the `n × n` matrices with rows `Φ`
and `P`. The residual is recomputed from `Φ` and `P` (`steinResidual n 1 Φ P`). -/
@[expose] def check (c : SchurCert) (n : ℕ) (Φ P : List (List ℚ)) : Bool :=
  isShape n n Φ && c.P.checkPosDef n P && c.Q.checkPosDef n (steinResidual n 1 Φ P)

variable {c : SchurCert} {Φ P : List (List ℚ)}

/-- **Soundness.** An accepted certificate proves `P ≻ 0` and `P - Φᵀ P Φ ≻ 0` over `ℝ`. -/
theorem posDef_of_check (h : c.check n Φ P = true) :
    (realOfRows n n P).PosDef ∧
      (realOfRows n n P -
        (realOfRows n n Φ)ᵀ * realOfRows n n P *
          realOfRows n n Φ).PosDef := by
  simp only [check, Bool.and_eq_true] at h
  refine ⟨c.P.posDef_of_checkPosDef h.1.2, ?_⟩
  have hQ : (realOfRows n n _).PosDef := c.Q.posDef_of_checkPosDef h.2
  rwa [map_ofLists_steinResidual, Rat.cast_one, one_pow, one_smul] at hQ

/-- **Certificate acceptance proves Schur stability.** If the kernel accepts `c` for the rows
`Φ` and `P`, every complex eigenvalue of `Φ`, read over `ℝ`, has modulus less than `1`. -/
theorem isSchurStable_of_check (h : c.check n Φ P = true) :
    IsSchurStable (realOfRows n n Φ) :=
  have ⟨hP, hQ⟩ := posDef_of_check h
  isSchurStable_of_posDef_stein hP hQ

/-- **Completeness for a given `P`.** Some certificate is accepted for `Φ` and `P` exactly when
both list `n` rows of `n` entries, `P ≻ 0` and `P - Φᵀ P Φ ≻ 0` over `ℝ`. -/
theorem exists_check_iff :
    (∃ c : SchurCert, c.check n Φ P = true) ↔
      isShape n n Φ = true ∧ isShape n n P = true ∧ (realOfRows n n P).PosDef ∧
        (realOfRows n n P -
          (realOfRows n n Φ)ᵀ * realOfRows n n P *
            realOfRows n n Φ).PosDef := by
  constructor
  · rintro ⟨c, h⟩
    have hc := h
    simp only [check, Bool.and_eq_true] at hc
    exact ⟨hc.1.1, (LDLCert.exists_checkPosDef_iff.1 ⟨_, hc.1.2⟩).1, posDef_of_check h⟩
  · rintro ⟨hΦ, hshape, hP, hR⟩
    obtain ⟨cP, hcP⟩ := LDLCert.exists_checkPosDef_iff.2 ⟨hshape, hP⟩
    obtain ⟨cQ, hcQ⟩ := LDLCert.exists_checkPosDef_iff.2 ⟨isShape_steinResidual 1 Φ P, by
      change (realOfRows n n _).PosDef
      rwa [map_ofLists_steinResidual, Rat.cast_one, one_pow, one_smul]⟩
    exact ⟨⟨cP, cQ⟩, by simp only [check, hΦ, hcP, hcQ, Bool.and_self]⟩

/-- **Soundness and completeness.** A rational `Φ`, given by its rows, has an accepted Schur
certificate for some `P` exactly when it lists `n` rows of `n` entries and, read over `ℝ`, is
Schur stable. The witness `P` is rational
(`Cslib.ForMathlib.Matrix.IsSchurStable.exists_posDef_stein_of_map_ratCast`), and its two
inequalities have exact `LDLᵀ` witnesses. Completeness is a statement of existence: no solver is
formalized. -/
theorem exists_check_iff_isSchurStable :
    (∃ (P : List (List ℚ)) (c : SchurCert), c.check n Φ P = true) ↔
      isShape n n Φ = true ∧ IsSchurStable (realOfRows n n Φ) := by
  constructor
  · rintro ⟨P, c, h⟩
    exact ⟨(exists_check_iff.1 ⟨c, h⟩).1, isSchurStable_of_check h⟩
  · rintro ⟨hΦ, hS⟩
    obtain ⟨P, hP, hR⟩ := hS.exists_posDef_stein_of_map_ratCast
    obtain ⟨rows, hshape, rfl⟩ := exists_isShape_ofLists_eq P
    refine ⟨rows, exists_check_iff.2 ⟨hΦ, hshape, hP, ?_⟩⟩
    rwa [Matrix.map_sub _ Rat.cast_sub, Matrix.map_mul_ratCast, Matrix.map_mul_ratCast,
      transpose_map] at hR

end SchurCert

/-! ### Rates, polytopes and parameter boxes -/

/-- A common Stein certificate with a rate for a list of vertex matrices: a rate `ρ ≥ 0`, an
`LDLᵀ` witness for `P ≻ 0`, and one `LDLᵀ` witness per vertex `Φᵢ` for
`ρ ^ 2 P - Φᵢᵀ P Φᵢ ⪰ 0`. With one vertex it is a rate certificate for a single matrix. -/
structure PolytopeSchurCert where
  /-- The common contraction rate `ρ`. -/
  rate : ℚ
  /-- An `LDLᵀ` witness for `P`. -/
  P : LDLCert
  /-- The witnesses for the residuals, in the order of the vertices. -/
  vertices : List LDLCert

namespace PolytopeSchurCert

/-- Whether `c` certifies, for the `n × n` matrices with rows `P` and `Φs`, that `ρ = c.rate` is
nonnegative, `P ≻ 0`, and `ρ ^ 2 P - Φᵀ P Φ ⪰ 0` for every `Φ` of `Φs`, with one witness per
vertex. The residuals are recomputed from `Φ`, `ρ` and `P`. -/
@[expose] def check (c : PolytopeSchurCert) (n : ℕ) (Φs : List (List (List ℚ)))
    (P : List (List ℚ)) : Bool :=
  decide (0 ≤ c.rate) && c.P.checkPosDef n P && Φs.length == c.vertices.length &&
    (Φs.zip c.vertices).all fun p => p.2.checkPosSemidef n (steinResidual n c.rate p.1 P)

variable {c : PolytopeSchurCert} {Φs : List (List (List ℚ))} {P : List (List ℚ)}

/-- The real convex hull of the vertex matrices `Φs`. -/
abbrev hull (n : ℕ) (Φs : List (List (List ℚ))) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  convexHull ℝ {B | ∃ V ∈ Φs, B = realOfRows n n V}

/-- **Soundness on the polytope.** An accepted certificate proves `0 ≤ ρ`, `P ≻ 0` and
`ρ ^ 2 P - Φᵀ P Φ ⪰ 0` for every `Φ` in the convex hull of the vertices, over `ℝ`. -/
theorem posSemidef_of_check (h : c.check n Φs P = true) :
    0 ≤ c.rate ∧ (realOfRows n n P).PosDef ∧ ∀ Φ ∈ hull n Φs,
      ((c.rate : ℝ) ^ 2 • realOfRows n n P -
        Φᵀ * realOfRows n n P * Φ).PosSemidef := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, all_zip_iff] at h
  obtain ⟨⟨⟨hρ, hP⟩, hlen⟩, hall⟩ := h
  have hPd := c.P.posDef_of_checkPosDef hP
  refine ⟨hρ, hPd, fun Φ hΦ => posSemidef_stein_of_mem_convexHull hPd.posSemidef ?_ hΦ⟩
  rintro _ ⟨V, hV, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hV
  have hQ : (realOfRows n n _).PosSemidef :=
    LDLCert.posSemidef_of_checkPosSemidef _ (hall i hi (by omega))
  rwa [map_ofLists_steinResidual] at hQ

/-- **Quadratic stability on the polytope.** If the kernel accepts `c` for the vertex matrices
`Φs` and `P`, there is a constant `C` such that, for every sequence of matrices `Φ k` in the
convex hull of the vertices, however it varies with `k`, every solution of
`x (k + 1) = Φ k x k` satisfies `‖x k‖ ≤ C ρ ^ k ‖x 0‖` in the Euclidean norm, for
`ρ = c.rate`. -/
theorem exists_norm_le_pow_of_check (h : c.check n Φs P = true) :
    ∃ C : ℝ, ∀ (Φ : ℕ → Matrix (Fin n) (Fin n) ℝ) (x : ℕ → Fin n → ℝ),
      (∀ k, Φ k ∈ hull n Φs) → (∀ k, x (k + 1) = Φ k *ᵥ x k) →
      ∀ k, ‖WithLp.toLp 2 (x k)‖ ≤ C * (c.rate : ℝ) ^ k * ‖WithLp.toLp 2 (x 0)‖ := by
  obtain ⟨hρ, hP, hall⟩ := posSemidef_of_check h
  obtain ⟨C, hC⟩ := exists_norm_le_pow_of_posDef hP
  exact ⟨C, fun Φ x hΦ hx => hC _ Φ x (Rat.cast_nonneg.2 hρ) (fun k => hall _ (hΦ k)) hx⟩

/-- **The spectral radius on the polytope.** If the kernel accepts `c`, every `Φ` of the hull has
spectral radius at most `ρ = c.rate`. -/
theorem spectralRadius_le_of_check (h : c.check n Φs P = true) {Φ} (hΦ : Φ ∈ hull n Φs) :
    spectralRadius ℂ (Φ.map (algebraMap ℝ ℂ)) ≤ ENNReal.ofReal c.rate :=
  have ⟨hρ, hP, hall⟩ := posSemidef_of_check h
  spectralRadius_le_of_posSemidef_stein hP (Rat.cast_nonneg.2 hρ) (hall Φ hΦ)

/-- **Schur stability on the polytope.** If the kernel accepts `c` with `ρ = c.rate < 1`, every
matrix of the hull is Schur stable. -/
theorem isSchurStable_of_check (h : c.check n Φs P = true) (hr : c.rate < 1) {Φ}
    (hΦ : Φ ∈ hull n Φs) : IsSchurStable Φ :=
  have ⟨hρ, hP, hall⟩ := posSemidef_of_check h
  isSchurStable_of_posSemidef_stein hP (Rat.cast_nonneg.2 hρ) (by exact_mod_cast hr) (hall Φ hΦ)

variable {k : ℕ} {F : MultiaffineRows k} {lo hi : List ℚ}

/-- Whether `c` certifies the multi-affine matrix `F` on the box `[lo, hi]`: `lo` and `hi` are
the ends of a nonempty box in `k` parameters (`isBox`), the monomials of `F` repeat no
parameter, and `check` accepts the `2 ^ k` corner matrices, in the order of
`BitString.enumList k`. -/
@[expose] def checkBox (c : PolytopeSchurCert) (n : ℕ) (F : MultiaffineRows k)
    (lo hi : List ℚ) (P : List (List ℚ)) : Bool :=
  isBox k lo hi && F.isMultiaffine &&
    c.check n ((BitString.enumList k).map fun v => F.evalRows n (vertexAt lo hi v)) P

private theorem mem_hull_of_checkBox (h : c.checkBox n F lo hi P = true) {θ : Fin k → ℝ}
    (hθ : θ ∈ Icc (fun j : Fin k => (lo.getD j 0 : ℝ)) (fun j => (hi.getD j 0 : ℝ))) :
    F.toMatrix n θ ∈
      hull n ((BitString.enumList k).map fun v => F.evalRows n (vertexAt lo hi v)) := by
  rw [checkBox, Bool.and_eq_true, Bool.and_eq_true] at h
  exact F.toMatrix_mem_convexHull h.1.2 n lo hi hθ

private theorem check_of_checkBox (h : c.checkBox n F lo hi P = true) :
    c.check n ((BitString.enumList k).map fun v => F.evalRows n (vertexAt lo hi v)) P = true := by
  rw [checkBox, Bool.and_eq_true] at h
  exact h.2

/-- **Quadratic stability on a parameter box.** If the kernel accepts `c` for the multi-affine
`F`, the box `[lo, hi]` and `P`, there is a constant `C` such that for every parameter sequence
`θ k` in the box, however it varies with `k`, every solution of `x (k + 1) = Φ (θ k) x k`
satisfies `‖x k‖ ≤ C ρ ^ k ‖x 0‖` in the Euclidean norm, for `ρ = c.rate`. -/
theorem exists_norm_le_pow_of_checkBox (h : c.checkBox n F lo hi P = true) :
    ∃ C : ℝ, ∀ (θ : ℕ → Fin k → ℝ) (x : ℕ → Fin n → ℝ),
      (∀ j, θ j ∈ Icc (fun i : Fin k => (lo.getD i 0 : ℝ)) (fun i => (hi.getD i 0 : ℝ))) →
      (∀ j, x (j + 1) = F.toMatrix n (θ j) *ᵥ x j) →
      ∀ j, ‖WithLp.toLp 2 (x j)‖ ≤ C * (c.rate : ℝ) ^ j * ‖WithLp.toLp 2 (x 0)‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_pow_of_check (check_of_checkBox h)
  exact ⟨C, fun θ x hθ => hC (fun j => F.toMatrix n (θ j)) x fun j =>
    mem_hull_of_checkBox h (hθ j)⟩

/-- **The spectral radius on a parameter box.** If the kernel accepts `c` for `F`, the box
`[lo, hi]` and `P`, then `Φ (θ)` has spectral radius at most `ρ = c.rate` for every `θ` in the
box. -/
theorem spectralRadius_le_of_checkBox (h : c.checkBox n F lo hi P = true) {θ : Fin k → ℝ}
    (hθ : θ ∈ Icc (fun j : Fin k => (lo.getD j 0 : ℝ)) (fun j => (hi.getD j 0 : ℝ))) :
    spectralRadius ℂ ((F.toMatrix n θ).map (algebraMap ℝ ℂ)) ≤ ENNReal.ofReal c.rate :=
  spectralRadius_le_of_check (check_of_checkBox h) (mem_hull_of_checkBox h hθ)

/-- **Schur stability on a parameter box.** If the kernel accepts `c` for `F`, the box
`[lo, hi]` and `P` with `c.rate < 1`, then `Φ (θ)` is Schur stable for every `θ` in the box. -/
theorem isSchurStable_of_checkBox (h : c.checkBox n F lo hi P = true) (hr : c.rate < 1)
    {θ : Fin k → ℝ}
    (hθ : θ ∈ Icc (fun j : Fin k => (lo.getD j 0 : ℝ)) (fun j => (hi.getD j 0 : ℝ))) :
    IsSchurStable (F.toMatrix n θ) :=
  isSchurStable_of_check (check_of_checkBox h) hr (mem_hull_of_checkBox h hθ)

end PolytopeSchurCert

/-! ### Instability certificates -/

/-- An instability (or slow-decay) certificate for `x (k + 1) = Φ x k` with the symmetric matrix
`P`, which need not be definite: a rational rate `μ > 0`, an initial vector `x₀` with
`x₀ᵀ P x₀ < 0`, and an `LDLᵀ` witness for `μ ^ 2 P - Φᵀ P Φ ⪰ 0`. -/
structure SchurInstabilityCert where
  /-- The certified rate `μ`: some solution decays no faster than `μ ^ k`. -/
  rate : ℚ
  /-- An initial vector of negative energy `x₀ᵀ P x₀ < 0`. -/
  x₀ : List ℚ
  /-- An `LDLᵀ` witness for `μ ^ 2 P - Φᵀ P Φ`, with `d ≥ 0`. -/
  Q : LDLCert

namespace SchurInstabilityCert

/-- Whether `c` certifies, for the `n × n` matrices with rows `Φ` and `P`, that `μ = c.rate` is
positive, `P` is symmetric, `x₀ᵀ P x₀ < 0` and `μ ^ 2 P - Φᵀ P Φ ⪰ 0`. The check
requires `P` to list `n` rows of `n` entries and to be symmetric, as `InstabilityCert.check` does,
although the soundness theorems below use neither condition. -/
@[expose] def check (c : SchurInstabilityCert) (n : ℕ) (Φ P : List (List ℚ)) : Bool :=
  isShape n n Φ && isShape n n P && ListMatrix.transpose n P == P && c.x₀.length == n &&
    decide (0 < c.rate) && decide (quadForm n P c.x₀ < 0) &&
    c.Q.checkPosSemidef n (steinResidual n c.rate Φ P)

/-- Whether `c` certifies the same for every matrix of the segment `[Φ₀, Φ₁]`: `c` is accepted
at `Φ₀`, `Q₁` is a witness for `μ ^ 2 P - Φ₁ᵀ P Φ₁ ⪰ 0` and `D` one for
`(Φ₀ - Φ₁)ᵀ P (Φ₀ - Φ₁) ⪰ 0`. -/
@[expose] def checkSegment (c : SchurInstabilityCert) (Q₁ D : LDLCert) (n : ℕ)
    (Φ₀ Φ₁ P : List (List ℚ)) : Bool :=
  c.check n Φ₀ P && Q₁.checkPosSemidef n (steinResidual n c.rate Φ₁ P) &&
    D.checkPosSemidef n (rowsCongr n n (rowsMap₂ (· - ·) n n Φ₀ Φ₁) P)

variable {c : SchurInstabilityCert} {Φ P : List (List ℚ)}

private theorem sound_aux (h : c.check n Φ P = true) :
    0 < c.rate ∧ realOfList n c.x₀ ⬝ᵥ realOfRows n n P *ᵥ realOfList n c.x₀ < 0 := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, dotProduct_mulVec_ratCast_neg (by rw [← quadForm_eq]; exact h.1.2)⟩

/-- **Soundness.** An accepted instability certificate proves `0 < μ`,
`x₀ ⬝ᵥ P *ᵥ x₀ < 0` and `μ ^ 2 P - Φᵀ P Φ ⪰ 0` over `ℝ`, for `μ = c.rate`. -/
theorem sound_of_check (h : c.check n Φ P = true) :
    0 < c.rate ∧ realOfList n c.x₀ ⬝ᵥ realOfRows n n P *ᵥ realOfList n c.x₀ < 0 ∧
      ((c.rate : ℝ) ^ 2 • realOfRows n n P -
        (realOfRows n n Φ)ᵀ * realOfRows n n P * realOfRows n n Φ).PosSemidef := by
  refine ⟨(sound_aux h).1, (sound_aux h).2, ?_⟩
  simp only [check, Bool.and_eq_true] at h
  have hQ : (realOfRows n n _).PosSemidef := c.Q.posSemidef_of_checkPosSemidef h.2
  rwa [map_ofLists_steinResidual] at hQ

/-- **Soundness on a segment.** An accepted segment certificate proves `0 < μ`,
`x₀ ⬝ᵥ P *ᵥ x₀ < 0` and `μ ^ 2 P - Φᵀ P Φ ⪰ 0` for every `Φ` of the real segment
`[Φ₀, Φ₁]`. -/
theorem sound_of_checkSegment {Q₁ D : LDLCert} {Φ₀ Φ₁ : List (List ℚ)}
    (h : c.checkSegment Q₁ D n Φ₀ Φ₁ P = true) :
    0 < c.rate ∧ realOfList n c.x₀ ⬝ᵥ realOfRows n n P *ᵥ realOfList n c.x₀ < 0 ∧
      ∀ Φ ∈ segment ℝ (realOfRows n n Φ₀) (realOfRows n n Φ₁),
        ((c.rate : ℝ) ^ 2 • realOfRows n n P -
          Φᵀ * realOfRows n n P * Φ).PosSemidef := by
  simp only [checkSegment, Bool.and_eq_true] at h
  obtain ⟨⟨h₀, h₁⟩, hD⟩ := h
  obtain ⟨hμ, hx, hR₀⟩ := sound_of_check h₀
  refine ⟨hμ, hx, fun Φ hΦ => posSemidef_stein_of_mem_segment ?_ hR₀ ?_ hΦ⟩
  · have := D.posSemidef_of_checkPosSemidef hD
    have hsub : ofLists n n (rowsMap₂ (· - ·) n n Φ₀ Φ₁) = ofLists n n Φ₀ - ofLists n n Φ₁ := by
      rw [ofLists_rowsMap₂]
      rfl
    rwa [ofLists_rowsCongr, hsub, Matrix.map_mul_ratCast, Matrix.map_mul_ratCast, transpose_map,
      Matrix.map_sub _ Rat.cast_sub] at this
  · have : (realOfRows n n _).PosSemidef := Q₁.posSemidef_of_checkPosSemidef h₁
    rwa [map_ofLists_steinResidual] at this

/-- **An eigenvalue of modulus at least the certified rate.** If the kernel accepts `c` for `Φ`
and `P`, then `Φ`, read over `ℝ`, has a complex eigenvalue `ν` with `c.rate ≤ ‖ν‖`. With a
`PolytopeSchurCert` of rate `ρ` for `[Φ]` this brackets the spectral radius: `μ ≤ ρ(Φ) ≤ ρ`. -/
theorem exists_mem_spectrum_le_norm_of_check (h : c.check n Φ P = true) :
    ∃ ν ∈ spectrum ℂ ((realOfRows n n Φ).map (algebraMap ℝ ℂ)),
      (c.rate : ℝ) ≤ ‖ν‖ :=
  have ⟨hμ, hx, hR⟩ := sound_of_check h
  exists_mem_spectrum_le_norm_of_posSemidef_stein (Rat.cast_pos.2 hμ) hR hx

/-- **No Schur stability.** If the kernel accepts `c` for `Φ` and `P` with `1 ≤ c.rate`, then
`Φ` is not Schur stable. -/
theorem not_isSchurStable_of_check (h : c.check n Φ P = true) (hr : 1 ≤ c.rate) :
    ¬IsSchurStable (realOfRows n n Φ) :=
  have ⟨_, hx, hR⟩ := sound_of_check h
  not_isSchurStable_of_posSemidef_stein (by exact_mod_cast hr) hR hx

/-- **An eigenvalue of modulus at least the rate, on a segment.** If the kernel accepts the
segment certificate, every matrix `Φ` of the real segment `[Φ₀, Φ₁]` has a complex eigenvalue
`ν` with `c.rate ≤ ‖ν‖`. -/
theorem exists_mem_spectrum_le_norm_of_checkSegment {Q₁ D : LDLCert} {Φ₀ Φ₁ : List (List ℚ)}
    (h : c.checkSegment Q₁ D n Φ₀ Φ₁ P = true) {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Φ ∈ segment ℝ (realOfRows n n Φ₀) (realOfRows n n Φ₁)) :
    ∃ ν ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), (c.rate : ℝ) ≤ ‖ν‖ :=
  have ⟨hμ, hx, hR⟩ := sound_of_checkSegment h
  exists_mem_spectrum_le_norm_of_posSemidef_stein (Rat.cast_pos.2 hμ) (hR Φ hΦ) hx

/-- **No Schur stability on a segment.** If the kernel accepts the segment certificate with
`1 ≤ c.rate`, no matrix of the segment `[Φ₀, Φ₁]` is Schur stable. -/
theorem not_isSchurStable_of_checkSegment {Q₁ D : LDLCert} {Φ₀ Φ₁ : List (List ℚ)}
    (h : c.checkSegment Q₁ D n Φ₀ Φ₁ P = true) (hr : 1 ≤ c.rate) {Φ : Matrix (Fin n) (Fin n) ℝ}
    (hΦ : Φ ∈ segment ℝ (realOfRows n n Φ₀) (realOfRows n n Φ₁)) :
    ¬IsSchurStable Φ :=
  have ⟨_, hx, hR⟩ := sound_of_checkSegment h
  not_isSchurStable_of_posSemidef_stein (by exact_mod_cast hr) (hR Φ hΦ) hx

end SchurInstabilityCert

end Cslib.LinearAlgebra
