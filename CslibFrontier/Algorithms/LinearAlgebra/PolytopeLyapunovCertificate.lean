/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.LyapunovCertificate
public import CslibFrontier.Foundations.Analysis.Convex.BoxVertices
public import CslibFrontier.Foundations.Analysis.ODE.PolytopicLyapunov
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Module

/-!
# Kernel-checked common Lyapunov certificates on matrix polytopes and parameter boxes

## Vertex certificates

A `Cslib.LinearAlgebra.PolytopeLyapunovCert` for rational `n × n` matrices `A₁, …, A_N`, given by
their rows, and a rational `P` lists a rate `α > 0`, an `LDLᵀ` witness for `P ≻ 0` and one witness
per vertex for the shifted residual

  `-((Aᵢ + α • 1)ᵀ P + P (Aᵢ + α • 1)) = -(Aᵢᵀ P + P Aᵢ + 2 α P) ⪰ 0`,

which the checker recomputes from `Aᵢ`, `α` and `P` in integers, with the residual check
`Cslib.LinearAlgebra.LDLCert.factorsLyapunovResidual` of the nominal Lyapunov and instability
checkers. An accepted certificate gives the decay inequality on the whole convex hull of the
vertices (`Matrix.posSemidef_lyapunov_of_mem_convexHull`), and with it:

* **time-varying (quadratic) stability**: one constant `M` such that every solution of
  `ẋ = A (t) x` with `A (t)` in the hull for every `t ≥ 0` satisfies
  `‖x t‖ ≤ M exp (-α t) ‖x 0‖` (`PolytopeLyapunovCert.exists_norm_le_exp_of_check`);
* **frozen-parameter stability**: every fixed matrix of the hull is exponentially stable
  (`PolytopeLyapunovCert.isExponentiallyStable_of_check`).

## Parameter boxes

A matrix that depends **multi-affinely** on `k` real parameters,
`A (θ) = ∑ₘ (∏_{j ∈ m} θ j) • Mₘ` with each monomial `m` a list of distinct parameter indices
(`Cslib.LinearAlgebra.MultiaffineRows`), is affine in each parameter separately, so on a box
`lo ≤ θ ≤ hi` it lies in the convex hull of its `2 ^ k` corner values
(`mem_convexHull_image_of_update_affine`). `PolytopeLyapunovCert.checkBox` checks that the
bounds are a box (`Cslib.LinearAlgebra.isBox`: `lo` and `hi` have `k` entries each and
`lo j ≤ hi j` for every `j`, so the box is not empty, `PolytopeLyapunovCert.le_of_checkBox`),
that the monomials are duplicate-free, computes the corner matrices in exact arithmetic, in the
order of `Cslib.BitString.enumList`, and runs the vertex checker on them. Acceptance gives both
kinds of stability for every parameter value in the box
(`PolytopeLyapunovCert.exists_norm_le_exp_of_checkBox`,
`PolytopeLyapunovCert.isExponentiallyStable_of_checkBox`).

## Component tolerances

Component values do not in general enter a state matrix affinely. In the grounded-capacitor RC
networks and the series and parallel RLC circuits of the tests, the KCL equations
`C v̇ = -G v + …` and `L i̇ = …` give entries such as `-(g₁ + g₂) / C₁` and `-R / L`, which are
multi-affine in the conductances `g = 1 / R` (or the resistances `R`, where a resistor is in series
with an inductor), the inverse capacitances `1 / C` and the inverse inductances `1 / L`, each
component value being one parameter. A tolerance `R ∈ [R₀ (1 - t), R₀ (1 + t)]` with `0 ≤ t < 1`
is the interval `1 / R ∈ [1 / (R₀ (1 + t)), 1 / (R₀ (1 - t))]`
(`Cslib.LinearAlgebra.inv_mem_Icc_of_tolerance`), with exact rational endpoints and no
over-approximation, since `x ↦ 1 / x` is a decreasing bijection of the positive reals.

This does **not** cover every netlist. A node with two capacitors gives `1 / (C₁ + C₂)`, which is
not multi-affine in `1 / C₁` and `1 / C₂`, and eliminating an algebraic node (for instance a node
between two resistors and no capacitor) gives terms such as `g₁ g₂ / (g₁ + g₂)`. Then the box
enclosure above does not apply: a check of the corners covers the rest of the box only with a
separate proof that the matrices of the box lie in the convex hull of the checked ones (an
enclosure). Losing affinity does not make a particular corner certificate unsound, since what it
proves about the checked matrices still holds. The parameters must be chosen so that the matrix
is multi-affine in them, or the box covered by other means.

Only the matrix-level statement is proved here: the model `A (θ)` of a circuit is stated by its
user (and in the tests proved equal to the formula from the KCL equations); the connection to the
Kirchhoff semantics of `CslibFrontier.Languages.Electrical.LinearCircuit`, whose element values
are rational, is not made.

## Cost

The checker factors one residual per vertex, and a box with `k` parameters has `2 ^ k` vertices.
Rejection is not instability: a stable polytope may have no common quadratic Lyapunov function,
and a box may be stable for frozen parameters but not for time-varying ones.

## Main definitions

* `Cslib.LinearAlgebra.PolytopeLyapunovCert`, `PolytopeLyapunovCert.check`,
  `PolytopeLyapunovCert.checkBox`.
* `Cslib.LinearAlgebra.MultiaffineTerm`, `Cslib.LinearAlgebra.MultiaffineRows`,
  `MultiaffineRows.toMatrix`, `MultiaffineRows.evalRows`, `Cslib.LinearAlgebra.isBox`,
  `Cslib.LinearAlgebra.vertexAt`.

## Main results

* `Cslib.LinearAlgebra.PolytopeLyapunovCert.posSemidef_of_check`: soundness at the vertices.
* `Cslib.LinearAlgebra.PolytopeLyapunovCert.exists_norm_le_exp_of_check`,
  `Cslib.LinearAlgebra.PolytopeLyapunovCert.isExponentiallyStable_of_check`: the polytope.
* `Cslib.LinearAlgebra.MultiaffineRows.toMatrix_mem_convexHull`: the box enclosure.
* `Cslib.LinearAlgebra.PolytopeLyapunovCert.exists_norm_le_exp_of_checkBox`,
  `Cslib.LinearAlgebra.PolytopeLyapunovCert.isExponentiallyStable_of_checkBox`: the box.
* `Cslib.LinearAlgebra.PolytopeLyapunovCert.le_of_checkBox`: an accepted box is not empty.
* `Cslib.LinearAlgebra.PolytopeLyapunovCert.posSemidef_of_checkBox`: the decay inequality at every
  parameter of the box, for envelopes with explicit constants.
* `Cslib.LinearAlgebra.inv_mem_Icc_of_tolerance`: the reciprocal change of coordinates.

## References

* [S. Boyd, L. El Ghaoui, E. Feron and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*][BoydElGhaouiFeronBalakrishnan1994], §5.1: the vertex conditions (5.8), p. 62,
  and (5.20), p. 67. The scope of what is proved here is stated in
  `CslibFrontier.Foundations.Analysis.ODE.PolytopicLyapunov`.
-/

public section

open Set Function Matrix Mathlib.Tactic.Matrix
open Cslib.ForMathlib.Matrix (posSemidef_lyapunov_of_mem_convexHull exists_norm_le_exp_of_posDef
  isExponentiallyStable_toEuclideanCLM_of_posSemidef_decay)

namespace Cslib.LinearAlgebra

/-! ### Vertex certificates -/

/-- A common quadratic Lyapunov certificate for a list of vertex matrices: a rate `α > 0`, an
`LDLᵀ` witness for `P ≻ 0`, and one `LDLᵀ` witness per vertex `Aᵢ` for
`-((Aᵢ + α • 1)ᵀ P + P (Aᵢ + α • 1)) ⪰ 0`. -/
structure PolytopeLyapunovCert where
  /-- The common decay rate `α`. -/
  rate : ℚ
  /-- An `LDLᵀ` witness for `P`. -/
  P : LDLCert
  /-- The witnesses for the shifted residuals, in the order of the vertices. -/
  vertices : List LDLCert

namespace PolytopeLyapunovCert

/-- Whether `c` certifies, for the `n × n` matrices with rows `P` and `As`, that `α = c.rate` is
positive, `P ≻ 0`, and `-((A + α • 1)ᵀ P + P (A + α • 1)) ⪰ 0` for every `A` of `As`, with one
witness per vertex. The residuals are recomputed from `shiftRows n (-α) A` and `P`. -/
@[expose] def check (c : PolytopeLyapunovCert) (n : ℕ) (As : List (List (List ℚ)))
    (P : List (List ℚ)) : Bool :=
  decide (0 < c.rate) && c.P.checkPosDef n P && As.length == c.vertices.length &&
    (As.zip c.vertices).all fun p =>
      p.2.factorsLyapunovResidual n (shiftRows n (-c.rate) p.1) P && p.2.diag.all (0 ≤ ·)

private theorem shift_lyapunov {n : ℕ} (B P : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) :
    (B - (-a) • 1)ᵀ * P + P * (B - (-a) • 1) = Bᵀ * P + P * B + (2 * a) • P := by
  simp only [sub_neg_eq_add, neg_smul, transpose_add, transpose_smul, transpose_one,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  module

variable {c : PolytopeLyapunovCert} {n : ℕ} {As : List (List (List ℚ))} {P : List (List ℚ)}

/-- **Soundness at the vertices.** An accepted certificate proves `0 < α`, `P ≻ 0` and the decay
inequality `Aᵀ P + P A + 2 α P ⪯ 0` at every vertex `A` of `As`, over `ℝ`. -/
theorem posSemidef_of_check (h : c.check n As P = true) :
    0 < c.rate ∧ ((ofLists n n P).map ((↑) : ℚ → ℝ)).PosDef ∧ ∀ A ∈ As,
      (-(((ofLists n n A).map ((↑) : ℚ → ℝ))ᵀ * (ofLists n n P).map ((↑) : ℚ → ℝ) +
        (ofLists n n P).map ((↑) : ℚ → ℝ) * (ofLists n n A).map ((↑) : ℚ → ℝ) +
        (2 * (c.rate : ℝ)) • (ofLists n n P).map ((↑) : ℚ → ℝ))).PosSemidef := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, all_zip_iff] at h
  obtain ⟨⟨⟨hα, hP⟩, hlen⟩, hall⟩ := h
  have hPs : (ofLists n n P)ᵀ = ofLists n n P := by
    rw [c.P.eq_of_factors (Bool.and_eq_true_iff.1 hP).1, LDLCert.transpose_LDLt]
  refine ⟨hα, c.P.posDef_of_checkPosDef hP, fun A hA => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
  obtain ⟨hQ, hd⟩ := hall i hi (by omega)
  have h := LDLCert.posSemidef_of_factorsLyapunovResidual hPs hQ (by simpa using hd)
  rw [ofLists_shiftRows, map_ratCast_sub_smul_one, Rat.cast_neg, shift_lyapunov] at h
  exact h

/-- The real convex hull of the vertex matrices `As`. -/
private theorem posSemidef_of_mem_convexHull (h : c.check n As P = true)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ convexHull ℝ {B | ∃ V ∈ As, B = (ofLists n n V).map ((↑) : ℚ → ℝ)}) :
    (-(Aᵀ * (ofLists n n P).map ((↑) : ℚ → ℝ) + (ofLists n n P).map ((↑) : ℚ → ℝ) * A +
      (2 * (c.rate : ℝ)) • (ofLists n n P).map ((↑) : ℚ → ℝ))).PosSemidef := by
  refine posSemidef_lyapunov_of_mem_convexHull ?_ hA
  rintro _ ⟨V, hV, rfl⟩
  exact (posSemidef_of_check h).2.2 V hV

/-- **Quadratic stability on the polytope.** If the kernel accepts `c` for the vertex matrices
`As` and `P`, there is a constant `M` such that, for every matrix function `A (·)` with values in
the convex hull of the vertices at every `t ≥ 0`, every solution of `ẋ = A (t) x` (continuous on
`[0, ∞)`, with right derivative `A (t) x (t)` at every `t ≥ 0`) satisfies
`‖x t‖ ≤ M exp (-α t) ‖x 0‖` in the Euclidean norm, for `α = c.rate > 0`. -/
theorem exists_norm_le_exp_of_check (h : c.check n As P = true) :
    ∃ M : ℝ, ∀ (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : ℝ → Fin n → ℝ),
      (∀ t, 0 ≤ t → A t ∈ convexHull ℝ {B | ∃ V ∈ As, B = (ofLists n n V).map ((↑) : ℚ → ℝ)}) →
      ContinuousOn x (Ici 0) → (∀ t, 0 ≤ t → HasDerivWithinAt x (A t *ᵥ x t) (Ici t) t) →
      ∀ t, 0 ≤ t → ‖WithLp.toLp 2 (x t)‖ ≤
        M * Real.exp (-(c.rate * t)) * ‖WithLp.toLp 2 (x 0)‖ := by
  obtain ⟨M, hM⟩ := exists_norm_le_exp_of_posDef (posSemidef_of_check h).2.1 (c.rate : ℝ)
  exact ⟨M, fun A x hA hc hx => hM A x (fun t ht => posSemidef_of_mem_convexHull h (hA t ht))
    hc hx⟩

/-- **Frozen-parameter stability on the polytope.** If the kernel accepts `c` for `As` and `P`,
every fixed matrix `A` of the convex hull of the vertices gives an exponentially stable
`ẋ = A x`. -/
theorem isExponentiallyStable_of_check (h : c.check n As P = true)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ convexHull ℝ {B | ∃ V ∈ As, B = (ofLists n n V).map ((↑) : ℚ → ℝ)}) :
    (toEuclideanCLM (𝕜 := ℝ) A).IsExponentiallyStable :=
  have ⟨hα, hP, _⟩ := posSemidef_of_check h
  isExponentiallyStable_toEuclideanCLM_of_posSemidef_decay hP (Rat.cast_pos.2 hα)
    (posSemidef_of_mem_convexHull h hA)

end PolytopeLyapunovCert

/-! ### Multi-affine parameter dependence -/

/-! #### Box vertices -/

/-- Whether the lists `lo` and `hi` are the ends of a box in `k` parameters: both have `k`
entries and `lo j ≤ hi j` for every `j`, so that the box is not empty. -/
@[expose] def isBox (k : ℕ) (lo hi : List ℚ) : Bool :=
  lo.length == k && hi.length == k && (lo.zip hi).all fun p => decide (p.1 ≤ p.2)

/-- The ends of an accepted box are ordered coordinatewise. -/
theorem le_of_isBox {k : ℕ} {lo hi : List ℚ} (h : isBox k lo hi = true) (j : Fin k) :
    lo.getD j 0 ≤ hi.getD j 0 := by
  simp only [isBox, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hh⟩, hall⟩ := h
  have hj : (j : ℕ) < (lo.zip hi).length := by simp [hl, hh]
  have hp := hall _ (List.getElem_mem hj)
  rw [List.getElem_zip] at hp
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show (j : ℕ) < lo.length by omega),
    List.getElem?_eq_getElem (show (j : ℕ) < hi.length by omega)]
  exact hp

/-- The vertex of the box `[lo, hi]` selected by `v`: coordinate `j` is `hi j` when `v j` is
`true` and `lo j` otherwise, with lists read with default `false` and `0`. -/
@[expose] def vertexAt {k : ℕ} (lo hi : List ℚ) (v : List Bool) (j : Fin k) : ℚ :=
  if v.getD j false then hi.getD j 0 else lo.getD j 0

/-- A term `(∏_{j ∈ m} θ j) • M` of a matrix depending on `k` parameters `θ`: the monomial `m`,
a list of parameter indices, and the rows of the rational coefficient matrix `M`. An empty
monomial is a constant term. -/
structure MultiaffineTerm (k : ℕ) where
  /-- The monomial `m`: the indices of the parameters whose product multiplies `coeff`. -/
  monomial : List (Fin k)
  /-- The rows of the coefficient matrix `M`. -/
  coeff : List (List ℚ)

/-- A rational matrix depending multi-affinely on `k` real parameters `θ : Fin k → ℝ`:
`A (θ) = ∑ (∏_{j ∈ m} θ j) • M` over its terms (`MultiaffineTerm`), each with a monomial `m` and
the rows of a rational matrix `M`. A monomial with a repeated index is not multi-affine, and
`PolytopeLyapunovCert.checkBox` rejects it. -/
structure MultiaffineRows (k : ℕ) where
  /-- The terms of the sum. -/
  terms : List (MultiaffineTerm k)

namespace MultiaffineRows

variable {k : ℕ}

/-- The real matrix `A (θ) = ∑ (∏_{j ∈ m} θ j) • M`, read as `n × n`. -/
@[expose] noncomputable def toMatrix (F : MultiaffineRows k) (n : ℕ) (θ : Fin k → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (F.terms.map fun t => (t.monomial.map θ).prod • (ofLists n n t.coeff).map ((↑) : ℚ → ℝ)).sum

/-- The rows of `A (θ)` at a rational parameter, as `n` rows of `n` entries, computed by the
kernel. -/
@[expose] def evalRows (F : MultiaffineRows k) (n : ℕ) (θ : Fin k → ℚ) : List (List ℚ) :=
  F.terms.foldr (fun t acc =>
    rowsMap₂ (fun a b => (t.monomial.map θ).prod * a + b) n n t.coeff acc) []

/-- Whether no monomial repeats a parameter, so that `A (θ)` is affine in each parameter. -/
@[expose] def isMultiaffine (F : MultiaffineRows k) : Bool :=
  F.terms.all fun t => decide t.monomial.Nodup

/-- `evalRows` computes `toMatrix` at rational parameters. -/
theorem map_ofLists_evalRows (F : MultiaffineRows k) (n : ℕ) (θ : Fin k → ℚ) :
    (ofLists n n (F.evalRows n θ)).map ((↑) : ℚ → ℝ) = F.toMatrix n fun j => (θ j : ℝ) := by
  rw [evalRows, toMatrix]
  induction F.terms with
  | nil => ext i j; simp [ofLists_apply, ofList_apply]
  | cons t ts ih =>
    rw [List.foldr_cons, List.map_cons, List.sum_cons, ← ih]
    ext i j
    have hc : (((t.monomial.map θ).prod : ℚ) : ℝ) = (t.monomial.map fun j => (θ j : ℝ)).prod := by
      rw [show ((↑) : ℚ → ℝ) = Rat.castHom ℝ from rfl, map_list_prod, List.map_map]
      rfl
    simp only [map_apply, ofLists_rowsMap₂, of_apply, Rat.cast_add, Rat.cast_mul, hc,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private theorem prod_map_update {m : List (Fin k)} (hm : m.Nodup) (θ : Fin k → ℝ) (i : Fin k)
    (x : ℝ) :
    (m.map (update θ i x)).prod = if i ∈ m then x * ((m.erase i).map θ).prod
      else (m.map θ).prod := by
  split_ifs with h
  · rw [← List.prod_map_erase _ h, update_self]
    congr 2
    refine List.map_congr_left fun j hj => update_of_ne ?_ _ _
    exact ((List.Nodup.mem_erase_iff hm).1 hj).1
  · exact congrArg List.prod (List.map_congr_left fun j hj => update_of_ne (by
      rintro rfl; exact h hj) _ _)

/-- A multi-affine matrix is affine in each parameter separately. -/
theorem toMatrix_update (F : MultiaffineRows k) (hF : F.isMultiaffine = true) (n : ℕ)
    (θ : Fin k → ℝ) (i : Fin k) (a b s t : ℝ) (hst : s + t = 1) :
    F.toMatrix n (update θ i (s * a + t * b)) =
      s • F.toMatrix n (update θ i a) + t • F.toMatrix n (update θ i b) := by
  obtain ⟨ts⟩ := F
  simp only [isMultiaffine, List.all_eq_true, decide_eq_true_eq] at hF
  rw [toMatrix, toMatrix, toMatrix]
  induction ts with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, smul_add]
    rw [ih fun v hv => hF v (List.mem_cons_of_mem _ hv), add_add_add_comm]
    congr 1
    rw [prod_map_update (hF u List.mem_cons_self), prod_map_update (hF u List.mem_cons_self),
      prod_map_update (hF u List.mem_cons_self)]
    split_ifs
    · simp only [smul_smul, ← add_smul]
      congr 1
      ring
    · rw [← add_smul, hst, one_smul]

/-- **The box enclosure.** For a multi-affine `F` and every real `θ` in the box
`lo ≤ θ ≤ hi`, the matrix `A (θ)` lies in the convex hull of the corner matrices, computed as
`evalRows` at the vertices `vertexAt lo hi v` for `v` in `BitString.enumList k`. The box may be
empty; `PolytopeLyapunovCert.checkBox` also checks that it is not. -/
theorem toMatrix_mem_convexHull (F : MultiaffineRows k) (hF : F.isMultiaffine = true) (n : ℕ)
    (lo hi : List ℚ) {θ : Fin k → ℝ}
    (hθ : θ ∈ Icc (fun j : Fin k => (lo.getD j 0 : ℝ)) (fun j => (hi.getD j 0 : ℝ))) :
    F.toMatrix n θ ∈ convexHull ℝ {B | ∃ V ∈ (BitString.enumList k).map
      (fun v => F.evalRows n (vertexAt lo hi v)), B = (ofLists n n V).map ((↑) : ℚ → ℝ)} := by
  classical
  refine convexHull_mono ?_ (mem_convexHull_image_of_update_affine
    (fun θ i a b s t _ _ hst => F.toMatrix_update hF n θ i a b s t hst) hθ)
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨_, List.mem_map.2 ⟨List.ofFn fun j => decide (v j = hi.getD j 0), ?_, rfl⟩, ?_⟩
  · exact BitString.mem_enumList.2 List.length_ofFn
  · rw [map_ofLists_evalRows]
    congr 1
    funext j
    have hb : (List.ofFn fun j => decide (v j = (hi.getD j 0 : ℝ))).getD j false =
        decide (v j = hi.getD j 0) := by
      simp [List.getD_eq_getElem?_getD, j.is_lt]
    simp only [vertexAt, hb, decide_eq_true_eq]
    split_ifs with h'
    · exact h'
    · exact (hv j).resolve_right h'

end MultiaffineRows

namespace PolytopeLyapunovCert

variable {c : PolytopeLyapunovCert} {n k : ℕ} {F : MultiaffineRows k} {lo hi : List ℚ}
  {P : List (List ℚ)}

/-- Whether `c` certifies the multi-affine matrix `F` on the box `[lo, hi]`: `lo` and `hi` are
the ends of a nonempty box in `k` parameters (`isBox`), the monomials of `F` repeat no
parameter, and `check` accepts the `2 ^ k` corner matrices, in the order of
`BitString.enumList k`. -/
@[expose] def checkBox (c : PolytopeLyapunovCert) (n : ℕ) (F : MultiaffineRows k)
    (lo hi : List ℚ) (P : List (List ℚ)) : Bool :=
  isBox k lo hi && F.isMultiaffine &&
    c.check n ((BitString.enumList k).map fun v => F.evalRows n (vertexAt lo hi v)) P

/-- **An accepted box is not empty.** If `checkBox` accepts, `lo` and `hi` have `k` entries and
`lo j ≤ hi j` for every `j`; in particular `lo` is a parameter of the box. -/
theorem le_of_checkBox (h : c.checkBox n F lo hi P = true) :
    lo.length = k ∧ hi.length = k ∧ ∀ j : Fin k, lo.getD j 0 ≤ hi.getD j 0 := by
  rw [checkBox, Bool.and_eq_true, Bool.and_eq_true] at h
  have hb := h.1.1
  simp only [isBox, Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨hb.1.1, hb.1.2, le_of_isBox h.1.1⟩

/-- **Quadratic stability on a parameter box.** If the kernel accepts `c` for the multi-affine
`F`, the box `[lo, hi]` and `P`, there is a constant `M` such that, for every parameter path
`θ (·)` that stays in the box at every `t ≥ 0`, however it varies in time, every solution of
`ẋ = A (θ t) x` (continuous on `[0, ∞)`, with right derivative `A (θ t) x (t)` at every `t ≥ 0`)
satisfies `‖x t‖ ≤ M exp (-α t) ‖x 0‖` in the Euclidean norm, for `α = c.rate > 0`. -/
theorem exists_norm_le_exp_of_checkBox (h : c.checkBox n F lo hi P = true) :
    ∃ M : ℝ, ∀ (θ : ℝ → Fin k → ℝ) (x : ℝ → Fin n → ℝ),
      (∀ t, 0 ≤ t → θ t ∈ Icc (fun j : Fin k => (lo.getD j 0 : ℝ)) (fun j => (hi.getD j 0 : ℝ))) →
      ContinuousOn x (Ici 0) →
      (∀ t, 0 ≤ t → HasDerivWithinAt x (F.toMatrix n (θ t) *ᵥ x t) (Ici t) t) →
      ∀ t, 0 ≤ t → ‖WithLp.toLp 2 (x t)‖ ≤
        M * Real.exp (-(c.rate * t)) * ‖WithLp.toLp 2 (x 0)‖ := by
  rw [checkBox, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨M, hM⟩ := exists_norm_le_exp_of_check h.2
  exact ⟨M, fun θ x hθ => hM (fun t => F.toMatrix n (θ t)) x fun t ht =>
    F.toMatrix_mem_convexHull h.1.2 n lo hi (hθ t ht)⟩

/-- **Frozen-parameter stability on a parameter box.** If the kernel accepts `c` for `F`, the box
`[lo, hi]` and `P`, then `ẋ = A (θ) x` is exponentially stable for every fixed `θ` in the box. -/
theorem isExponentiallyStable_of_checkBox (h : c.checkBox n F lo hi P = true) {θ : Fin k → ℝ}
    (hθ : θ ∈ Icc (fun j : Fin k => (lo.getD j 0 : ℝ)) (fun j => (hi.getD j 0 : ℝ))) :
    (toEuclideanCLM (𝕜 := ℝ) (F.toMatrix n θ)).IsExponentiallyStable := by
  rw [checkBox, Bool.and_eq_true, Bool.and_eq_true] at h
  exact isExponentiallyStable_of_check h.2 (F.toMatrix_mem_convexHull h.1.2 n lo hi hθ)

/-- **The decay inequality on a parameter box.** If the kernel accepts `c` for `F`, the box
`[lo, hi]` and `P`, then `A (θ)ᵀ P + P A (θ) + 2 α P ⪯ 0` for every `θ` in the box, with
`α = c.rate`. With bounds on `P`, this gives envelopes with explicit constants (for instance
through `Cslib.LinearAlgebra.DecayInequalities`), where `exists_norm_le_exp_of_checkBox` only
states that a constant exists. -/
theorem posSemidef_of_checkBox (h : c.checkBox n F lo hi P = true) {θ : Fin k → ℝ}
    (hθ : θ ∈ Icc (fun j : Fin k => (lo.getD j 0 : ℝ)) (fun j => (hi.getD j 0 : ℝ))) :
    (-((F.toMatrix n θ)ᵀ * (ofLists n n P).map ((↑) : ℚ → ℝ) +
      (ofLists n n P).map ((↑) : ℚ → ℝ) * F.toMatrix n θ +
        (2 * (c.rate : ℝ)) • (ofLists n n P).map ((↑) : ℚ → ℝ))).PosSemidef := by
  rw [checkBox, Bool.and_eq_true, Bool.and_eq_true] at h
  exact posSemidef_of_mem_convexHull h.2 (F.toMatrix_mem_convexHull h.1.2 n lo hi hθ)

end PolytopeLyapunovCert

/-- **Tolerances in reciprocal coordinates.** A positive component value within a relative
tolerance `t < 1` of its nominal value, `x ∈ [x₀ (1 - t), x₀ (1 + t)]`, has its reciprocal in
`[1 / (x₀ (1 + t)), 1 / (x₀ (1 - t))]`. This turns resistor, capacitor and inductor tolerances
into intervals of conductances and inverse capacitances and inductances. -/
theorem inv_mem_Icc_of_tolerance {x₀ t x : ℝ} (hx₀ : 0 < x₀) (ht : t < 1)
    (hx : x ∈ Icc (x₀ * (1 - t)) (x₀ * (1 + t))) :
    x⁻¹ ∈ Icc (x₀ * (1 + t))⁻¹ (x₀ * (1 - t))⁻¹ := by
  have h₀ : 0 < x₀ * (1 - t) := mul_pos hx₀ (by linarith)
  exact ⟨inv_anti₀ (h₀.trans_le hx.1) hx.2, inv_anti₀ h₀ hx.1⟩

end Cslib.LinearAlgebra
