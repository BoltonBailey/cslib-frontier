/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Clipping
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.SupportRecovery
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signed Circuit Minors, Priced Envelopes, and Box-Separation Geometry

This module formalizes the circuit-minor and priced-envelope geometry from Section 2 of
[OpenAI2026StronglyPolynomialLP]:

1. **Bordered column selection** (`exists_circuit_columns`, `exists_nonsingular_column_extension`):
   every minimal-support witness positive at `i` is uniquely recovered (up to scale) by signed
   full-height bordered determinants `circuitMinor D J`, and every nonsingular prefix extends by
   a new pivot column.
2. **Compressed circuit family and priced envelopes** (`circuitEnvelope`, `circuitCost`,
   `pricedVector`, `compressedCircuitFamily`, `fullCircuitFamily`): any coordinate within `2` of
   the minimum priced circuit cost admits a priced circuit witness in `[0, 1] ^ ι` attaining at
   least `1 / 4` at that coordinate (`exists_priced_circuit_witness`), and the active set of
   `circuitEnvelope` equals the exact set of coordinates admitting a nonnegative row-space witness
   (`fullCircuitEnvelope_pos_iff`).
3. **Dual exclusion** (`dual_witness_excludes_small_residual`): a dual witness in the test box
   with small projection rules out any primal test-box point with small residual.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.circuitMinor`: signed determinant of
  `D` on `k` fixed columns bordered by `j`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.circuitEnvelope`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.circuitCost`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.pricedVector`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.squareLength`: circuit envelope,
  hidden logarithmic cost, priced rescaling, and squared Euclidean length.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.signedCircuit`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.circuitCodes`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.compressedCircuitFamily`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.fullCircuitFamily`: finite family of
  compressed nonnegative circuit representatives.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_circuit_columns`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_nonsingular_column_extension`:
  nonsingular bordered minor selection and pivot extension.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_nonnegative_circuitMinor`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.almostOrthogonal_circuitMinor`:
  full-height signed-minor representation and clipped almost-orthogonality.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_priced_circuit_witness`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.dual_witness_excludes_small_residual`:
  priced test-box witnesses and symmetric-projector exclusion.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.circuitEnvelope_pos_iff_rowSpan_witness`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.circuitCost_mem_Icc`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.fullCircuitEnvelope_pos_iff`:
  active-set and cost-range characterization for compressed circuits.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP], Section 2
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Geometry.{Basic,ColumnBasis,Circuits,CircuitFamily}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Finset Matrix Submodule SignType
open scoped BigOperators Matrix

section ColumnSelection

/-- If the rows of `D` restricted to `{i} ∪ {j | x j = 0}` distinguish all linear combinations,
then `k` distinct zero coordinates of `x` together with `i` form a nonsingular minor. -/
theorem exists_circuit_columns {K ι : Type*} [Field K] [Finite ι] {k : ℕ}
    (D : Matrix (Fin (k + 1)) ι K) (i : ι) (x : ι → K)
    (hx : x ∈ span K (Set.range D.row)) (hxi : x i ≠ 0)
    (hker : ∀ u : Fin (k + 1) → K, (u ᵥ* D) i = 0 →
      (∀ j, x j = 0 → (u ᵥ* D) j = 0) → u = 0) :
    ∃ J : Fin k → ι, Function.Injective J ∧ (∀ q, x (J q) = 0) ∧
      (D.submatrix id (Fin.lastCases i J)).det ≠ 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let T : Set ι := {j | j = i ∨ x j = 0}
  have hi : i ∈ T := Or.inl rfl
  let A := D.submatrix id (Subtype.val : T → ι)
  have hA : Function.Injective A.vecMul := by
    change Function.Injective A.vecMulLinear
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    exact hker u (congrFun hu ⟨i, hi⟩) fun j hj => congrFun hu ⟨j, Or.inr hj⟩
  have himage (s : Set ι) : Set.range (fun j : s => D.col j.val) = D.col '' s := by
    ext v; simp
  have hT : span K (D.col '' T) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := (Matrix.vecMul_injective_iff.mp hA).rank_matrix
    rw [← A.finrank_span_range_col] at h
    change Module.finrank K (span K (Set.range (fun j : T => D.col j.val))) = _ at h
    rw [← himage T, Module.finrank_fintype_fun_eq_card]
    exact h
  have hcol : D.col i ≠ 0 := by
    obtain ⟨w, hw⟩ := (show x ∈ LinearMap.range D.vecMulLinear by rwa [range_vecMulLinear])
    intro h
    apply hxi
    rw [← hw]
    change w ⬝ᵥ D.col i = 0
    rw [h, dotProduct_zero]
  have hli : LinearIndepOn K D.col {i} := (linearIndepOn_singleton_iff K).mpr hcol
  have hsub : {i} ⊆ T := Set.singleton_subset_iff.mpr hi
  let B := hli.extend hsub
  have hB : LinearIndepOn K D.col B := hli.linearIndepOn_extend hsub
  have hBspan : span K (D.col '' B) = ⊤ := (hli.span_image_extend_eq_span_image hsub).trans hT
  have hcard : Fintype.card B = k + 1 := by
    have h := finrank_span_eq_card hB.linearIndependent
    rw [himage, hBspan] at h
    simpa using h.symm
  let b : B := ⟨i, hli.subset_extend hsub (Set.mem_singleton i)⟩
  let e : Fin (k + 1) ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  let p := e.trans (Equiv.swap (e (Fin.last k)) b)
  have hlast : p (Fin.last k) = b := by simp [p]
  let J : Fin k → ι := fun q => (p q.castSucc).val
  have hJ : Fin.lastCases i J = fun q => (p q).val := by
    funext q
    refine Fin.lastCases ?_ (fun j => ?_) q
    · simp [hlast, b]
    · simp [J]
  refine ⟨J, Subtype.val_injective.comp (p.injective.comp (Fin.castSucc_injective k)), ?_, ?_⟩
  · intro q
    rcases hli.extend_subset hsub (p q.castSucc).property with he | he
    · have hsame : p q.castSucc = p (Fin.last k) := by rw [hlast]; exact Subtype.ext he
      exact (Fin.ne_of_lt (Fin.castSucc_lt_last q) (p.injective hsame)).elim
    · exact he
  · apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.linearIndependent_col_iff_isUnit.mp
    rw [hJ]
    exact hB.linearIndependent.comp p p.injective

/-- Any nonsingular `k × k` prefix minor extends by a new column `j ∉ range J` to a nonsingular
`(k + 1) × (k + 1)` minor whenever the `k + 1` rows of `D` are linearly independent. -/
theorem exists_nonsingular_column_extension {K ι : Type*} [Field K] [Finite ι] {k : ℕ}
    (D : Matrix (Fin (k + 1)) ι K) (J : Fin k → ι) (hD : LinearIndependent K D.row)
    (hJ : (D.submatrix Fin.castSucc J).det ≠ 0) :
    ∃ j : ι, j ∉ Set.range J ∧ (D.submatrix id (Fin.lastCases j J)).det ≠ 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let v := D.col ∘ J
  have hv : LinearIndependent K v := by
    let restrictRows : (Fin (k + 1) → K) →ₗ[K] (Fin k → K) :=
      LinearMap.pi fun r => LinearMap.proj r.castSucc
    apply LinearIndependent.of_comp restrictRows
    exact Matrix.linearIndependent_cols_of_det_ne_zero hJ
  have hspan : span K (Set.range D.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [D.finrank_span_range_col, hD.rank_matrix, Module.finrank_fintype_fun_eq_card]
  have hproper : span K (Set.range v) ≠ ⊤ := by
    intro ht
    have h := finrank_span_eq_card hv
    rw [ht] at h
    simp at h
  obtain ⟨j, hj⟩ : ∃ j, D.col j ∉ span K (Set.range v) := by
    by_contra h
    push Not at h
    apply hproper
    apply top_unique
    rw [← hspan]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
  refine ⟨j, ?_, ?_⟩
  · rintro ⟨q, rfl⟩
    exact hj (Submodule.subset_span (Set.mem_range_self q))
  · have hs : (D.submatrix id (Fin.lastCases j J)).col = Fin.snoc v (D.col j) := by
      funext q
      refine Fin.lastCases ?_ (fun r => ?_) q
      · funext a; simp [Matrix.col, Matrix.submatrix]
      · funext a; simp [Matrix.col, Matrix.submatrix, v, Function.comp_def]
    apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.linearIndependent_col_iff_isUnit.mp
    rw [hs]
    exact linearIndependent_finSnoc.mpr ⟨hv, hj⟩

end ColumnSelection

section SignedMinors

variable {K ι : Type*} {k : ℕ}

/-- Signed `(k + 1) × (k + 1)` determinant formed by bordering columns `J` with column `j`. -/
@[expose] def circuitMinor [CommRing K] (D : Matrix (Fin (k + 1)) ι K) (J : Fin k → ι) (j : ι) :
    K :=
  (D.submatrix id (Fin.lastCases j J)).det

/-- Cofactor expansion showing `circuitMinor D J` is an explicit linear combination of the rows
of `D`. -/
theorem circuitMinor_eq_vecMul [CommRing K] (D : Matrix (Fin (k + 1)) ι K) (J : Fin k → ι) :
    circuitMinor D J = (fun r : Fin (k + 1) =>
      (-1 : K) ^ (r.val + k) * (D.submatrix r.succAbove J).det) ᵥ* D := by
  classical
  funext j
  rw [circuitMinor, Matrix.det_succ_column _ (Fin.last k)]
  simp only [Fin.val_last, Matrix.submatrix_apply, id_eq, Fin.lastCases_last,
    Matrix.submatrix_submatrix, Function.comp_def, Fin.succAbove_last, Fin.lastCases_castSucc,
    Matrix.vecMul, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Every `circuitMinor D J` lies in the row span of `D`. -/
theorem circuitMinor_mem_rowSpan [CommRing K] (D : Matrix (Fin (k + 1)) ι K) (J : Fin k → ι) :
    circuitMinor D J ∈ span K (Set.range D.row) := by
  rw [← range_vecMulLinear, circuitMinor_eq_vecMul]
  exact ⟨_, rfl⟩

/-- `circuitMinor D J` vanishes on every column in `J`. -/
@[simp]
theorem circuitMinor_of_mem_columns [CommRing K] (D : Matrix (Fin (k + 1)) ι K)
    (J : Fin k → ι) (u : Fin k) : circuitMinor D J (J u) = 0 := by
  apply Matrix.det_zero_of_column_eq (Fin.ne_of_lt (Fin.castSucc_lt_last u))
  intro r
  simp

/-- Taking a row prefix preserves membership in the ambient row span of `D`. -/
theorem circuitMinor_rowPrefix_mem_rowSpan [CommRing K] {ρ : Type*} (D : Matrix ρ ι K)
    (rows : Fin (k + 1) → ρ) (J : Fin k → ι) :
    circuitMinor (D.submatrix rows id) J ∈ span K (Set.range D.row) := by
  apply Submodule.span_mono (s := Set.range (D.submatrix rows id).row) _
    (circuitMinor_mem_rowSpan _ J)
  rintro _ ⟨r, rfl⟩
  exact ⟨rows r, rfl⟩

private theorem eq_of_restrict_columns [Field K] (D : Matrix (Fin (k + 1)) ι K)
    (cols : Fin (k + 1) → ι) {x y : ι → K} (hx : x ∈ span K (Set.range D.row))
    (hy : y ∈ span K (Set.range D.row)) (hcols : (D.submatrix id cols).det ≠ 0)
    (hxy : ∀ t, x (cols t) = y (cols t)) : x = y := by
  rw [← range_vecMulLinear] at hx hy
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have h : (u ᵥ* (D.submatrix id cols)) = v ᵥ* (D.submatrix id cols) := funext hxy
  have huv := (Matrix.vecMul_injective_iff.mpr
    (Matrix.linearIndependent_rows_of_det_ne_zero hcols)) h
  rw [huv]

/-- Any row-space vector vanishing on `J` is a scalar multiple of `circuitMinor D J` whenever
`circuitMinor D J i ≠ 0`. -/
theorem eq_smul_circuitMinor [Field K] (D : Matrix (Fin (k + 1)) ι K) (J : Fin k → ι)
    (i : ι) (x : ι → K) (hx : x ∈ span K (Set.range D.row)) (hz : ∀ t, x (J t) = 0)
    (hi : circuitMinor D J i ≠ 0) : x = (x i / circuitMinor D J i) • circuitMinor D J := by
  let cols : Fin (k + 1) → ι := Fin.lastCases (motive := fun _ => ι) i J
  refine eq_of_restrict_columns D cols hx
    (Submodule.smul_mem _ (x i / circuitMinor D J i) (circuitMinor_mem_rowSpan D J))
    (show (D.submatrix id cols).det ≠ 0 from hi) ?_
  intro t
  refine Fin.lastCases ?_ (fun u => ?_) t
  · simp [cols, hi]
  · simp [cols, hz]

/-- Either `circuitMinor D J` or its negation is nonnegative and positive at `i`. -/
theorem circuitMinor_or_neg_nonnegative [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : Matrix (Fin (k + 1)) ι K) (J : Fin k → ι) (i : ι) (x : ι → K)
    (hx : x ∈ span K (Set.range D.row)) (hpos : 0 ≤ x) (hxi : 0 < x i)
    (hz : ∀ t, x (J t) = 0) (hi : circuitMinor D J i ≠ 0) :
    (0 ≤ circuitMinor D J ∧ 0 < circuitMinor D J i) ∨
      (0 ≤ -(circuitMinor D J) ∧ 0 < -circuitMinor D J i) := by
  have hx' := eq_smul_circuitMinor D J i x hx hz hi
  rcases lt_or_gt_of_ne hi with hi | hi
  · right
    refine ⟨fun j => ?_, neg_pos.mpr hi⟩
    have hj := hpos j
    rw [congrFun hx' j] at hj
    change 0 ≤ (x i / circuitMinor D J i) * circuitMinor D J j at hj
    exact neg_nonneg.mpr (nonpos_of_mul_nonneg_right hj (div_neg_of_pos_of_neg hxi hi))
  · left
    refine ⟨fun j => ?_, hi⟩
    have hj := hpos j
    rw [congrFun hx' j] at hj
    change 0 ≤ (x i / circuitMinor D J i) * circuitMinor D J j at hj
    exact nonneg_of_mul_nonneg_right hj (div_pos hxi hi)

/-- Vectors in the row spaces of orthogonal matrices (`D * Eᵀ = 0`) have zero dot product. -/
theorem rowSpan_dot_eq_zero [CommRing K] [Fintype ι] {ρ σ : Type*} [Finite ρ] [Finite σ]
    (D : Matrix ρ ι K) (E : Matrix σ ι K) (hDE : D * Eᵀ = 0) {x y : ι → K}
    (hx : x ∈ span K (Set.range D.row)) (hy : y ∈ span K (Set.range E.row)) : x ⬝ᵥ y = 0 := by
  let : Fintype ρ := Fintype.ofFinite ρ
  let : Fintype σ := Fintype.ofFinite σ
  rw [← range_vecMulLinear] at hx hy
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  change (u ᵥ* D) ⬝ᵥ (v ᵥ* E) = 0
  rw [← E.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hDE,
    Matrix.zero_mulVec, dotProduct_zero]

/-- Prefix circuit minors from orthogonal matrices are orthogonal. -/
theorem circuitMinor_dot_eq_zero [CommRing K] [Fintype ι] {ρ σ : Type*}
    [Finite ρ] [Finite σ] {l : ℕ} (D : Matrix ρ ι K) (E : Matrix σ ι K)
    (hDE : D * Eᵀ = 0) (dr : Fin (k + 1) → ρ) (er : Fin (l + 1) → σ)
    (J : Fin k → ι) (L : Fin l → ι) :
    circuitMinor (D.submatrix dr id) J ⬝ᵥ circuitMinor (E.submatrix er id) L = 0 :=
  rowSpan_dot_eq_zero D E hDE (circuitMinor_rowPrefix_mem_rowSpan D dr J)
    (circuitMinor_rowPrefix_mem_rowSpan E er L)

/-- Every nonnegative row-space witness positive at `i` is represented (with support inclusion) by
a full-height signed circuit minor `± circuitMinor D J`. -/
theorem exists_nonnegative_circuitMinor [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Finite ι] (D : Matrix (Fin (k + 1)) ι K) (hD : LinearIndependent K D.row)
    (i : ι) {x : ι → K} (hx : x ∈ span K (Set.range D.row)) (hx0 : 0 ≤ x) (hxi : 0 < x i) :
    ∃ J : Fin k → ι, Function.Injective J ∧
      (∀ j, x j = 0 → circuitMinor D J j = 0) ∧
      ((0 ≤ circuitMinor D J ∧ 0 < circuitMinor D J i) ∨
        (0 ≤ -(circuitMinor D J) ∧ 0 < -circuitMinor D J i)) := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨c, hc, hc0, hci, hxc, hline⟩ := exists_witness_support_line _ i hx hx0 hxi
  have hci' : 0 < c i := hci.symm ▸ hxi
  have hker (u : Fin (k + 1) → K) (hui : (u ᵥ* D) i = 0)
      (huz : ∀ j, c j = 0 → (u ᵥ* D) j = 0) : u = 0 := by
    have hu : u ᵥ* D ∈ span K (Set.range D.row) := by
      rw [← range_vecMulLinear]
      exact ⟨u, rfl⟩
    have hv := hline (u ᵥ* D) hu huz
    rw [hui, zero_div, zero_smul] at hv
    apply Matrix.vecMul_injective_iff.mpr hD
    simpa using hv
  obtain ⟨J, hJ, hz, hi⟩ := exists_circuit_columns D i c hc hci'.ne' hker
  have hf := eq_smul_circuitMinor D J i c hc hz hi
  refine ⟨J, hJ, ?_, circuitMinor_or_neg_nonnegative D J i c hc hc0 hci' hz hi⟩
  intro j hj
  have heq := congrFun hf j
  change c j = (c i / circuitMinor D J i) * circuitMinor D J j at heq
  exact (mul_eq_zero.mp ((hxc j hj).symm.trans heq).symm).resolve_left (div_ne_zero hci'.ne' hi)

/-- Almost-orthogonality of compressed signed prefix circuit minors from orthogonal matrices. -/
theorem almostOrthogonal_circuitMinor {ι κ ρ σ : Type*}
    [Fintype ι] [Fintype κ] [Finite ρ] [Finite σ] {k l : ℕ}
    (D : Matrix ρ ι ℝ) (E : Matrix σ ι ℝ) (hDE : D * Eᵀ = 0)
    (dr : Fin (k + 1) → ρ) (er : Fin (l + 1) → σ) (J : Fin k → ι) (L : Fin l → ι)
    (u : ∀ i, circuitMinor (D.submatrix dr id) J i ≠ 0 → κ)
    (v : ∀ i, circuitMinor (E.submatrix er id) L i ≠ 0 → κ)
    (ell f : κ → ℝ) (price : ι → ℝ) (B : ℝ) (hB : 2 ≤ B)
    (hu : ∀ i h, ell (u i h) = Real.logb 2 |circuitMinor (D.submatrix dr id) J i|)
    (hv : ∀ i h, ell (v i h) = Real.logb 2 |circuitMinor (E.submatrix er id) L i|)
    (hclip : ∀ z : κ → ℤ, (∑ i, |(z i : ℝ)|) ≤ 4 →
      |clip B (intForm z f) - clip B (intForm z ell)| ≤ (2 : ℝ) ^ (-B)) :
    let a := circuitMinor (D.submatrix dr id) J
    let b := circuitMinor (E.submatrix er id) L
    |∑ i, normalizedMinorRow a (assignedMinorLogs a u f) price i *
      normalizedMinorRow b (assignedMinorLogs b v f) (-price) i| ≤
      8 * Fintype.card ι * (2 : ℝ) ^ (-B) :=
  almostOrthogonal_of_minor_assignment _ _ price u v ell f B hB
    (circuitMinor_dot_eq_zero D E hDE dr er J L) hu hv hclip

end SignedMinors

section PricedEnvelope

variable {ι : Type*}

/-- Coordinatewise maximum over a finite family `C` of circuit representatives, floored at `0`. -/
@[expose] noncomputable def circuitEnvelope (C : Finset (ι → ℝ)) (i : ι) : ℝ :=
  open Classical in
  (insert 0 (C.image (fun c => c i))).max' (insert_nonempty _ _)

/-- `circuitEnvelope` is everywhere nonnegative. -/
theorem circuitEnvelope_nonneg (C : Finset (ι → ℝ)) (i : ι) :
    0 ≤ circuitEnvelope C i := by
  classical
  exact le_max' _ _ (mem_insert_self _ _)

/-- Every member of `C` is coordinatewise bounded above by `circuitEnvelope C`. -/
theorem le_circuitEnvelope {C : Finset (ι → ℝ)} {c : ι → ℝ} (hc : c ∈ C) (i : ι) :
    c i ≤ circuitEnvelope C i := by
  classical
  exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (fun d : ι → ℝ => d i) hc))

/-- Any strictly positive envelope value is attained by a member `c ∈ C`. -/
theorem circuitEnvelope_attained {C : Finset (ι → ℝ)} {i : ι} (h : 0 < circuitEnvelope C i) :
    ∃ c ∈ C, c i = circuitEnvelope C i := by
  classical
  have hm : circuitEnvelope C i ∈ insert 0 (C.image (fun c => c i)) := max'_mem _ _
  exact mem_image.mp ((mem_insert.mp hm).resolve_left (ne_of_gt h))

/-- Hidden logarithmic cost `-log₂ (circuitEnvelope C i)` on active coordinates. -/
@[expose] noncomputable def circuitCost (C : Finset (ι → ℝ)) (i : ι) : ℝ :=
  -Real.logb 2 (circuitEnvelope C i)

/-- Coordinatewise price rescaling `2 ^ (-t i) * c i`. -/
@[expose] noncomputable def pricedVector (t c : ι → ℝ) (i : ι) : ℝ :=
  (2 : ℝ) ^ (-t i) * c i

private theorem priced_envelope_eq {C : Finset (ι → ℝ)} (t : ι → ℝ) {i : ι}
    (hi : 0 < circuitEnvelope C i) :
    pricedVector t (circuitEnvelope C) i = (2 : ℝ) ^ (-(circuitCost C i + t i)) := by
  rw [pricedVector, neg_add_rev, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  simp [circuitCost, Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hi]

/-- Any active coordinate within `2` of the least priced active cost attains at least `1 / 4` of
the maximum rescaled entry of some representative `c ∈ C`. -/
theorem exists_priced_circuit_witness [Finite ι]
    {C : Finset (ι → ℝ)} (hC : ∀ c ∈ C, ∀ j, 0 ≤ c j)
    (t : ι → ℝ) (i : ι) (hi : 0 < circuitEnvelope C i)
    (hnear : ∀ j, 0 < circuitEnvelope C j →
      circuitCost C i + t i ≤ circuitCost C j + t j + 2) :
    ∃ c ∈ C, ∃ k, 0 < pricedVector t c k ∧
        (∀ j, 0 ≤ pricedVector t c j / pricedVector t c k ∧
          pricedVector t c j / pricedVector t c k ≤ 1) ∧
        1 / 4 ≤ pricedVector t c i / pricedVector t c k := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨c, hc, hci⟩ := circuitEnvelope_attained hi
  have hci' : pricedVector t c i = pricedVector t (circuitEnvelope C) i := by
    simp [pricedVector, hci]
  have hn j : 0 ≤ pricedVector t c j :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hC c hc j)
  have hp : 0 < pricedVector t c i :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (hci.symm ▸ hi)
  obtain ⟨k, _, hk⟩ := univ.exists_max_image (pricedVector t c) ⟨i, mem_univ _⟩
  have hkp : 0 < pricedVector t c k := hp.trans_le (hk i (mem_univ _))
  refine ⟨c, hc, k, hkp, fun j => ⟨div_nonneg (hn j) hkp.le,
    (div_le_one hkp).mpr (hk j (mem_univ _))⟩, (le_div_iff₀ hkp).mpr ?_⟩
  have hck : 0 < c k := pos_of_mul_pos_right hkp (Real.rpow_nonneg (by norm_num) _)
  have hen := hck.trans_le (le_circuitEnvelope hc k)
  have hcomp : pricedVector t c k ≤ 4 * pricedVector t c i := by
    calc
      pricedVector t c k ≤ pricedVector t (circuitEnvelope C) k :=
        mul_le_mul_of_nonneg_left (le_circuitEnvelope hc k) (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-(circuitCost C k + t k)) := priced_envelope_eq t hen
      _ ≤ (2 : ℝ) ^ (2 + -(circuitCost C i + t i)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hnear k hen])
      _ = 4 * pricedVector t c i := by
        rw [hci', priced_envelope_eq t hi, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
  linarith

/-- Squared Euclidean norm `∑ j, x j ^ 2`. -/
@[expose] def squareLength [Fintype ι] (x : ι → ℝ) : ℝ := ∑ j, x j ^ 2

/-- Every coordinate magnitude is bounded by `r` when `squareLength x ≤ r ^ 2`. -/
theorem abs_coordinate_le_of_squareLength_le [Fintype ι] {x : ι → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hx : squareLength x ≤ r ^ 2) (j : ι) : |x j| ≤ r := by
  classical
  have h : x j ^ 2 ≤ squareLength x :=
    single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg (x k)) (mem_univ j)
  nlinarith [sq_abs (x j), abs_nonneg (x j)]

/-- **Dual exclusion for symmetric projectors**: if a test-box witness `y` has `‖P y‖₂ ≤ τ` and
`2 * |ι| * τ < 1 / 16`, then no test-box vector `z` can satisfy `‖z - P z‖₂ ≤ τ`. -/
theorem dual_witness_excludes_small_residual [Fintype ι]
    (P : Matrix ι ι ℝ) (hP : P.IsSymm) (i : ι) (τ : ℝ) (hτ : 0 ≤ τ)
    (hsmall : 2 * (Fintype.card ι : ℝ) * τ < 1 / 16)
    {y z : ι → ℝ} (hy : ∀ j, 0 ≤ y j ∧ y j ≤ 1) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (hyi : 1 / 4 ≤ y i) (hzi : 1 / 4 ≤ z i)
    (hpy : squareLength (P *ᵥ y) ≤ τ ^ 2) :
    ¬ squareLength (z - P *ᵥ z) ≤ τ ^ 2 := by
  classical
  intro hpz
  have hl : 1 / 16 ≤ z ⬝ᵥ y := by
    calc
      1 / 16 = (1 / 4 : ℝ) * (1 / 4) := by norm_num
      _ ≤ z i * y i := mul_le_mul hzi hyi (by norm_num) (hz i).1
      _ ≤ z ⬝ᵥ y := single_le_sum (f := fun j => z j * y j)
        (fun j _ => mul_nonneg (hz j).1 (hy j).1) (mem_univ i)
  have bounded (a b : ι → ℝ) (ha : ∀ j, |a j| ≤ τ) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) :
      a ⬝ᵥ b ≤ (Fintype.card ι : ℝ) * τ := by
    calc
      a ⬝ᵥ b ≤ ∑ _j : ι, τ := sum_le_sum (fun j _ => by
        calc
          a j * b j ≤ τ * b j := mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (ha j)) (hb j).1
          _ ≤ τ * 1 := mul_le_mul_of_nonneg_left (hb j).2 hτ
          _ = τ := mul_one _)
      _ = _ := by simp
  have heq : z ⬝ᵥ (P *ᵥ y) = (P *ᵥ z) ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.eq]
  have h₁ := bounded (P *ᵥ y) z (abs_coordinate_le_of_squareLength_le hτ hpy) hz
  have h₂ := bounded (z - P *ᵥ z) y (abs_coordinate_le_of_squareLength_le hτ hpz) hy
  rw [dotProduct_comm (P *ᵥ y), heq] at h₁
  rw [sub_dotProduct] at h₂
  linarith

end PricedEnvelope

section CompressedCircuitFamily

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- Oriented full-height signed circuit minor indexed by fixed columns and a sign bit. -/
@[expose] noncomputable def signedCircuit (D : Matrix (Fin (k + 1)) ι ℝ)
    (code : (Fin k → ι) × Bool) : ι → ℝ :=
  if code.2 then -(circuitMinor D code.1) else circuitMinor D code.1

/-- Finite set of codes producing nonzero, nonnegative full-height circuit minors of `D`. -/
@[expose] noncomputable def circuitCodes (D : Matrix (Fin (k + 1)) ι ℝ) :
    Finset ((Fin k → ι) × Bool) :=
  open Classical in
  Finset.univ.filter fun code => Function.Injective code.1 ∧
    0 ≤ signedCircuit D code ∧ signedCircuit D code ≠ 0

@[simp]
theorem mem_circuitCodes {D : Matrix (Fin (k + 1)) ι ℝ} {code : (Fin k → ι) × Bool} :
    code ∈ circuitCodes D ↔ Function.Injective code.1 ∧
      0 ≤ signedCircuit D code ∧ signedCircuit D code ≠ 0 := by
  classical
  simp [circuitCodes]

/-- Finite family of zero-price compressed and `ℓ_∞`-normalized nonnegative circuits of `D`. -/
@[expose] noncomputable def compressedCircuitFamily (D : Matrix (Fin (k + 1)) ι ℝ)
    (f : (Fin k → ι) → ι → ℝ) : Finset (ι → ℝ) :=
  open Classical in
  (circuitCodes D).image fun code => normalizedMinorRow (signedCircuit D code) (f code.1) 0

@[simp]
theorem mem_compressedCircuitFamily {D : Matrix (Fin (k + 1)) ι ℝ}
    {f : (Fin k → ι) → ι → ℝ} {x : ι → ℝ} : x ∈ compressedCircuitFamily D f ↔
    ∃ code ∈ circuitCodes D, normalizedMinorRow (signedCircuit D code) (f code.1) 0 = x := by
  classical
  simp [compressedCircuitFamily]

omit [Fintype ι] in
private lemma pricedMinorRow_nonnegative {x : ι → ℝ} (h : 0 ≤ x) (f t : ι → ℝ) :
    0 ≤ pricedMinorRow x f t := by
  intro i
  rcases (h i).eq_or_lt with hi | hi
  · simp [pricedMinorRow, ← hi]
  · simp [pricedMinorRow, sign_pos hi, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma normalizedMinorRow_pos_iff {x : ι → ℝ} (h : 0 ≤ x) (f t : ι → ℝ) (i : ι) :
    0 < normalizedMinorRow x f t i ↔ 0 < x i := by
  rcases (h i).eq_or_lt with hi | hi
  · simp [normalizedMinorRow, pricedMinorRow, ← hi]
  · have hp : 0 < pricedMinorRow x f t i := by
      simp [pricedMinorRow, sign_pos hi, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hn : 0 < ‖pricedMinorRow x f t‖ := norm_pos_iff.mpr (fun hz => hp.ne' (congrFun hz i))
    exact iff_of_true (mul_pos (inv_pos.mpr hn) hp) hi

/-- Every member of `compressedCircuitFamily D f` lies in `[0, 1] ^ ι`. -/
theorem compressedCircuitFamily_unitCube {D : Matrix (Fin (k + 1)) ι ℝ}
    {f : (Fin k → ι) → ι → ℝ} {x : ι → ℝ} (hx : x ∈ compressedCircuitFamily D f) (i : ι) :
    0 ≤ x i ∧ x i ≤ 1 := by
  obtain ⟨code, hc, rfl⟩ := mem_compressedCircuitFamily.mp hx
  exact ⟨mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (pricedMinorRow_nonnegative (mem_circuitCodes.mp hc).2.1 _ _ i),
    (le_abs_self _).trans (abs_normalizedMinorRow_le_one _ _ _ _)⟩

/-- The active coordinates of `compressedCircuitFamily D f` are precisely those admitting a
nonnegative row-space witness positive there, independently of the minor-log assignment `f`. -/
theorem circuitEnvelope_pos_iff_rowSpan_witness (D : Matrix (Fin (k + 1)) ι ℝ)
    (hD : LinearIndependent ℝ D.row) (f : (Fin k → ι) → ι → ℝ) (i : ι) :
    0 < circuitEnvelope (compressedCircuitFamily D f) i ↔
      ∃ x ∈ span ℝ (Set.range D.row), 0 ≤ x ∧ 0 < x i := by
  constructor
  · intro h
    obtain ⟨x, hx, hxi⟩ := circuitEnvelope_attained h
    obtain ⟨code, hc, rfl⟩ := mem_compressedCircuitFamily.mp hx
    have hc0 := (mem_circuitCodes.mp hc).2.1
    refine ⟨signedCircuit D code, ?_, hc0,
      (normalizedMinorRow_pos_iff hc0 _ _ i).mp (hxi.symm ▸ h)⟩
    unfold signedCircuit
    split
    · exact Submodule.neg_mem _ (circuitMinor_mem_rowSpan _ _)
    · exact circuitMinor_mem_rowSpan _ _
  · rintro ⟨x, hxW, hx0, hxi⟩
    obtain ⟨J, hJ, _, hor⟩ := exists_nonnegative_circuitMinor D hD i hxW hx0 hxi
    have lift (code : (Fin k → ι) × Bool) (hJ : Function.Injective code.1)
        (hc0 : 0 ≤ signedCircuit D code) (hp : 0 < signedCircuit D code i) :
        0 < circuitEnvelope (compressedCircuitFamily D f) i := by
      have hc : code ∈ circuitCodes D :=
        mem_circuitCodes.mpr ⟨hJ, hc0, fun hz => hp.ne' (congrFun hz i)⟩
      exact ((normalizedMinorRow_pos_iff hc0 _ _ i).mpr hp).trans_le
        (le_circuitEnvelope (mem_compressedCircuitFamily.mpr ⟨code, hc, rfl⟩) i)
    rcases hor with ⟨hc, hp⟩ | ⟨hc, hp⟩
    · exact lift (J, false) hJ hc hp
    · exact lift (J, true) hJ hc hp

private theorem normalizedMinorRow_lower {x f : ι → ℝ} {F : ℝ} (hx : 0 ≤ x)
    (hb : ∀ j, x j ≠ 0 → |f j| ≤ F) (i : ι) (hi : 0 < x i) :
    (2 : ℝ) ^ (-(2 * F)) ≤ normalizedMinorRow x f 0 i := by
  let a := pricedMinorRow x f (0 : ι → ℝ)
  have ai (j : ι) (hj : 0 < x j) : a j = (2 : ℝ) ^ (f j) := by
    simp [a, pricedMinorRow, sign_pos hj]
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr fun hzero => by
    have heq : (2 : ℝ) ^ (f i) = 0 := (ai i hi).symm.trans (congrFun hzero i)
    exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne' heq
  have hmax : ‖a‖ ≤ (2 : ℝ) ^ F := by
    apply (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by norm_num) _)).mpr
    intro j
    rcases (hx j).eq_or_lt with hj | hj
    · simp [a, pricedMinorRow, ← hj, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · rw [ai j hj, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (abs_le.mp (hb j hj.ne')).2
  have hmin := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (abs_le.mp (hb i hi.ne')).1
  change (2 : ℝ) ^ (-(2 * F)) ≤ ‖a‖⁻¹ * a i
  rw [mul_comm (‖a‖⁻¹) (a i), ← div_eq_mul_inv, le_div_iff₀ hn, ai i hi]
  calc
    (2 : ℝ) ^ (-(2 * F)) * ‖a‖ ≤ 2 ^ (-(2 * F)) * 2 ^ F := by gcongr
    _ = (2 : ℝ) ^ (-F) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (f i) := hmin

/-- Bounded minor logarithms `|f J j| ≤ F` confine every active circuit cost to `[0, 2 * F]`. -/
theorem circuitCost_mem_Icc (D : Matrix (Fin (k + 1)) ι ℝ) (f : (Fin k → ι) → ι → ℝ)
    {F : ℝ} (hb : ∀ J j, circuitMinor D J j ≠ 0 → |f J j| ≤ F) (i : ι)
    (hpos : 0 < circuitEnvelope (compressedCircuitFamily D f) i) :
    circuitCost (compressedCircuitFamily D f) i ∈ Set.Icc 0 (2 * F) := by
  obtain ⟨x, hx, hxi⟩ := circuitEnvelope_attained hpos
  have hupper := (compressedCircuitFamily_unitCube hx i).2
  obtain ⟨c, hc, rfl⟩ := mem_compressedCircuitFamily.mp hx
  have hc0 := (mem_circuitCodes.mp hc).2.1
  have hci := (normalizedMinorRow_pos_iff hc0 _ _ i).mp (hxi.symm ▸ hpos)
  have hbf (j : ι) (hj : signedCircuit D c j ≠ 0) : |f c.1 j| ≤ F := by
    apply hb
    intro heq
    apply hj
    unfold signedCircuit
    split <;> simp [heq]
  have hlower := normalizedMinorRow_lower hc0 hbf i hci
  rw [hxi] at hupper hlower
  constructor
  · exact neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hpos.le hupper)
  · exact neg_le.mp ((Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos).2 hlower)

/-- Compressed circuit family handling both positive rank `r = k + 1` and zero rank `r = 0`. -/
@[expose] noncomputable def fullCircuitFamily (r : ℕ) :
    Matrix (Fin r) ι ℝ → ((Fin (r - 1) → ι) → ι → ℝ) → Finset (ι → ℝ) :=
  match r with
  | 0 => fun _ _ => ∅
  | _ + 1 => compressedCircuitFamily

/-- Active-set characterization for `fullCircuitFamily` covering arbitrary rank `r ≥ 0`. -/
theorem fullCircuitEnvelope_pos_iff {r : ℕ} (D : Matrix (Fin r) ι ℝ)
    (hD : LinearIndependent ℝ D.row) (f : (Fin (r - 1) → ι) → ι → ℝ) (i : ι) :
    0 < circuitEnvelope (fullCircuitFamily r D f) i ↔
      ∃ x ∈ span ℝ (Set.range D.row), 0 ≤ x ∧ 0 < x i := by
  cases r with
  | zero => simp [fullCircuitFamily, circuitEnvelope]
  | succ k => exact circuitEnvelope_pos_iff_rowSpan_witness D hD f i

end CompressedCircuitFamily

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
