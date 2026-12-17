/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.WittQuadratic.Basic
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# É. Cartan (1938) & J. Dieudonné's (1948) Householder Reflection Theorem

Proves that every orthogonal matrix `Gᵀ A G = A` over a field of characteristic `≠ 2` factors as a
product of `k ≤ n` Householder reflections with `G.det = (-1)^k`, handling the unipotent Siegel
case (`(G - 1)^2 = 0`, `Even n`, `det G = 1`, including `O^+(4, 𝔽_3)`), together with sharpness at
`-1` (`n ≤ k`).

## Main results

* `Cslib.LinearAlgebra.WittAndCartanDieudonne.cartan_dieudonne_reflections`: every `A`-orthogonal
  matrix `G` factors into `k ≤ n` Householder reflections with `G.det = (-1)^k`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.cartan_dieudonne_neg_one_sharp`: any Householder
  factorization of `-1` requires at least `n` reflections (even for singular symmetric `A`).

## Implementation notes

* `det_one_add_sq_zero` proves `(1 + N).det = 1` whenever `N * N = 0` by splitting
  `K^n = ker N ⊕ U` via `Submodule.prodEquivOfIsCompl` and `Module.Basis.prod`, putting `1 + N`
  in upper-triangular block form `fromBlocks 1 _ 0 1`.
* `siegel_unipotent_of_orth` packages the four Case-C properties into a private `Prop`-valued
  structure `SiegelUnipotent` (`sq_zero`, `det_eq_one`, `range_isotropic`,
  `orthCompl_range_eq_ker`).
* `cartan_dieudonne_of_fixed_anisotropic` factors out the Case-A descent to `v₀⊥`, keeping the main
  induction in `cartan_dieudonne_reflections` focused on the Case A / B / C dichotomy.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.WittAndCartanDieudonne

universe u

section CartanDieudonne

variable {K : Type u} [Field K]

/-- If `N² = 0`, then `1 + N` is unipotent with determinant `1`. -/
private theorem det_one_add_sq_zero {n : ℕ} {N : Matrix (Fin n) (Fin n) K} (hN2 : N * N = 0) :
    (1 + N).det = 1 := by
  let W : Submodule K (Fin n → K) := LinearMap.ker N.mulVecLin
  obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl W
  let bW := Module.finBasis K W
  let bU := Module.finBasis K U
  let e : (W × U) ≃ₗ[K] (Fin n → K) := Submodule.prodEquivOfIsCompl W U hcompl
  let b : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K U)) K (Fin n → K) :=
    (bW.prod bU).map e
  have hb_inl : ∀ i, b (Sum.inl i) ∈ W := by
    intro i
    have hval : b (Sum.inl i) = (bW i).val := by simp [b, e]
    rw [hval]
    exact (bW i).property
  have hN_into_W : ∀ x, N.mulVec x ∈ W := by
    intro x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hN2, Matrix.zero_mulVec]
  -- In basis `b`, `1 + N` is block upper-triangular with identity diagonal blocks.
  have hblock : LinearMap.toMatrix b b (1 + N).mulVecLin =
      Matrix.fromBlocks 1
        (Matrix.of fun i j => b.repr (N.mulVec (b (Sum.inr j))) (Sum.inl i)) 0 1 := by
    ext t s
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.one_mulVec,
      map_add, b.repr_self]
    cases s with
    | inl i =>
      have hNi : N.mulVec (b (Sum.inl i)) = 0 := LinearMap.mem_ker.mp (hb_inl i)
      rw [hNi, map_zero, add_zero, Finsupp.single_apply]
      cases t with
      | inl i' =>
        by_cases h : i' = i
        · subst h
          simp
        · simp [h]
      | inr j' => simp
    | inr j =>
      have hNj_W : N.mulVec (b (Sum.inr j)) ∈ W := hN_into_W (b (Sum.inr j))
      have hNj_inr : ∀ j', b.repr (N.mulVec (b (Sum.inr j))) (Sum.inr j') = 0 := by
        intro j'
        have hpair : e (⟨N.mulVec (b (Sum.inr j)), hNj_W⟩, 0) = N.mulVec (b (Sum.inr j)) := by
          simp [e]
        have hsymm : e.symm (N.mulVec (b (Sum.inr j))) =
            (⟨N.mulVec (b (Sum.inr j)), hNj_W⟩, 0) :=
          e.injective (by rw [e.apply_symm_apply, hpair])
        change ((bW.prod bU).repr (e.symm (N.mulVec (b (Sum.inr j))))) (Sum.inr j') = 0
        rw [hsymm]
        simp
      cases t with
      | inl i' => simp
      | inr j' =>
        rw [add_apply, hNj_inr j', add_zero, Finsupp.single_apply]
        by_cases h : j' = j
        · subst h
          simp
        · simp [h]
  rw [← Matrix.det_mulVecLin, ← LinearMap.det_toMatrix b, hblock, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, mul_one]

/-- Structural properties of a Case-C unipotent Siegel orthogonal transformation. -/
private structure SiegelUnipotent {n : ℕ} (A H : Matrix (Fin n) (Fin n) K) : Prop where
  sq_zero : (H - 1) * (H - 1) = 0
  det_eq_one : H.det = 1
  range_isotropic : IsTotallyIsotropicSubspace A (LinearMap.range (H - 1).mulVecLin)
  orthCompl_range_eq_ker :
    orthCompl A (LinearMap.range (H - 1).mulVecLin) = LinearMap.ker (H - 1).mulVecLin

/-- If an orthogonal matrix `H` maps every anisotropic vector `x` to an isotropic displacement
`H x - x`, then `H` is unipotent Siegel (`(H - 1)^2 = 0`, `det H = 1`, `range(H - 1)` totally
isotropic, and `range(H - 1)⊥ = ker(H - 1)`). -/
private theorem siegel_unipotent_of_orth (h2 : (2 : K) ≠ 0) {n : ℕ}
    {A H : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hH : H.transpose * A * H = A)
    (hnoB : ∀ x : Fin n → K, symmQuad A x ≠ 0 → symmQuad A (H.mulVec x - x) = 0) :
    SiegelUnipotent A H := by
  have hH_det_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr fun h0 =>
    hAdet.ne_zero (by simpa [h0, Matrix.det_mul] using (congrArg Matrix.det hH).symm)
  have hH_pair : ∀ x y, symmPair A (H.mulVec x) (H.mulVec y) = symmPair A x y := fun x y => by
    rw [← symmPair_conj, hH]
  -- Step 1: extend `symmQuad A (H x - x) = 0` from anisotropic vectors to all vectors `x`.
  have hall_iso : ∀ x : Fin n → K, symmQuad A (H.mulVec x - x) = 0 := by
    intro x
    by_cases hxq : symmQuad A x = 0
    · by_contra hne
      set c : K := symmPair A (H.mulVec x) x
      have hHx_q : symmQuad A (H.mulVec x) = 0 := by rw [← symmQuad_conj, hH, hxq]
      have hH2x_q : symmQuad A (H.mulVec (H.mulVec x)) = 0 := by rw [← symmQuad_conj, hH, hHx_q]
      have hc_ne : c ≠ 0 := fun hc0 => hne <| by
        rw [symmQuad_sub hA, hHx_q, hxq]
        change 0 - 2 * c + 0 = 0
        rw [hc0]
        ring
      have hv1_q : symmQuad A (x + H.mulVec x) ≠ 0 := by
        rw [symmQuad_add hA, hxq, hHx_q, symmPair_comm hA x (H.mulVec x)]
        change 0 + 2 * c + 0 ≠ 0
        rw [zero_add, add_zero]
        exact mul_ne_zero h2 hc_ne
      have h1 := hnoB (x + H.mulVec x) hv1_q
      have hdiff1 : H.mulVec (x + H.mulVec x) - (x + H.mulVec x) = H.mulVec (H.mulVec x) - x := by
        rw [Matrix.mulVec_add]
        abel
      rw [hdiff1, symmQuad_sub hA, hH2x_q, hxq] at h1
      have hH2x_x : symmPair A (H.mulVec (H.mulVec x)) x = 0 :=
        (mul_eq_zero.mp (by linear_combination h1 :
          -2 * symmPair A (H.mulVec (H.mulVec x)) x = 0)).resolve_left (neg_ne_zero.mpr h2)
      have hv2_q : symmQuad A (x - H.mulVec x) ≠ 0 := by
        rw [symmQuad_sub hA, hxq, hHx_q, symmPair_comm hA x (H.mulVec x)]
        change 0 - 2 * c + 0 ≠ 0
        rw [zero_sub, add_zero, neg_ne_zero]
        exact mul_ne_zero h2 hc_ne
      have h2' := hnoB (x - H.mulVec x) hv2_q
      have hdiff2 : H.mulVec (x - H.mulVec x) - (x - H.mulVec x) =
          (2 : K) • H.mulVec x - (x + H.mulVec (H.mulVec x)) := by
        rw [Matrix.mulVec_sub, two_smul]
        abel
      rw [hdiff2, symmQuad_sub hA, symmQuad_smul, hHx_q, symmQuad_add hA, hxq, hH2x_q,
        symmPair_comm hA x (H.mulVec (H.mulVec x)), hH2x_x, symmPair_smul_left, symmPair_add_right,
        symmPair_comm hA (H.mulVec x) (H.mulVec (H.mulVec x)), hH_pair (H.mulVec x) x] at h2'
      have h8c : (-8 : K) * c = 0 := by
        change (2 * 2 * 0 - 2 * (2 * (c + c)) + (0 + 2 * 0 + 0)) = 0 at h2'
        linear_combination h2'
      have hneg8 : (-8 : K) ≠ 0 := by
        have h8eq : (-8 : K) = -(2 * (2 * 2)) := by norm_num
        rw [h8eq]
        exact neg_ne_zero.mpr (mul_ne_zero h2 (mul_ne_zero h2 h2))
      exact hc_ne ((mul_eq_zero.mp h8c).resolve_left hneg8)
    · exact hnoB x hxq
  -- Step 2: deduce `range(H - 1)` is totally isotropic and `range(H - 1)⊥ = ker(H - 1)`.
  let W : Submodule K (Fin n → K) := LinearMap.range (H - 1).mulVecLin
  have hW_iso : IsTotallyIsotropicSubspace A W :=
    isTotallyIsotropic_of_symmQuad_eq_zero h2 hA fun _ ⟨x, hx⟩ => by
      rw [← hx, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
      exact hall_iso x
  have hW_perp_eq : orthCompl A W = LinearMap.ker (H - 1).mulVecLin := by
    ext u
    rw [mem_orthCompl, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
    constructor
    · intro hu
      have h0 : ∀ y, symmPair A (H.mulVec u - u) y = 0 := by
        intro y
        have h1 := hu ((H - 1).mulVec (H⁻¹.mulVec y)) ⟨H⁻¹.mulVec y, rfl⟩
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv H hH_det_unit, Matrix.one_mulVec] at h1
        have hHinv : symmPair A (H.mulVec u) y = symmPair A u (H⁻¹.mulVec y) := by
          have hp := hH_pair u (H⁻¹.mulVec y)
          rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH_det_unit,
            Matrix.one_mulVec] at hp
        rw [symmPair_sub_left, hHinv, ← symmPair_sub_right, ← neg_sub y (H⁻¹.mulVec y),
          symmPair_neg_right, h1, neg_zero]
      have hAu : A.mulVec (H.mulVec u - u) = 0 := by
        ext i
        have hi := h0 (Pi.single i 1)
        rwa [symmPair, hA.dotProduct_mulVec_comm, single_dotProduct, one_mul] at hi
      have hdiff := congrArg A⁻¹.mulVec hAu
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    · rintro hu _ ⟨z, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, symmPair_sub_right,
        ← hH_pair u z, hu, sub_self]
  -- Step 3: conclude `(H - 1)^2 = 0` and `H.det = 1`.
  have hN2 : (H - 1) * (H - 1) = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    have hmem : (H - 1).mulVec (Pi.single j 1) ∈ orthCompl A W :=
      fun y hy => hW_iso _ ⟨Pi.single j 1, rfl⟩ y hy
    rw [hW_perp_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
    exact hmem
  have hH_det_one : H.det = 1 := by
    have hsplit : H = 1 + (H - 1) := by abel
    rw [hsplit]
    exact det_one_add_sq_zero hN2
  exact ⟨hN2, hH_det_one, hW_iso, hW_perp_eq⟩

private theorem list_prod_householderRefl_det {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) {k : ℕ}
    (v : Fin k → Fin n → K) (hv : ∀ i : Fin k, symmQuad A (v i) ≠ 0) :
    (((List.finRange k).map fun i => householderRefl A (v i)).prod).det = (-1 : K) ^ k := by
  have hlist : ∀ l : List (Fin k),
      ((l.map fun i => householderRefl A (v i)).prod).det = (-1 : K) ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, Matrix.det_mul, householderRefl_det hA (hv i), ih,
        List.length_cons, pow_succ']
  simpa [List.length_finRange] using hlist (List.finRange k)

private theorem householderRefl_cons_prod {n : ℕ}
    {A H : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) {u : Fin n → K}
    (hu : symmQuad A u ≠ 0) {k : ℕ} {v : Fin k → Fin n → K}
    (hv : ∀ i : Fin k, symmQuad A (v i) ≠ 0)
    (hprod : householderRefl A u * H =
      ((List.finRange k).map fun i => householderRefl A (v i)).prod) :
    (∀ i : Fin (k + 1), symmQuad A ((Fin.cons u v : Fin (k + 1) → Fin n → K) i) ≠ 0) ∧
    H = ((List.finRange (k + 1)).map fun i =>
      householderRefl A ((Fin.cons u v : Fin (k + 1) → Fin n → K) i)).prod ∧
    H.det = (-1 : K) ^ (k + 1) := by
  let v' : Fin (k + 1) → Fin n → K := Fin.cons u v
  have hv' : ∀ i : Fin (k + 1), symmQuad A (v' i) ≠ 0 := Fin.cases hu hv
  have hH : H = ((List.finRange (k + 1)).map fun i => householderRefl A (v' i)).prod := by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    have hmap : ((List.finRange k).map ((fun i => householderRefl A (v' i)) ∘ Fin.succ)) =
        (List.finRange k).map (fun i => householderRefl A (v i)) := rfl
    rw [hmap, ← hprod]
    dsimp only [v']
    rw [Fin.cons_zero, ← Matrix.mul_assoc, householderRefl_mul_self hA hu, Matrix.one_mul]
  exact ⟨hv', hH, hH ▸ list_prod_householderRefl_det hA _ hv'⟩

/-- Case-A descent for Cartan–Dieudonné: if an `A`-orthogonal matrix `H` fixes an anisotropic vector
`v₀`, then restricting to `v₀⊥` yields an `n × n` nondegenerate symmetric pair `(A', H')` whose
Householder factorizations lift directly to `H`. -/
private theorem cartan_dieudonne_of_fixed_anisotropic {n : ℕ}
    (ih : ∀ {A' G' : Matrix (Fin n) (Fin n) K}, A'.IsSymm → IsUnit A'.det →
      G'.transpose * A' * G' = A' →
      ∃ (k : ℕ) (v : Fin k → Fin n → K),
        k ≤ n ∧ (∀ i : Fin k, symmQuad A' (v i) ≠ 0) ∧
        G' = ((List.finRange k).map fun i => householderRefl A' (v i)).prod ∧
        G'.det = (-1 : K) ^ k)
    {A H : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hH : H.transpose * A * H = A)
    {v₀ : Fin (n + 1) → K} (hv₀ : symmQuad A v₀ ≠ 0) (hHv₀ : H.mulVec v₀ = v₀) :
    ∃ (k : ℕ) (v : Fin k → Fin (n + 1) → K),
      k ≤ n ∧ (∀ i : Fin k, symmQuad A (v i) ≠ 0) ∧
      H = ((List.finRange k).map fun i => householderRefl A (v i)).prod ∧
      H.det = (-1 : K) ^ k := by
  let V₀ : Submodule K (Fin (n + 1) → K) := Submodule.span K {v₀}
  let P : Submodule K (Fin (n + 1) → K) := orthCompl A V₀
  have hv₀_ne : v₀ ≠ 0 := fun h0 => hv₀ (by simp [h0, symmQuad, symmPair])
  have hV₀_dim : Module.finrank K V₀ = 1 := finrank_span_singleton hv₀_ne
  have hP_dim : Module.finrank K P = n := by
    have hdim : Module.finrank K P + Module.finrank K V₀ = n + 1 := finrank_orthCompl hA hAdet V₀
    omega
  have hV₀_rad : V₀ ⊓ P = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxV, hxP⟩
    rcases Submodule.mem_span_singleton.mp hxV with ⟨c, rfl⟩
    have h0 := hxP v₀ (Submodule.subset_span (Set.mem_singleton v₀))
    rw [symmPair_smul_left] at h0
    rcases mul_eq_zero.mp h0 with rfl | hq
    · simp
    · exact absurd hq hv₀
  have hsup : V₀ ⊔ P = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq V₀ P
    rw [hV₀_rad, finrank_bot, add_zero, hV₀_dim, hP_dim] at h
    rw [h, Module.finrank_fin_fun, add_comm]
  -- Restrict `A` and `H` to the `n`-dimensional hyperplane `P = v₀⊥`.
  let bP : Module.Basis (Fin n) K P := (Module.finBasis K P).reindex (finCongr hP_dim)
  let φ : (Fin n → K) →ₗ[K] (Fin (n + 1) → K) := P.subtype.comp bP.equivFun.symm.toLinearMap
  let B : Matrix (Fin (n + 1)) (Fin n) K := LinearMap.toMatrix' φ
  let A' : Matrix (Fin n) (Fin n) K := B.transpose * A * B
  have hB_mulVec : ∀ u, B.mulVec u = φ u := fun u => by
    rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
  have hA'_symm : A'.IsSymm := isSymm_conj hA B
  have hφ_pair : ∀ u y, symmPair A (φ u) (φ y) = symmPair A' u y := fun u y => by
    rw [← hB_mulVec u, ← hB_mulVec y, symmPair_conj]
  have hφ_quad : ∀ u, symmQuad A (φ u) = symmQuad A' u := fun u => hφ_pair u u
  have hA'_det : IsUnit A'.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨u, hu0, hAu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hP_orth : ∀ b ∈ P, symmPair A b (φ u) = 0 := fun b hb => by
      have hb_eq : b = φ (bP.equivFun ⟨b, hb⟩) :=
        congrArg Subtype.val (bP.equivFun.symm_apply_apply ⟨b, hb⟩).symm
      rw [hb_eq, hφ_pair, symmPair, hAu, dotProduct_zero]
    have hv₀_orth : symmPair A v₀ (φ u) = 0 :=
      (symmPair_comm hA _ _).trans
        ((bP.equivFun.symm u).property v₀ (Submodule.subset_span (Set.mem_singleton v₀)))
    have hAφu : A.mulVec (φ u) = 0 := by
      ext i
      have hmem : Pi.single i (1 : K) ∈ V₀ ⊔ P := hsup ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hmem with ⟨v, hv, b, hb, hvb⟩
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      have h0 : symmPair A (Pi.single i 1) (φ u) = 0 := by
        rw [← hvb, symmPair_add_left, symmPair_smul_left, hv₀_orth, mul_zero,
          hP_orth b hb, add_zero]
      simpa [symmPair, single_dotProduct] using h0
    have hφu0 : φ u = 0 := by
      have hmul := congrArg A⁻¹.mulVec hAφu
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
    exact hu0 ((LinearEquiv.map_eq_zero_iff bP.equivFun.symm).mp (Subtype.ext hφu0))
  have hHP : ∀ p ∈ P, H.mulVec p ∈ P := by
    intro p hp x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [symmPair_smul_right, ← hHv₀, ← symmPair_conj, hH, hp v₀
      (Submodule.subset_span (Set.mem_singleton v₀)), mul_zero]
  let h_res : P →ₗ[K] P := H.mulVecLin.restrict hHP
  let H' : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix bP bP h_res
  have hH'_mulVec : ∀ u, H.mulVec (φ u) = φ (H'.mulVec u) := fun u => by
    have h := LinearMap.toMatrix_mulVec_repr bP bP h_res (bP.equivFun.symm u)
    change H'.mulVec (bP.equivFun (bP.equivFun.symm u)) =
      bP.equivFun (h_res (bP.equivFun.symm u)) at h
    rw [bP.equivFun.apply_symm_apply] at h
    have h' := congrArg bP.equivFun.symm h.symm
    rw [bP.equivFun.symm_apply_apply] at h'
    exact congrArg Subtype.val h'
  have hH'_orth : H'.transpose * A' * H' = A' := by
    ext i j
    rw [← symmPair_single (H'.transpose * A' * H') i j, symmPair_conj, ← hφ_pair,
      ← hH'_mulVec, ← hH'_mulVec, ← symmPair_conj, hH, hφ_pair, symmPair_single]
  -- Apply the induction hypothesis to `(A', H')` and lift the reflections back along `φ`.
  obtain ⟨k, w, hk_le, hw_ne, hH'_prod, _⟩ := ih hA'_symm hA'_det hH'_orth
  let v : Fin k → Fin (n + 1) → K := fun i => φ (w i)
  have hv_ne : ∀ i : Fin k, symmQuad A (v i) ≠ 0 := fun i => by
    dsimp only [v]
    rw [hφ_quad]
    exact hw_ne i
  have horth_v₀ : ∀ u, symmPair A (φ u) v₀ = 0 := fun u =>
    (bP.equivFun.symm u).property v₀ (Submodule.subset_span (Set.mem_singleton v₀))
  have hrefl_compat : ∀ u y,
      (householderRefl A (φ u)).mulVec (φ y) = φ ((householderRefl A' u).mulVec y) := by
    intro u y
    rw [mulVec_householderRefl hA, mulVec_householderRefl hA'_symm, hφ_quad, hφ_pair,
      map_sub, map_smul]
  have hlist : ∀ l : List (Fin k),
      ((l.map fun i => householderRefl A (v i)).prod).mulVec v₀ = v₀ ∧
      ∀ x, ((l.map fun i => householderRefl A (v i)).prod).mulVec (φ x) =
        φ (((l.map fun i => householderRefl A' (w i)).prod).mulVec x) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ihl =>
      simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ihl.1, ihl.2]
      refine ⟨householderRefl_mulVec_of_orth hA (horth_v₀ (w i)), fun x => hrefl_compat (w i) _⟩
  obtain ⟨hP_v₀, hP_φ⟩ := hlist (List.finRange k)
  have hH_eq : H = ((List.finRange k).map fun i => householderRefl A (v i)).prod := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have hmem : Pi.single j (1 : K) ∈ V₀ ⊔ P := hsup ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, p, hp, hap⟩
    rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
    have hp_eq : p = φ (bP.equivFun ⟨p, hp⟩) :=
      congrArg Subtype.val (bP.equivFun.symm_apply_apply ⟨p, hp⟩).symm
    rw [← hap, hp_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hHv₀, hP_v₀, hH'_mulVec, hP_φ, ← hH'_prod]
  exact ⟨k, v, hk_le, hv_ne, hH_eq, hH_eq ▸ list_prod_householderRefl_det hA v hv_ne⟩

/-- **É. Cartan (1938) & J. Dieudonné's (1948) Reflection Theorem**: every orthogonal matrix
`Gᵀ A G = A` over any field with `(2 : K) ≠ 0` is a product of `k ≤ n` Householder reflections
with `G.det = (-1)^k` (covering all Case-C unipotent Siegel elements over `𝔽_3`). -/
theorem cartan_dieudonne_reflections (h2 : (2 : K) ≠ 0) {n : ℕ}
    {A G : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (hG : G.transpose * A * G = A) :
    ∃ (k : ℕ) (v : Fin k → Fin n → K),
      k ≤ n ∧
      (∀ i : Fin k, symmQuad A (v i) ≠ 0) ∧
      G = ((List.finRange k).map fun i => householderRefl A (v i)).prod ∧
      G.det = (-1 : K) ^ k := by
  induction n with
  | zero =>
    refine ⟨0, Fin.elim0, le_rfl, fun i => i.elim0, ?_, ?_⟩
    · ext i
      exact i.elim0
    · simp [Matrix.det_isEmpty]
  | succ n ih =>
    -- Case A/B combined: `H` fixes an anisotropic vector or moves one by an anisotropic difference.
    have hcaseAB : ∀ (H : Matrix (Fin (n + 1)) (Fin (n + 1)) K),
        H.transpose * A * H = A →
        (∃ v₀ : Fin (n + 1) → K, symmQuad A v₀ ≠ 0 ∧ H.mulVec v₀ = v₀) ∨
        (∃ v₀ : Fin (n + 1) → K, symmQuad A v₀ ≠ 0 ∧ symmQuad A (H.mulVec v₀ - v₀) ≠ 0) →
        ∃ (k : ℕ) (v : Fin k → Fin (n + 1) → K),
          k ≤ n + 1 ∧ (∀ i : Fin k, symmQuad A (v i) ≠ 0) ∧
          H = ((List.finRange k).map fun i => householderRefl A (v i)).prod ∧
          H.det = (-1 : K) ^ k := by
      intro H hH hAB
      rcases hAB with ⟨v₀, hv₀, hfix⟩ | ⟨v₀, hv₀, hsub⟩
      · obtain ⟨k, v, hk, hv, heq, hdet⟩ :=
          cartan_dieudonne_of_fixed_anisotropic ih hA hAdet hH hv₀ hfix
        exact ⟨k, v, by omega, hv, heq, hdet⟩
      · let u := H.mulVec v₀ - v₀
        have hq : symmQuad A (H.mulVec v₀) = symmQuad A v₀ := by rw [← symmQuad_conj, hH]
        have hRu : (householderRefl A u).mulVec (H.mulVec v₀) = v₀ :=
          householderRefl_sub_mulVec hA hq hsub
        let H' := householderRefl A u * H
        have hH'_orth : H'.transpose * A * H' = A := (householderRefl_mul_conj hA hsub).trans hH
        have hH'_fix : H'.mulVec v₀ = v₀ := by
          dsimp only [H']
          rw [← Matrix.mulVec_mulVec]
          exact hRu
        obtain ⟨k, v, hk, hv, hH'_eq, _⟩ :=
          cartan_dieudonne_of_fixed_anisotropic ih hA hAdet hH'_orth hv₀ hH'_fix
        obtain ⟨hv', hprod, hdet⟩ := householderRefl_cons_prod hA hsub hv hH'_eq
        exact ⟨k + 1, Fin.cons u v, by omega, hv', hprod, hdet⟩
    by_cases hAB :
        (∃ v₀ : Fin (n + 1) → K, symmQuad A v₀ ≠ 0 ∧ G.mulVec v₀ = v₀) ∨
        (∃ v₀ : Fin (n + 1) → K, symmQuad A v₀ ≠ 0 ∧ symmQuad A (G.mulVec v₀ - v₀) ≠ 0)
    · exact hcaseAB G hG hAB
    · push Not at hAB
      obtain ⟨hnoA, hnoB⟩ := hAB
      -- Case C (unipotent Siegel): `(G - 1)^2 = 0`, `Even (n + 1)`, and `G.det = 1`.
      have hS := siegel_unipotent_of_orth h2 hA hAdet hG hnoB
      let W : Submodule K (Fin (n + 1) → K) := LinearMap.range (G - 1).mulVecLin
      have hW_eq_perp : W = orthCompl A W := by
        apply le_antisymm hS.range_isotropic
        conv_rhs => rw [← orthCompl_orthCompl hA hAdet W]
        refine isTotallyIsotropic_of_symmQuad_eq_zero h2 hA fun z hz => by
          by_contra hq
          refine hnoA z hq ?_
          rwa [hS.orthCompl_range_eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
            Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz
      have hEven : Even (n + 1) := by
        have hdim := finrank_orthCompl hA hAdet W
        rw [← hW_eq_perp] at hdim
        exact ⟨Module.finrank K W, by omega⟩
      have hex_aniso : ∃ v₀ : Fin (n + 1) → K, symmQuad A v₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hA0 : A = 0 := symm_eq_of_symmQuad_eq h2 hA Matrix.isSymm_zero
          fun x => (hall x).trans (by simp [symmQuad, symmPair])
        exact hAdet.ne_zero (hA0 ▸ Matrix.det_zero)
      obtain ⟨v₀, hv₀⟩ := hex_aniso
      -- Pre-multiply by a reflection `R_{v₀}` to flip `det` to `-1`, forcing Case A/B in odd `k'`.
      let G' := householderRefl A v₀ * G
      have hG'_orth : G'.transpose * A * G' = A := (householderRefl_mul_conj hA hv₀).trans hG
      have hG'_det : G'.det = -1 := by
        dsimp only [G']
        rw [Matrix.det_mul, householderRefl_det hA hv₀, hS.det_eq_one, mul_one]
      have hG'_AB :
          (∃ v₁ : Fin (n + 1) → K, symmQuad A v₁ ≠ 0 ∧ G'.mulVec v₁ = v₁) ∨
          (∃ v₁ : Fin (n + 1) → K, symmQuad A v₁ ≠ 0 ∧ symmQuad A (G'.mulVec v₁ - v₁) ≠ 0) := by
        by_contra hnot
        push Not at hnot
        have hS' := siegel_unipotent_of_orth h2 hA hAdet hG'_orth hnot.2
        exact h2 (by linear_combination hS'.det_eq_one.symm.trans hG'_det)
      obtain ⟨k', v', hk'_le, hv'_ne, hG'_prod, hG'_det_pow⟩ := hcaseAB G' hG'_orth hG'_AB
      have hk'_odd : Odd k' := by
        rw [Nat.odd_iff]
        by_contra hne
        have hev : Even k' := Nat.even_iff.mpr (by omega)
        rw [hG'_det, hev.neg_one_pow] at hG'_det_pow
        exact h2 (by linear_combination -hG'_det_pow)
      have hk'_lt : k' + 1 ≤ n + 1 := by
        obtain ⟨a, ha⟩ := hEven
        obtain ⟨b, hb⟩ := hk'_odd
        omega
      obtain ⟨hv_ne, hG_eq, hG_det⟩ := householderRefl_cons_prod hA hv₀ hv'_ne hG'_prod
      exact ⟨k' + 1, Fin.cons v₀ v', hk'_lt, hv_ne, hG_eq, hG_det⟩

/-- Sharpness of Cartan–Dieudonné at `-1`: every factorization of `-1` as a product of Householder
reflections uses at least `n` reflections (even for singular symmetric `A`). -/
theorem cartan_dieudonne_neg_one_sharp (h2 : (2 : K) ≠ 0) {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    (v : Fin k → Fin n → K) (_hv : ∀ i : Fin k, symmQuad A (v i) ≠ 0)
    (heq : (-1 : Matrix (Fin n) (Fin n) K) =
      ((List.finRange k).map fun i => householderRefl A (v i)).prod) :
    n ≤ k := by
  let φ : Fin k → (Fin n → K) →ₗ[K] K := fun i =>
    { toFun := fun x => symmPair A (v i) x
      map_add' := fun x y => symmPair_add_right A (v i) x y
      map_smul' := fun c x => by simp [symmPair_smul_right] }
  have hcodim : ∀ l : List (Fin k),
      n ≤ Module.finrank K ((⨅ i ∈ l, LinearMap.ker (φ i)) : Submodule K (Fin n → K)) +
        l.length := by
    intro l
    induction l with
    | nil =>
      have htop : ((⨅ i ∈ ([] : List (Fin k)), LinearMap.ker (φ i)) :
          Submodule K (Fin n → K)) = ⊤ := by simp
      rw [htop, finrank_top, Module.finrank_fin_fun, List.length_nil, add_zero]
    | cons i l ih =>
      rw [List.length_cons]
      have hinf : ((⨅ j ∈ (i :: l), LinearMap.ker (φ j)) : Submodule K (Fin n → K)) =
          LinearMap.ker (φ i) ⊓ (⨅ j ∈ l, LinearMap.ker (φ j)) := by
        simp [iInf_or, iInf_inf_eq]
      rw [hinf]
      have hdim_ker : n ≤ Module.finrank K (LinearMap.ker (φ i)) + 1 := by
        have hr := LinearMap.finrank_range_add_finrank_ker (φ i)
        have hle1 : Module.finrank K (LinearMap.range (φ i)) ≤ 1 := by
          have h := Submodule.finrank_le (LinearMap.range (φ i))
          simpa using h
        rw [Module.finrank_fin_fun] at hr
        omega
      let Lsub : Submodule K (Fin n → K) := ⨅ j ∈ l, LinearMap.ker (φ j)
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (φ i)) Lsub
      have hsup_le : Module.finrank K ((LinearMap.ker (φ i) ⊔ Lsub : Submodule K (Fin n → K))) ≤
          n := by
        have h := Submodule.finrank_le (LinearMap.ker (φ i) ⊔ Lsub)
        rwa [Module.finrank_fin_fun] at h
      change n ≤ Module.finrank K Lsub + l.length at ih
      change n ≤ Module.finrank K ((LinearMap.ker (φ i) ⊓ Lsub : Submodule K (Fin n → K))) +
        (l.length + 1)
      omega
  set K₀ : Submodule K (Fin n → K) := ⨅ i ∈ List.finRange k, LinearMap.ker (φ i)
  have hK₀_bot : K₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hfix : ∀ l : List (Fin k), (∀ i ∈ l, x ∈ LinearMap.ker (φ i)) →
        ((l.map fun i => householderRefl A (v i)).prod).mulVec x = x := by
      intro l hl
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
          ih (fun j hj => hl j (List.mem_cons_of_mem i hj))]
        exact householderRefl_mulVec_of_orth hA (LinearMap.mem_ker.mp (hl i List.mem_cons_self))
    have hprod_x : (((List.finRange k).map fun i => householderRefl A (v i)).prod).mulVec x = x :=
      hfix (List.finRange k) fun i hi => by
        have hmem := (Submodule.mem_iInf _).mp hx i
        exact (Submodule.mem_iInf _).mp hmem hi
    rw [← heq, Matrix.neg_mulVec, Matrix.one_mulVec] at hprod_x
    have h2x : (2 : K) • x = 0 := by
      rw [two_smul]
      linear_combination -hprod_x
    exact (smul_eq_zero.mp h2x).resolve_left h2
  have hbound := hcodim (List.finRange k)
  change n ≤ Module.finrank K K₀ + (List.finRange k).length at hbound
  rw [hK₀_bot, finrank_bot, zero_add, List.length_finRange] at hbound
  exact hbound

end CartanDieudonne

end Cslib.LinearAlgebra.WittAndCartanDieudonne
