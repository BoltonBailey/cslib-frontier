/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Strategic.Correlated
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.NumberTheory.Real.Irrational
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.LinearAlgebra.Matrix.VertexExtremePoints
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-player irrational Nash equilibria and non-vertex correlated equilibria

While every finite two-player game with rational payoffs admits a rational mixed Nash equilibrium
(see `CslibFrontier.GameTheory.Bimatrix.RationalVertex`), multiplayer games with three or more
players and integer payoffs can have only irrational Nash equilibria ([Papadimitriou2007],
Section 2.1.1, p. 31, citing Nash's 1951 three-player poker example without printing its payoffs).
Moreover, for any finite game with rational costs, every extreme point (vertex) of its
correlated-equilibrium polytope has all rational coordinates, so any Nash equilibrium with an
irrational product-distribution weight fails to be an extreme point of the correlated-equilibrium
polytope ([Papadimitriou2007], Section 2.7.1, pp. 47–48, contrasting with Theorem 2.5 for
nondegenerate two-player games).

This module formalizes both the general rational-polytope vertex principle and an explicit minimal
three-player `2 × 2 × 2` integer-cost witness `irrationalThreePlayerGame : CostGame (Fin 3)
(fun _ => Bool)` (an original minimal witness illustrating the phenomenon of [Papadimitriou2007],
Section 2.1.1, p. 31, and Section 2.7.1, pp. 47–48):

* For any finite game `G : CostGame ι S` with rational costs, every extreme point of
  `G.correlatedPolytope` is rational
  (`CostGame.exists_rat_of_mem_extremePoints_correlatedPolytope`), and hence no mixed Nash
  equilibrium whose product distribution has an irrational entry can be an extreme point of
  `G.correlatedPolytope` (`CostGame.not_mem_extremePoints_correlatedPolytope_of_irrational`).
* In `irrationalThreePlayerGame`, all costs are integers in `{-2, -1, 0, 1, 2}`, no pure Nash
  equilibrium exists (`not_exists_isPureNash_irrationalThreePlayerGame`), and the unique mixed Nash
  equilibrium is `irrationalThreePlayerEq`, in which every player plays `true` with probability
  `√2 - 1` and `false` with probability `2 - √2`
  (`isMixedNash_irrationalThreePlayerGame_iff`,
  `existsUnique_isMixedNash_irrationalThreePlayerGame`).
* Every strategy probability and every joint product weight of the unique Nash equilibrium is
  irrational (`irrational_of_isMixedNash_irrationalThreePlayerGame`,
  `irrational_productWeight_of_isMixedNash_irrationalThreePlayerGame`), and its product distribution
  lies in `irrationalThreePlayerGame.correlatedPolytope` but not in its extreme points
  (`not_mem_extremePoints_correlatedPolytope_irrationalThreePlayerGame`).

## Main definitions

* `Cslib.GameTheory.CostGame.correlatedPolytope`: the correlated-equilibrium polytope of a finite
  cost game in `((∀ i, S i) → ℝ)`.
* `Cslib.GameTheory.irrationalThreePlayerGame`: a three-player `2 × 2 × 2` integer-cost game whose
  unique mixed Nash equilibrium is irrational.
* `Cslib.GameTheory.irrationalThreePlayerEq`: the unique mixed Nash equilibrium putting weight
  `√2 - 1` on `true` and `2 - √2` on `false` for each player.

## Main results

* `Cslib.GameTheory.CostGame.exists_rat_of_mem_extremePoints_correlatedPolytope`: every extreme
  point of the correlated-equilibrium polytope of a rational-cost game has rational coordinates.
* `Cslib.GameTheory.CostGame.not_mem_extremePoints_correlatedPolytope_of_irrational`: in a
  rational-cost game, no mixed Nash equilibrium with an irrational product weight is an extreme
  point of `G.correlatedPolytope` ([Papadimitriou2007], Section 2.7.1, pp. 47–48).
* `Cslib.GameTheory.isMixedNash_irrationalThreePlayerGame_iff`,
  `Cslib.GameTheory.existsUnique_isMixedNash_irrationalThreePlayerGame`: exact uniqueness of the
  mixed Nash equilibrium of `irrationalThreePlayerGame`.
* `Cslib.GameTheory.irrational_of_isMixedNash_irrationalThreePlayerGame`,
  `Cslib.GameTheory.irrational_productWeight_of_isMixedNash_irrationalThreePlayerGame`:
  irrationality of every equilibrium probability and joint profile weight.
* `Cslib.GameTheory.not_mem_extremePoints_correlatedPolytope_irrationalThreePlayerGame`: explicit
  three-player integer-cost separation from [Papadimitriou2007], Theorem 2.5.

## References

* [C. H. Papadimitriou, *The Complexity of Finding Nash Equilibria*][Papadimitriou2007],
  Section 2.1.1 (p. 31) and Section 2.7.1 (pp. 47–48)
* [J. Nash, *Non-Cooperative Games*][Nash1951]
-/

public section

namespace Cslib.GameTheory

open Finset Function Matrix

/-! ### Rational extreme points of the correlated-equilibrium polytope -/

namespace CostGame

section RationalPolytope

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]

/-- The **correlated-equilibrium polytope** of a finite cost game `G` in `((∀ i, S i) → ℝ)`
([Papadimitriou2007], Section 2.7, pp. 46–48): probability vectors over pure action profiles from
which no player can decrease expected cost by any switching function `δ : S i → S i`. -/
@[expose] def correlatedPolytope (G : CostGame ι S) : Set ((∀ i, S i) → ℝ) :=
  {w | IsMixedStrategy w ∧
    ∀ i (δ : S i → S i), ∑ s, w s * G.cost i s ≤ ∑ s, w s * G.cost i (update s i (δ (s i)))}

/-- The product weight of a mixed Nash equilibrium lies in `G.correlatedPolytope`. -/
theorem IsMixedNash.productWeight_mem_correlatedPolytope {G : CostGame ι S}
    {p : ∀ i, S i → ℝ} (hp : G.IsMixedNash p) :
    productWeight p ∈ G.correlatedPolytope := by
  refine ⟨isMixedStrategy_iff.2 ⟨productWeight_nonneg fun i => (hp.1 i).nonneg,
    sum_productWeight fun i => (hp.1 i).sum_eq_one⟩, fun i δ => ?_⟩
  have hce := hp.isCorrelatedEquilibrium i δ
  rwa [productDist_sum, productDist_sum] at hce

/-- Every extreme point of a real polyhedron `{x | A *ᵥ x ≤ b}` defined by rational coefficients
`(A, b)` has all rational coordinates, by normal equations `Mᵀ * M` on the tight rows. -/
private theorem exists_rat_of_mem_extremePoints_rationalPolyhedron
    {κ α : Type*} [Finite κ] [Fintype α]
    (A : Matrix κ α ℚ) (b : κ → ℚ) {x : α → ℝ}
    (hx : x ∈ ({y : α → ℝ | A.map (Rat.castHom ℝ) *ᵥ y ≤ fun k => (b k : ℝ)}).extremePoints ℝ) :
    ∃ q : α → ℚ, x = fun i => (q i : ℝ) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hv : Matrix.IsVertex (A.map (Rat.castHom ℝ)) (fun k => (b k : ℝ)) x :=
    (Matrix.isVertex_iff_mem_extremePoints_real _ _ _).2 hx
  set T : Finset κ := Matrix.tightRows (A.map (Rat.castHom ℝ)) (fun k => (b k : ℝ)) x
  let M : Matrix T α ℚ := A.submatrix Subtype.val id
  let MR : Matrix T α ℝ := M.map (Rat.castHom ℝ)
  have hMR_eq : ∀ (v : α → ℝ) (k : T), (MR *ᵥ v) k = (A.map (Rat.castHom ℝ) *ᵥ v) k.val :=
    fun v k => by simp [MR, M, Matrix.mulVec, dotProduct]
  have hker : ∀ v : α → ℝ, (MRᵀ * MR) *ᵥ v = 0 → v = 0 := by
    intro v hMv
    have hdot : (MR *ᵥ v) ⬝ᵥ (MR *ᵥ v) = 0 := by
      calc (MR *ᵥ v) ⬝ᵥ (MR *ᵥ v)
          = ((MR *ᵥ v) ᵥ* MR) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec]
        _ = (MRᵀ *ᵥ (MR *ᵥ v)) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = ((MRᵀ * MR) *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hMv, zero_dotProduct]
    have hzero : ∀ k : T, (MR *ᵥ v) k = 0 := by
      intro k
      have hsq : ∑ j : T, (MR *ᵥ v) j ^ 2 = 0 := by
        simpa only [dotProduct, sq] using hdot
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ((MR *ᵥ v) j)).1 hsq
        k (Finset.mem_univ k)
      exact sq_eq_zero_iff.1 hk
    exact (Matrix.isVertex_iff.1 hv).2 v fun k hk =>
      (hMR_eq v ⟨k, hk⟩).symm.trans (hzero ⟨k, hk⟩)
  have hmapG : (Mᵀ * M).map (Rat.castHom ℝ) = MRᵀ * MR := by
    ext i j
    simp [MR, Matrix.mul_apply]
  have hdetR_ne : (MRᵀ * MR).det ≠ 0 := by
    have hinj : Function.Injective (Matrix.toLin' (MRᵀ * MR)) := by
      intro u w huw
      refine sub_eq_zero.1 (hker (u - w) ?_)
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.2 huw
    have hbij : Function.Bijective (Matrix.toLin' (MRᵀ * MR)) :=
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    let e := LinearEquiv.ofBijective (Matrix.toLin' (MRᵀ * MR)) hbij
    let B : Matrix α α ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hmul : (MRᵀ * MR) * B = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      calc Matrix.toLin' ((MRᵀ * MR) * B) v
          = Matrix.toLin' (MRᵀ * MR) (Matrix.toLin' B v) := by
            simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, LinearMap.comp_apply]
        _ = e (e.symm v) := by
            rw [show Matrix.toLin' B = e.symm.toLinearMap from LinearMap.mulVecLin_toMatrix' _]
            rfl
        _ = v := e.apply_symm_apply v
        _ = Matrix.toLin' 1 v := by
            rw [Matrix.toLin'_apply', Matrix.mulVecLin_one, LinearMap.id_apply]
    have hdet_mul : (MRᵀ * MR).det * B.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    intro h0
    rw [h0, zero_mul] at hdet_mul
    exact zero_ne_one hdet_mul
  have hdet_ne : (Mᵀ * M).det ≠ 0 := by
    intro h0
    have hmd : ((Mᵀ * M).map (Rat.castHom ℝ)).det = (Rat.castHom ℝ) (Mᵀ * M).det :=
      ((Rat.castHom ℝ).map_det (Mᵀ * M)).symm
    rw [hmapG, h0, map_zero] at hmd
    exact hdetR_ne hmd
  let bT : T → ℚ := fun k => b k.val
  let q : α → ℚ := (Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ bT)
  refine ⟨q, ?_⟩
  have hMRx : MR *ᵥ x = fun k => (bT k : ℝ) := funext fun k =>
    (hMR_eq x k).trans (Matrix.mem_tightRows.1 k.property)
  have hq_eq : (Mᵀ * M) *ᵥ q = Mᵀ *ᵥ bT := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet_ne),
      Matrix.one_mulVec]
  have hcast_q : ((Mᵀ * M).map (Rat.castHom ℝ)) *ᵥ (fun i => (q i : ℝ)) =
      fun i => (((Mᵀ * M) *ᵥ q) i : ℝ) :=
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) (Mᵀ * M) q i).symm
  have hcast_b : MRᵀ *ᵥ (fun k => (bT k : ℝ)) = fun i => ((Mᵀ *ᵥ bT) i : ℝ) := by
    have htr : MRᵀ = Mᵀ.map (Rat.castHom ℝ) := Matrix.transpose_map.symm
    rw [htr]
    exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) Mᵀ bT i).symm
  have hdiff : (MRᵀ * MR) *ᵥ (x - fun i => (q i : ℝ)) = 0 := by
    rw [Matrix.mulVec_sub]
    have h1 : (MRᵀ * MR) *ᵥ x = MRᵀ *ᵥ (MR *ᵥ x) := (Matrix.mulVec_mulVec x MRᵀ MR).symm
    rw [h1, hMRx, ← hmapG, hcast_q, hq_eq, hcast_b, sub_self]
  exact sub_eq_zero.1 (hker _ hdiff)

/-- Row index type for the linear inequality system defining `G.correlatedPolytope`:
nonnegativity (`-w s ≤ 0`), probability normalization (`∑ w ≤ 1` and `-∑ w ≤ -1`), and one
incentive inequality per player `i` and switching function `δ : S i → S i`. -/
private abbrev CERow (ι : Type*) (S : ι → Type*) :=
  (∀ i, S i) ⊕ Bool ⊕ (Σ i : ι, S i → S i)

/-- **Rationality of extreme points of the correlated-equilibrium polytope**
([Papadimitriou2007], Section 2.7.1, pp. 47–48): if every cost of a finite game `G` is rational,
then every extreme point of `G.correlatedPolytope` has all rational coordinates. -/
theorem exists_rat_of_mem_extremePoints_correlatedPolytope {G : CostGame ι S}
    (hQ : ∀ i s, ∃ q : ℚ, G.cost i s = q) {w : (∀ i, S i) → ℝ}
    (hw : w ∈ G.correlatedPolytope.extremePoints ℝ) :
    ∃ q : (∀ i, S i) → ℚ, w = fun s => (q s : ℝ) := by
  classical
  choose cQ hcQ using hQ
  let A : Matrix (CERow ι S) (∀ i, S i) ℚ := Matrix.of fun row s =>
    match row with
    | .inl s₀ => if s = s₀ then -1 else 0
    | .inr (.inl true) => 1
    | .inr (.inl false) => -1
    | .inr (.inr ⟨i, δ⟩) => cQ i s - cQ i (update s i (δ (s i)))
  let b : CERow ι S → ℚ := fun row =>
    match row with
    | .inl _ => 0
    | .inr (.inl true) => 1
    | .inr (.inl false) => -1
    | .inr (.inr _) => 0
  have hrow_inl (y : (∀ i, S i) → ℝ) (s₀ : ∀ i, S i) :
      (A.map (Rat.castHom ℝ) *ᵥ y) (.inl s₀) = -y s₀ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply, Rat.coe_castHom]
    have hterm (s : ∀ i, S i) :
        (((if s = s₀ then (-1 : ℚ) else 0) : ℚ) : ℝ) * y s = if s = s₀ then -y s₀ else 0 := by
      split_ifs with hs <;> simp [hs]
    rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ s₀)]
  have hrow_true (y : (∀ i, S i) → ℝ) :
      (A.map (Rat.castHom ℝ) *ᵥ y) (.inr (.inl true)) = ∑ s, y s := by
    simp [Matrix.mulVec, dotProduct, A]
  have hrow_false (y : (∀ i, S i) → ℝ) :
      (A.map (Rat.castHom ℝ) *ᵥ y) (.inr (.inl false)) = -∑ s, y s := by
    simp [Matrix.mulVec, dotProduct, A, Finset.sum_neg_distrib]
  have hrow_ce (y : (∀ i, S i) → ℝ) (i : ι) (δ : S i → S i) :
      (A.map (Rat.castHom ℝ) *ᵥ y) (.inr (.inr ⟨i, δ⟩)) =
        (∑ s, y s * G.cost i s) - ∑ s, y s * G.cost i (update s i (δ (s i))) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply, Rat.coe_castHom]
    have hterm (s : ∀ i, S i) :
        ((cQ i s - cQ i (update s i (δ (s i))) : ℚ) : ℝ) * y s =
          y s * G.cost i s - y s * G.cost i (update s i (δ (s i))) := by
      rw [Rat.cast_sub, hcQ, hcQ]; ring
    simp only [hterm, Finset.sum_sub_distrib]
  have hset : G.correlatedPolytope =
      {y : (∀ i, S i) → ℝ | A.map (Rat.castHom ℝ) *ᵥ y ≤ fun r => (b r : ℝ)} := by
    ext y
    simp only [correlatedPolytope, Set.mem_ofPred_eq, isMixedStrategy_iff, Pi.le_def]
    constructor
    · rintro ⟨⟨hnn, hsum⟩, hce⟩ (s₀ | flag | ⟨i, δ⟩)
      · rw [hrow_inl]; simp only [b, Rat.cast_zero]; linarith [hnn s₀]
      · cases flag
        · rw [hrow_false]; simp only [b, Rat.cast_neg, Rat.cast_one, hsum, le_refl]
        · rw [hrow_true]; simp only [b, Rat.cast_one, hsum, le_refl]
      · rw [hrow_ce]; simp only [b, Rat.cast_zero]; linarith [hce i δ]
    · intro hle
      refine ⟨⟨fun s₀ => ?_, ?_⟩, fun i δ => ?_⟩
      · have h := hle (.inl s₀)
        rw [hrow_inl] at h; simp only [b, Rat.cast_zero] at h; linarith
      · have h1 := hle (.inr (.inl true))
        have h2 := hle (.inr (.inl false))
        rw [hrow_true] at h1; rw [hrow_false] at h2
        simp only [b, Rat.cast_one, Rat.cast_neg] at h1 h2
        linarith
      · have h := hle (.inr (.inr ⟨i, δ⟩))
        rw [hrow_ce] at h; simp only [b, Rat.cast_zero] at h; linarith
  rw [hset] at hw
  exact exists_rat_of_mem_extremePoints_rationalPolyhedron A b hw

/-- **Irrational Nash equilibria are not extreme points of the correlated-equilibrium polytope**
([Papadimitriou2007], Section 2.7.1, pp. 47–48): in any finite game with rational costs, a mixed
Nash equilibrium whose product distribution has at least one irrational entry cannot be an extreme
point of `G.correlatedPolytope`. -/
theorem not_mem_extremePoints_correlatedPolytope_of_irrational {G : CostGame ι S}
    (hQ : ∀ i s, ∃ q : ℚ, G.cost i s = q) {p : ∀ i, S i → ℝ} {s₀ : ∀ i, S i}
    (hirr : Irrational (productWeight p s₀)) :
    productWeight p ∉ G.correlatedPolytope.extremePoints ℝ := by
  intro hext
  obtain ⟨q, hq⟩ := exists_rat_of_mem_extremePoints_correlatedPolytope hQ hext
  exact hirr ⟨q s₀, (congrFun hq s₀).symm⟩

end RationalPolytope

end CostGame

/-! ### An explicit three-player integer-cost game with unique irrational Nash equilibrium -/

/-- An explicit three-player `2 × 2 × 2` integer-cost game whose unique mixed Nash equilibrium has
irrational probabilities `√2 - 1` and `2 - √2` for every player (illustrating [Papadimitriou2007],
Section 2.1.1, p. 31, and Section 2.7.1, pp. 47–48).

With `b_i ∈ {0, 1}` denoting player `i`'s action (`false ↦ 0`, `true ↦ 1`), playing `false` always
costs `0`, while playing `true` costs:
* player `0`: `2 b_1 + b_1 b_2 - 1`,
* player `1`: `1 - 2 b_2 - b_0 b_2`,
* player `2`: `1 - 2 b_0 - b_0 b_1`.

The resulting cyclic best-response structure excludes every boundary strategy (`0` or `1`) and
leaves the unique interior indifference solution `p_0 = p_1 = p_2 = √2 - 1`. -/
def irrationalThreePlayerGame : CostGame (Fin 3) (fun _ => Bool) where
  cost i s :=
    match i with
    | ⟨0, _⟩ => if s 0 then 2 * (if s 1 then (1 : ℝ) else 0) +
        (if s 1 then (1 : ℝ) else 0) * (if s 2 then (1 : ℝ) else 0) - 1 else 0
    | ⟨1, _⟩ => if s 1 then 1 - 2 * (if s 2 then (1 : ℝ) else 0) -
        (if s 0 then (1 : ℝ) else 0) * (if s 2 then (1 : ℝ) else 0) else 0
    | ⟨2, _⟩ => if s 2 then 1 - 2 * (if s 0 then (1 : ℝ) else 0) -
        (if s 0 then (1 : ℝ) else 0) * (if s 1 then (1 : ℝ) else 0) else 0

@[simp]
theorem irrationalThreePlayerGame_cost_zero (s : Fin 3 → Bool) :
    irrationalThreePlayerGame.cost 0 s =
      if s 0 then 2 * (if s 1 then (1 : ℝ) else 0) +
        (if s 1 then (1 : ℝ) else 0) * (if s 2 then (1 : ℝ) else 0) - 1 else 0 := by
  unfold irrationalThreePlayerGame; rfl

@[simp]
theorem irrationalThreePlayerGame_cost_one (s : Fin 3 → Bool) :
    irrationalThreePlayerGame.cost 1 s =
      if s 1 then 1 - 2 * (if s 2 then (1 : ℝ) else 0) -
        (if s 0 then (1 : ℝ) else 0) * (if s 2 then (1 : ℝ) else 0) else 0 := by
  unfold irrationalThreePlayerGame; rfl

@[simp]
theorem irrationalThreePlayerGame_cost_two (s : Fin 3 → Bool) :
    irrationalThreePlayerGame.cost 2 s =
      if s 2 then 1 - 2 * (if s 0 then (1 : ℝ) else 0) -
        (if s 0 then (1 : ℝ) else 0) * (if s 1 then (1 : ℝ) else 0) else 0 := by
  unfold irrationalThreePlayerGame; rfl

/-- The unique mixed Nash equilibrium of `irrationalThreePlayerGame`: every player plays `true`
with probability `√2 - 1` and `false` with probability `2 - √2`. -/
noncomputable def irrationalThreePlayerEq : Fin 3 → Bool → ℝ :=
  fun _ b => if b then Real.sqrt 2 - 1 else 2 - Real.sqrt 2

@[simp]
theorem irrationalThreePlayerEq_true (i : Fin 3) :
    irrationalThreePlayerEq i true = Real.sqrt 2 - 1 := by
  unfold irrationalThreePlayerEq; rfl

@[simp]
theorem irrationalThreePlayerEq_false (i : Fin 3) :
    irrationalThreePlayerEq i false = 2 - Real.sqrt 2 := by
  unfold irrationalThreePlayerEq; rfl

/-- Every cost entry of `irrationalThreePlayerGame` is an integer in `{-2, -1, 0, 1, 2}`. -/
theorem irrationalThreePlayerGame_cost_int (i : Fin 3) (s : Fin 3 → Bool) :
    ∃ z : ℤ, irrationalThreePlayerGame.cost i s = z ∧ -2 ≤ z ∧ z ≤ 2 := by
  fin_cases i
  · simp only [Fin.zero_eta, irrationalThreePlayerGame_cost_zero]
    cases s 0
    · exact ⟨0, by simp⟩
    · cases s 1
      · exact ⟨-1, by simp⟩
      · cases s 2
        · exact ⟨1, by simp; norm_num⟩
        · exact ⟨2, by simp⟩
  · simp only [Fin.mk_one, irrationalThreePlayerGame_cost_one]
    cases s 1
    · exact ⟨0, by simp⟩
    · cases s 2
      · exact ⟨1, by simp⟩
      · cases s 0
        · exact ⟨-1, by simp; norm_num⟩
        · exact ⟨-2, by simp⟩
  · simp only [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, irrationalThreePlayerGame_cost_two]
    cases s 2
    · exact ⟨0, by simp⟩
    · cases s 0
      · exact ⟨1, by simp⟩
      · cases s 1
        · exact ⟨-1, by simp; norm_num⟩
        · exact ⟨-2, by simp⟩

/-- Every cost entry of `irrationalThreePlayerGame` is rational. -/
theorem irrationalThreePlayerGame_cost_rat (i : Fin 3) (s : Fin 3 → Bool) :
    ∃ q : ℚ, irrationalThreePlayerGame.cost i s = q := by
  obtain ⟨z, hz, _⟩ := irrationalThreePlayerGame_cost_int i s
  exact ⟨(z : ℚ), by simpa using hz⟩

/-- Playing `false` in `irrationalThreePlayerGame` always has expected cost `0`. -/
@[simp]
theorem irrationalThreePlayerGame_deviationCost_false {p : Fin 3 → Bool → ℝ} (i : Fin 3) :
    irrationalThreePlayerGame.deviationCost p i false = 0 := by
  rw [CostGame.deviationCost_def]
  exact Finset.sum_eq_zero fun s _ => by fin_cases i <;> simp

/-- Expected cost of playing `true` in `irrationalThreePlayerGame` against a profile `p` whose
coordinate strategies sum to `1`. -/
theorem irrationalThreePlayerGame_deviationCost_true {p : Fin 3 → Bool → ℝ}
    (hp : ∀ i, ∑ b, p i b = 1) (i : Fin 3) :
    irrationalThreePlayerGame.deviationCost p i true =
      (if i = 0 then (1 : ℝ) else -1) * (p (i + 1) true * (2 + p (i + 2) true) - 1) := by
  have hcons2 (a : Bool) (v : Fin 2 → Bool) : (Fin.cons a v : Fin 3 → Bool) 2 = v 1 := rfl
  have hfalse (k : Fin 3) : p k false = 1 - p k true := by
    have hsum := hp k
    rw [Fintype.sum_bool] at hsum
    linarith
  fin_cases i <;>
    (simp [CostGame.deviationCost_def, Fin.sum_univ_cons_bool, productWeight_def,
       Fin.prod_univ_three, hcons2, hfalse 0, hfalse 1, hfalse 2]
     ring)

private theorem sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

private theorem eq_of_cycle_mul_two_add {α x y z : ℝ} (hα : 0 < α) (hα_eq : α * (2 + α) = 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x * (2 + y) = 1) (hyz : y * (2 + z) = 1) (hzx : z * (2 + x) = 1) :
    x = α ∧ y = α ∧ z = α := by
  have hflip {u v : ℝ} (hu : 0 < u) (huv : u * (2 + v) = 1) :
      (u < α → α < v) ∧ (α < u → v < α) :=
    ⟨fun h => by nlinarith only [hu, huv, hα, hα_eq, h],
     fun h => by nlinarith only [hu, huv, hα, hα_eq, h]⟩
  have hx_eq : x = α := by
    rcases lt_trichotomy x α with h | h | h
    · exact absurd ((hflip hz hzx).1 ((hflip hy hyz).2 ((hflip hx hxy).1 h))) h.asymm
    · exact h
    · exact absurd ((hflip hz hzx).2 ((hflip hy hyz).1 ((hflip hx hxy).2 h))) h.asymm
  refine ⟨hx_eq, ?_, ?_⟩
  · nlinarith only [hxy, hx_eq, hα_eq, hα]
  · nlinarith only [hzx, hx_eq, hα_eq, hα]

/-- **Complete Nash equilibrium classification for `irrationalThreePlayerGame`**: a mixed strategy
profile `p` is a mixed Nash equilibrium if and only if `p = irrationalThreePlayerEq` (every player
places probability `√2 - 1` on `true` and `2 - √2` on `false`). -/
theorem isMixedNash_irrationalThreePlayerGame_iff {p : Fin 3 → Bool → ℝ} :
    irrationalThreePlayerGame.IsMixedNash p ↔ p = irrationalThreePlayerEq := by
  set α : ℝ := Real.sqrt 2 - 1
  have hα_pos : 0 < α := sub_pos.2 sqrt_two_bounds.1
  have hα_eq : α * (2 + α) = 1 := by
    nlinarith only [show α = Real.sqrt 2 - 1 from rfl, Real.mul_self_sqrt zero_le_two]
  constructor
  · intro hp
    have hd := irrationalThreePlayerGame_deviationCost_true fun j => (hp.1 j).sum_eq_one
    have hstep (i : Fin 3) (b : Bool) (h : p (i + 1) true = if b then 1 else 0) :
        p i true = if (if i = 0 then !b else b) then 1 else 0 := by
      set c := if i = 0 then !b else b
      have hzero : p i (!c) = 0 := hp.eq_zero_of_lt_deviationCost (b := c) (by
        have hnn := (hp.1 (i + 2)).nonneg true
        by_cases hi : i = 0 <;> cases b <;>
          simp_all [c] <;> linarith)
      rcases Bool.eq_false_or_eq_true c with hc | hc <;>
        simp [hc] at hzero ⊢ <;> linarith [(hp.1 i).bool_apply_false]
    have hnb (i : Fin 3) (b : Bool) : p i true ≠ if b then 1 else 0 := fun h => by
      have h1 := hstep (i + 2) b (by rwa [show i + 2 + 1 = i by fin_cases i <;> decide])
      have h2 := hstep (i + 1) _ (by rwa [show i + 1 + 1 = i + 2 by fin_cases i <;> decide])
      have h3 := hstep i _ h2
      fin_cases i <;> cases b <;> simp at h h3 <;> linarith
    have hpos (i : Fin 3) : 0 < p i true ∧ 0 < p i false :=
      ⟨lt_of_le_of_ne ((hp.1 i).nonneg true) (hnb i false).symm,
       lt_of_le_of_ne ((hp.1 i).nonneg false) fun h => hnb i true (by
         simp only [↓reduceIte]
         linarith [(hp.1 i).bool_apply_false])⟩
    have heq (i : Fin 3) : p (i + 1) true * (2 + p (i + 2) true) = 1 := by
      have h := (hp.deviationCost_eq_of_pos i (hpos i).1).trans
        (hp.deviationCost_eq_of_pos i (hpos i).2).symm
      rw [hd i, irrationalThreePlayerGame_deviationCost_false] at h
      split_ifs at h <;> linarith
    obtain ⟨hp0, hp1, hp2⟩ := eq_of_cycle_mul_two_add hα_pos hα_eq (hpos 0).1 (hpos 1).1
      (hpos 2).1 (by simpa using heq 2) (by simpa using heq 0) (by simpa using heq 1)
    funext i b
    have hpt : p i true = α := by fin_cases i <;> assumption
    cases b <;> simp only [irrationalThreePlayerEq_true, irrationalThreePlayerEq_false] <;>
      linarith [(hp.1 i).bool_apply_false]
  · rintro rfl
    have hbm (i : Fin 3) : irrationalThreePlayerEq i = boolMixedTrue α :=
      funext fun b => b.casesOn (by simp [irrationalThreePlayerEq, boolMixedTrue, α]; ring) rfl
    have hpos (i : Fin 3) : ∀ b, 0 < irrationalThreePlayerEq i b :=
      hbm i ▸ forall_pos_boolMixedTrue_iff.2 ⟨hα_pos, by linarith [sqrt_two_bounds.2]⟩
    have hsum (i : Fin 3) : ∑ b, irrationalThreePlayerEq i b = 1 :=
      hbm i ▸ boolMixedTrue_sum_eq_one _
    refine (irrationalThreePlayerGame.isTotallyMixedNash_iff.2 ⟨hpos, hsum, fun i a b => ?_⟩).1
    cases a <;> cases b <;>
      simp only [irrationalThreePlayerGame_deviationCost_false,
        irrationalThreePlayerGame_deviationCost_true hsum, irrationalThreePlayerEq_true] <;>
      split_ifs <;> linarith only [hα_eq]

/-- `irrationalThreePlayerGame` has a unique mixed Nash equilibrium. -/
theorem existsUnique_isMixedNash_irrationalThreePlayerGame :
    ∃! p, irrationalThreePlayerGame.IsMixedNash p :=
  ⟨irrationalThreePlayerEq, isMixedNash_irrationalThreePlayerGame_iff.2 rfl,
    fun _ hp => isMixedNash_irrationalThreePlayerGame_iff.1 hp⟩

/-- `irrationalThreePlayerGame` has no pure Nash equilibrium. -/
theorem not_exists_isPureNash_irrationalThreePlayerGame :
    ¬ ∃ s, irrationalThreePlayerGame.IsPureNash s := by
  rintro ⟨s, hs⟩
  have hmix := (CostGame.isMixedNash_single_iff irrationalThreePlayerGame s).2 hs
  have heq := congrFun (congrFun (isMixedNash_irrationalThreePlayerGame_iff.1 hmix) 0) true
  simp only [irrationalThreePlayerEq_true] at heq
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  by_cases hs0 : true = s 0
  · rw [hs0, Pi.single_eq_same] at heq; linarith
  · rw [Pi.single_eq_of_ne hs0] at heq; linarith

/-- Helper: any nonzero rational combination `a + b * √2` with `b ≠ 0` is irrational. -/
private theorem irrational_add_mul_sqrt_two {a b : ℚ} (hb : b ≠ 0) :
    Irrational ((a : ℝ) + (b : ℝ) * Real.sqrt 2) := by
  simpa only [add_comm] using (irrational_sqrt_two.ratCast_mul hb).add_ratCast a

/-- **Irrationality of every Nash equilibrium strategy probability** (illustrating
[Papadimitriou2007], Section 2.1.1, p. 31): in every mixed Nash equilibrium `p` of the integer-cost
three-player game `irrationalThreePlayerGame`, every action probability `p i b` is irrational. -/
theorem irrational_of_isMixedNash_irrationalThreePlayerGame {p : Fin 3 → Bool → ℝ}
    (hp : irrationalThreePlayerGame.IsMixedNash p) (i : Fin 3) (b : Bool) :
    Irrational (p i b) := by
  rw [isMixedNash_irrationalThreePlayerGame_iff.1 hp]
  cases b
  · have h : (2 : ℝ) - Real.sqrt 2 = ((2 : ℚ) : ℝ) + ((-1 : ℚ) : ℝ) * Real.sqrt 2 := by
      push_cast; ring
    rw [irrationalThreePlayerEq_false, h]
    exact irrational_add_mul_sqrt_two (by norm_num)
  · have h : Real.sqrt 2 - 1 = ((-1 : ℚ) : ℝ) + ((1 : ℚ) : ℝ) * Real.sqrt 2 := by
      push_cast; ring
    rw [irrationalThreePlayerEq_true, h]
    exact irrational_add_mul_sqrt_two (by norm_num)

/-- **Irrationality of every joint profile weight**: in every mixed Nash equilibrium `p` of
`irrationalThreePlayerGame`, every entry of `productWeight p` is irrational. -/
theorem irrational_productWeight_of_isMixedNash_irrationalThreePlayerGame {p : Fin 3 → Bool → ℝ}
    (hp : irrationalThreePlayerGame.IsMixedNash p) (s : Fin 3 → Bool) :
    Irrational (productWeight p s) := by
  rw [isMixedNash_irrationalThreePlayerGame_iff.1 hp, productWeight_def, Fin.prod_univ_three]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcube : Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 = 2 * Real.sqrt 2 := by rw [hsq]
  cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;>
    simp only [irrationalThreePlayerEq_true, irrationalThreePlayerEq_false]
  · convert irrational_add_mul_sqrt_two (a := 20) (b := -14) (by norm_num) using 1
    push_cast; linear_combination (6 - Real.sqrt 2) * hsq
  · convert irrational_add_mul_sqrt_two (a := -14) (b := 10) (by norm_num) using 1
    push_cast; linear_combination (Real.sqrt 2 - 5) * hsq
  · convert irrational_add_mul_sqrt_two (a := -14) (b := 10) (by norm_num) using 1
    push_cast; linear_combination (Real.sqrt 2 - 5) * hsq
  · convert irrational_add_mul_sqrt_two (a := 10) (b := -7) (by norm_num) using 1
    push_cast; linear_combination (4 - Real.sqrt 2) * hsq
  · convert irrational_add_mul_sqrt_two (a := -14) (b := 10) (by norm_num) using 1
    push_cast; linear_combination (Real.sqrt 2 - 5) * hsq
  · convert irrational_add_mul_sqrt_two (a := 10) (b := -7) (by norm_num) using 1
    push_cast; linear_combination (4 - Real.sqrt 2) * hsq
  · convert irrational_add_mul_sqrt_two (a := 10) (b := -7) (by norm_num) using 1
    push_cast; linear_combination (4 - Real.sqrt 2) * hsq
  · convert irrational_add_mul_sqrt_two (a := -7) (b := 5) (by norm_num) using 1
    push_cast; linear_combination (Real.sqrt 2 - 3) * hsq

/-- **Three-player separation from Theorem 2.5** ([Papadimitriou2007], Section 2.7.1, pp. 47–48):
for every mixed Nash equilibrium `p` of `irrationalThreePlayerGame`, its product distribution lies
in `irrationalThreePlayerGame.correlatedPolytope`, yet is not an extreme point (vertex) of that
polytope. -/
theorem not_mem_extremePoints_correlatedPolytope_irrationalThreePlayerGame
    {p : Fin 3 → Bool → ℝ} (hp : irrationalThreePlayerGame.IsMixedNash p) :
    productWeight p ∈ irrationalThreePlayerGame.correlatedPolytope ∧
      productWeight p ∉ irrationalThreePlayerGame.correlatedPolytope.extremePoints ℝ :=
  ⟨hp.productWeight_mem_correlatedPolytope,
    CostGame.not_mem_extremePoints_correlatedPolytope_of_irrational
      irrationalThreePlayerGame_cost_rat
      (irrational_productWeight_of_isMixedNash_irrationalThreePlayerGame hp (fun _ => true))⟩

end Cslib.GameTheory
