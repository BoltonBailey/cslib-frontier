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
import CslibFrontier.Foundations.LinearAlgebra.Matrix.VertexExtremePoints
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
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
            rw [Matrix.toLin'_mul, LinearMap.comp_apply]
        _ = e (e.symm v) := by
            rw [show Matrix.toLin' B = e.symm.toLinearMap from Matrix.toLin'_toMatrix' _]
            rfl
        _ = v := e.apply_symm_apply v
        _ = Matrix.toLin' 1 v := by rw [Matrix.toLin'_one, LinearMap.id_apply]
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

private def boolToReal : Bool → ℝ
  | false => 0
  | true => 1

private def boolToInt : Bool → ℤ
  | false => 0
  | true => 1

private theorem boolToReal_eq_intCast (b : Bool) : boolToReal b = (boolToInt b : ℝ) := by
  cases b <;> simp [boolToReal, boolToInt]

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
    | ⟨0, _⟩ => if s 0 then 2 * boolToReal (s 1) + boolToReal (s 1) * boolToReal (s 2) - 1 else 0
    | ⟨1, _⟩ => if s 1 then 1 - 2 * boolToReal (s 2) - boolToReal (s 0) * boolToReal (s 2) else 0
    | ⟨2, _⟩ => if s 2 then 1 - 2 * boolToReal (s 0) - boolToReal (s 0) * boolToReal (s 1) else 0

/-- The unique mixed Nash equilibrium of `irrationalThreePlayerGame`: every player plays `true`
with probability `√2 - 1` and `false` with probability `2 - √2`. -/
noncomputable def irrationalThreePlayerEq : Fin 3 → Bool → ℝ :=
  fun _ b => if b then Real.sqrt 2 - 1 else 2 - Real.sqrt 2

@[simp]
theorem irrationalThreePlayerEq_true (i : Fin 3) :
    irrationalThreePlayerEq i true = Real.sqrt 2 - 1 := by
  rw [irrationalThreePlayerEq]; rfl

@[simp]
theorem irrationalThreePlayerEq_false (i : Fin 3) :
    irrationalThreePlayerEq i false = 2 - Real.sqrt 2 := by
  rw [irrationalThreePlayerEq]; rfl

/-- Every cost entry of `irrationalThreePlayerGame` is an integer (in `{-2, -1, 0, 1, 2}`). -/
theorem irrationalThreePlayerGame_cost_int (i : Fin 3) (s : Fin 3 → Bool) :
    ∃ z : ℤ, irrationalThreePlayerGame.cost i s = z := by
  fin_cases i
  · refine ⟨if s 0 then 2 * boolToInt (s 1) + boolToInt (s 1) * boolToInt (s 2) - 1 else 0, ?_⟩
    simp only [irrationalThreePlayerGame, boolToReal_eq_intCast]
    split_ifs <;> push_cast <;> rfl
  · refine ⟨if s 1 then 1 - 2 * boolToInt (s 2) - boolToInt (s 0) * boolToInt (s 2) else 0, ?_⟩
    simp only [irrationalThreePlayerGame, boolToReal_eq_intCast]
    split_ifs <;> push_cast <;> rfl
  · refine ⟨if s 2 then 1 - 2 * boolToInt (s 0) - boolToInt (s 0) * boolToInt (s 1) else 0, ?_⟩
    simp only [irrationalThreePlayerGame, boolToReal_eq_intCast]
    split_ifs <;> push_cast <;> rfl

/-- Every cost entry of `irrationalThreePlayerGame` is rational. -/
theorem irrationalThreePlayerGame_cost_rat (i : Fin 3) (s : Fin 3 → Bool) :
    ∃ q : ℚ, irrationalThreePlayerGame.cost i s = q := by
  obtain ⟨z, hz⟩ := irrationalThreePlayerGame_cost_int i s
  exact ⟨(z : ℚ), by simpa using hz⟩

private def mk3 (a b c : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private def fin3BoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun s := (s 0, s 1, s 2)
  invFun t := mk3 t.1 t.2.1 t.2.2
  left_inv s := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

private theorem sum_fin3Bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ s : Fin 3 → Bool, f s =
      f (mk3 true true true) + f (mk3 true true false) +
        (f (mk3 true false true) + f (mk3 true false false)) +
        (f (mk3 false true true) + f (mk3 false true false) +
          (f (mk3 false false true) + f (mk3 false false false))) := by
  rw [← fin3BoolEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private theorem productWeight_fin3 (p : Fin 3 → Bool → ℝ) (a b c : Bool) :
    productWeight p (mk3 a b c) = p 0 a * p 1 b * p 2 c := by
  rw [productWeight_def, Fin.prod_univ_three]
  simp only [mk3, mul_assoc]

private theorem bool_mixed_false {x : Bool → ℝ} (hx : IsMixedStrategy x) :
    x false = 1 - x true := by
  have hsum := hx.sum_eq_one
  rw [Fintype.sum_bool] at hsum
  linarith

private theorem deviationCost_zero_false {p : Fin 3 → Bool → ℝ} :
    irrationalThreePlayerGame.deviationCost p 0 false = 0 := by
  rw [CostGame.deviationCost_def]
  exact Finset.sum_eq_zero fun s _ => by simp [irrationalThreePlayerGame]

private theorem deviationCost_one_false {p : Fin 3 → Bool → ℝ} :
    irrationalThreePlayerGame.deviationCost p 1 false = 0 := by
  rw [CostGame.deviationCost_def]
  exact Finset.sum_eq_zero fun s _ => by simp [irrationalThreePlayerGame]

private theorem deviationCost_two_false {p : Fin 3 → Bool → ℝ} :
    irrationalThreePlayerGame.deviationCost p 2 false = 0 := by
  rw [CostGame.deviationCost_def]
  exact Finset.sum_eq_zero fun s _ => by simp [irrationalThreePlayerGame]

private theorem deviationCost_zero_true {p : Fin 3 → Bool → ℝ}
    (hp : ∀ i, IsMixedStrategy (p i)) :
    irrationalThreePlayerGame.deviationCost p 0 true =
      p 1 true * (2 + p 2 true) - 1 := by
  rw [CostGame.deviationCost_def, sum_fin3Bool]
  simp only [productWeight_fin3, irrationalThreePlayerGame, mk3, boolToReal,
    update_self, update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    update_of_ne (by decide : (2 : Fin 3) ≠ 0), ↓reduceIte,
    bool_mixed_false (hp 0), bool_mixed_false (hp 1), bool_mixed_false (hp 2)]
  ring

private theorem deviationCost_one_true {p : Fin 3 → Bool → ℝ}
    (hp : ∀ i, IsMixedStrategy (p i)) :
    irrationalThreePlayerGame.deviationCost p 1 true =
      1 - p 2 true * (2 + p 0 true) := by
  rw [CostGame.deviationCost_def, sum_fin3Bool]
  simp only [productWeight_fin3, irrationalThreePlayerGame, mk3, boolToReal,
    update_self, update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    update_of_ne (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte,
    bool_mixed_false (hp 0), bool_mixed_false (hp 1), bool_mixed_false (hp 2)]
  ring

private theorem deviationCost_two_true {p : Fin 3 → Bool → ℝ}
    (hp : ∀ i, IsMixedStrategy (p i)) :
    irrationalThreePlayerGame.deviationCost p 2 true =
      1 - p 0 true * (2 + p 1 true) := by
  rw [CostGame.deviationCost_def, sum_fin3Bool]
  simp only [productWeight_fin3, irrationalThreePlayerGame, mk3, boolToReal,
    update_self, update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    update_of_ne (by decide : (1 : Fin 3) ≠ 2), ↓reduceIte,
    bool_mixed_false (hp 0), bool_mixed_false (hp 1), bool_mixed_false (hp 2)]
  ring

private theorem eq_zero_of_lt_deviationCost {G : CostGame (Fin 3) (fun _ => Bool)}
    {p : Fin 3 → Bool → ℝ} (hp : G.IsMixedNash p) {i : Fin 3} {a b : Bool}
    (hlt : G.deviationCost p i b < G.deviationCost p i a) : p i a = 0 := by
  by_contra hne
  have hpos : 0 < p i a := lt_of_le_of_ne ((hp.1 i).nonneg a) (Ne.symm hne)
  have heq := hp.deviationCost_eq_of_pos i hpos
  have hle := hp.2 i b
  linarith

private theorem sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

private theorem isMixedStrategy_irrationalThreePlayerEq (i : Fin 3) :
    IsMixedStrategy (irrationalThreePlayerEq i) := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  refine isMixedStrategy_iff.2 ⟨fun b => ?_, ?_⟩
  · cases b <;> simp only [irrationalThreePlayerEq_true, irrationalThreePlayerEq_false] <;> linarith
  · rw [Fintype.sum_bool]
    simp only [irrationalThreePlayerEq_true, irrationalThreePlayerEq_false]
    ring

/-- **Complete Nash equilibrium classification for `irrationalThreePlayerGame`**: a mixed strategy
profile `p` is a mixed Nash equilibrium if and only if `p = irrationalThreePlayerEq` (every player
places probability `√2 - 1` on `true` and `2 - √2` on `false`). -/
theorem isMixedNash_irrationalThreePlayerGame_iff {p : Fin 3 → Bool → ℝ} :
    irrationalThreePlayerGame.IsMixedNash p ↔ p = irrationalThreePlayerEq := by
  constructor
  · intro hp
    have hx0 : 0 ≤ p 0 true := (hp.1 0).nonneg true
    have hy0 : 0 ≤ p 1 true := (hp.1 1).nonneg true
    have hz0 : 0 ≤ p 2 true := (hp.1 2).nonneg true
    have hx1 : p 0 true ≤ 1 := by linarith [(hp.1 0).nonneg false, bool_mixed_false (hp.1 0)]
    have hy1 : p 1 true ≤ 1 := by linarith [(hp.1 1).nonneg false, bool_mixed_false (hp.1 1)]
    have hz1 : p 2 true ≤ 1 := by linarith [(hp.1 2).nonneg false, bool_mixed_false (hp.1 2)]
    have h0f := deviationCost_zero_false (p := p)
    have h1f := deviationCost_one_false (p := p)
    have h2f := deviationCost_two_false (p := p)
    have h0t := deviationCost_zero_true hp.1
    have h1t := deviationCost_one_true hp.1
    have h2t := deviationCost_two_true hp.1
    -- Cyclic implications excluding all boundary values `0` and `1`:
    have hp0_imp_z0 : p 0 true = 0 → p 2 true = 0 := fun hx =>
      eq_zero_of_lt_deviationCost hp (i := 2) (a := true) (b := false)
        (by rw [h2f, h2t, hx]; norm_num)
    have hz0_imp_y0 : p 2 true = 0 → p 1 true = 0 := fun hz =>
      eq_zero_of_lt_deviationCost hp (i := 1) (a := true) (b := false)
        (by rw [h1f, h1t, hz]; norm_num)
    have hy0_imp_x1 : p 1 true = 0 → p 0 true = 1 := fun hy => by
      have hf0 := eq_zero_of_lt_deviationCost hp (i := 0) (a := false) (b := true)
        (by rw [h0f, h0t, hy]; norm_num)
      linarith [bool_mixed_false (hp.1 0)]
    have hx1_imp_z1 : p 0 true = 1 → p 2 true = 1 := fun hx => by
      have hf0 := eq_zero_of_lt_deviationCost hp (i := 2) (a := false) (b := true)
        (by rw [h2f, h2t, hx]; linarith)
      linarith [bool_mixed_false (hp.1 2)]
    have hz1_imp_y1 : p 2 true = 1 → p 1 true = 1 := fun hz => by
      have hf0 := eq_zero_of_lt_deviationCost hp (i := 1) (a := false) (b := true)
        (by rw [h1f, h1t, hz]; linarith)
      linarith [bool_mixed_false (hp.1 1)]
    have hy1_imp_x0 : p 1 true = 1 → p 0 true = 0 := fun hy =>
      eq_zero_of_lt_deviationCost hp (i := 0) (a := true) (b := false)
        (by rw [h0f, h0t, hy]; linarith)
    have hx_ne0 : p 0 true ≠ 0 := fun h => by
      have h1 : p 0 true = 1 := hy0_imp_x1 (hz0_imp_y0 (hp0_imp_z0 h))
      linarith
    have hx_ne1 : p 0 true ≠ 1 := fun h => hx_ne0 (hy1_imp_x0 (hz1_imp_y1 (hx1_imp_z1 h)))
    have hy_ne0 : p 1 true ≠ 0 := fun h => hx_ne1 (hy0_imp_x1 h)
    have hy_ne1 : p 1 true ≠ 1 := fun h => hx_ne0 (hy1_imp_x0 h)
    have hz_ne0 : p 2 true ≠ 0 := fun h => hy_ne0 (hz0_imp_y0 h)
    have hz_ne1 : p 2 true ≠ 1 := fun h => hy_ne1 (hz1_imp_y1 h)
    have hx_pos : 0 < p 0 true := lt_of_le_of_ne hx0 (Ne.symm hx_ne0)
    have hy_pos : 0 < p 1 true := lt_of_le_of_ne hy0 (Ne.symm hy_ne0)
    have hz_pos : 0 < p 2 true := lt_of_le_of_ne hz0 (Ne.symm hz_ne0)
    have hxf_pos : 0 < p 0 false := by
      linarith [bool_mixed_false (hp.1 0), lt_of_le_of_ne hx1 hx_ne1]
    have hyf_pos : 0 < p 1 false := by
      linarith [bool_mixed_false (hp.1 1), lt_of_le_of_ne hy1 hy_ne1]
    have hzf_pos : 0 < p 2 false := by
      linarith [bool_mixed_false (hp.1 2), lt_of_le_of_ne hz1 hz_ne1]
    -- All three players are totally mixed, hence indifferent between `true` and `false`:
    have heq0 : p 1 true * (2 + p 2 true) = 1 := by
      have h := (hp.deviationCost_eq_of_pos 0 hx_pos).trans
        (hp.deviationCost_eq_of_pos 0 hxf_pos).symm
      rw [h0t, h0f] at h
      linarith
    have heq1 : p 2 true * (2 + p 0 true) = 1 := by
      have h := (hp.deviationCost_eq_of_pos 1 hy_pos).trans
        (hp.deviationCost_eq_of_pos 1 hyf_pos).symm
      rw [h1t, h1f] at h
      linarith
    have heq2 : p 0 true * (2 + p 1 true) = 1 := by
      have h := (hp.deviationCost_eq_of_pos 2 hz_pos).trans
        (hp.deviationCost_eq_of_pos 2 hzf_pos).symm
      rw [h2t, h2f] at h
      linarith
    -- Unique positive fixed point `α = √2 - 1` via strict antitonicity of `t ↦ 1 / (2 + t)`:
    set α : ℝ := Real.sqrt 2 - 1
    have hα_pos : 0 < α := by linarith [sqrt_two_bounds.1]
    have hα_eq : α * (2 + α) = 1 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      dsimp only [α]
      nlinarith
    have hx_eq : p 0 true = α := by
      rcases lt_trichotomy (p 0 true) α with hlt | heq | hgt
      · have hy_gt : α < p 1 true := by nlinarith
        have hz_lt : p 2 true < α := by nlinarith
        have hx_gt : α < p 0 true := by nlinarith
        linarith
      · exact heq
      · have hy_lt : p 1 true < α := by nlinarith
        have hz_gt : α < p 2 true := by nlinarith
        have hx_lt : p 0 true < α := by nlinarith
        linarith
    have hy_eq : p 1 true = α := by nlinarith
    have hz_eq : p 2 true = α := by nlinarith
    funext i b
    fin_cases i <;> cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        irrationalThreePlayerEq_true, irrationalThreePlayerEq_false]
    · linarith [bool_mixed_false (hp.1 0)]
    · exact hx_eq
    · linarith [bool_mixed_false (hp.1 1)]
    · exact hy_eq
    · linarith [bool_mixed_false (hp.1 2)]
    · exact hz_eq
  · rintro rfl
    have hmix : ∀ i, IsMixedStrategy (irrationalThreePlayerEq i) :=
      isMixedStrategy_irrationalThreePlayerEq
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hdev0 : ∀ a, irrationalThreePlayerGame.deviationCost irrationalThreePlayerEq 0 a = 0 := by
      intro a
      cases a
      · exact deviationCost_zero_false
      · rw [deviationCost_zero_true hmix]; simp only [irrationalThreePlayerEq_true]; nlinarith
    have hdev1 : ∀ a, irrationalThreePlayerGame.deviationCost irrationalThreePlayerEq 1 a = 0 := by
      intro a
      cases a
      · exact deviationCost_one_false
      · rw [deviationCost_one_true hmix]; simp only [irrationalThreePlayerEq_true]; nlinarith
    have hdev2 : ∀ a, irrationalThreePlayerGame.deviationCost irrationalThreePlayerEq 2 a = 0 := by
      intro a
      cases a
      · exact deviationCost_two_false
      · rw [deviationCost_two_true hmix]; simp only [irrationalThreePlayerEq_true]; nlinarith
    refine ⟨hmix, fun i a => ?_⟩
    rw [← CostGame.sum_mul_deviationCost_eq_expectedCost _ _ (hmix i).sum_eq_one]
    fin_cases i <;> simp [hdev0, hdev1, hdev2]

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
