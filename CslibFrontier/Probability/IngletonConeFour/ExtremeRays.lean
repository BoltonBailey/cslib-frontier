/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.SubspaceRankEntropy
import CslibFrontier.Foundations.LinearAlgebra.FinSpan
import Mathlib.FieldTheory.Finite.Basic

/-!
# Explicit Finite-Field Rays for `IngletonCone 4` and `Stage2Valid`

This module constructs explicit subspace arrangements over $\mathbb{F}_2$ and $\mathbb{F}_3$
realizing the 15 rank-1 rays and the 6 canonical non-rank-1 extreme-ray orbits of `IngletonCone 4`
(20 non-rank-1 rays under $S_4$, plus 15 rank-1 = 35 total extreme rays) inside
`SubspaceRankCone 4`, together with cone-sum membership for the 2 composite `Stage2Valid` subcone
generator orbits used in Stage 2:
- rank-1 rays (`muToVec_mem_of_nonneg`): every nonnegative atom assignment yields a vector in
  `SubspaceRankCone 4` over $\mathbb{F}_2$;
- six canonical non-rank-1 extreme-ray orbits of `IngletonCone 4` (`rayU34B`, `rayU24B`, `rayU23B`,
  `rayU23SpanB`, `rayPlaneB`, `rayDupB`), certified over $\mathbb{F}_2$ or $\mathbb{F}_3$ by
  explicit span enumeration (`spanList`);
- two composite `Stage2Valid` subcone generator orbits (`rayStar4B = rayU23B + rayU24B` and
  `rayQuad5B = rayU34B + rayU24B`), which are extreme only in the restricted `Stage2Valid` subcone
  (`t_i ≥ 0`, `q ≤ 0`) and not in `IngletonCone 4`, certified via `IsSubspaceRankCone.add`.

## Scope

All membership theorems in this module prove only membership in `SubspaceRankCone 4` (never
extremality in `IngletonCone 4` or `Stage2Valid`). A checked `private example` verifies the
nontrivial conic decompositions `rayStar4B = rayU23B + rayU24B` and
`rayQuad5B = rayU34B + rayU24B` with non-proportional summands.

## Main definitions

- `Cslib.Probability.PMF.IngletonConeFour.evalBool4`: evaluates a four-Boolean rank table on
  `Finset (Fin 4)`.
- `Cslib.Probability.PMF.IngletonConeFour.muToVec`: sums an atom measure `μ : Finset (Fin 4) → ℝ`
  over all atoms meeting `S`.
- `Cslib.Probability.PMF.IngletonConeFour.rayU34B`, `rayU24B`, `rayU23B`, `rayU23SpanB`,
  `rayPlaneB`, `rayDupB`: Boolean rank tables for the 6 canonical non-rank-1 extreme-ray orbits of
  `IngletonCone 4` (20 rays under $S_4$).
- `Cslib.Probability.PMF.IngletonConeFour.rayStar4B`, `rayQuad5B`: Boolean rank tables for the 2
  composite `Stage2Valid` subcone generator orbits (`rayU23B + rayU24B` and `rayU34B + rayU24B`).

## Main results

- `Cslib.Probability.PMF.IngletonConeFour.muToVec_mem_of_nonneg`: nonnegative atom measures belong
  to `SubspaceRankCone 4`.
- `Cslib.Probability.PMF.IngletonConeFour.rayU34_mem`, `rayU24_mem`, `rayU23_mem`,
  `rayU23Span_mem`, `rayPlane_mem`, `rayDup_mem`, `rayStar4_mem`, `rayQuad5_mem`: membership of
  each of the 6 extreme-ray orbit representatives and 2 composite `Stage2Valid` generators in
  `SubspaceRankCone 4` (membership only; extremality is not proved).

## Implementation notes

The six extreme-ray orbit representatives in ambient dimension $\le 3$ are verified in one kernel
`decide` call each by comparing `spanList` cardinality against $p^{f(b_0,b_1,b_2,b_3)}$ via
`selectGens`. The two composite `Stage2Valid` generators (`rayStar4B`, `rayQuad5B`) are proved to
lie in `SubspaceRankCone 4` directly by cone addition (`IsSubspaceRankCone.add`) from `rayU23_mem`,
`rayU34_mem`, and `rayU24_mem`.

## References

- [HammerRomashchenkoShenVereshchagin2000] D. Hammer, A. Romashchenko, A. Shen, and
  N. Vereshchagin, *Inequalities for Shannon entropy and Kolmogorov complexity*, J. Comput. System
  Sci. 60(2):442–464, 2000 (not inspected directly; consulted via [Kinser2011], §1.2, p. 2).
- [Kinser2011] R. Kinser, *New inequalities for subspace arrangements*, J. Combin. Theory Ser. A
  118(1):152–161, 2011 (`arXiv:0905.1519v3`).
-/

public section

namespace Cslib.Probability.PMF.IngletonConeFour

open scoped BigOperators
open Cslib.LinearAlgebra

/-! ### Boolean Rank Tables and Rank-1 Rays -/

/-- Evaluates a four-Boolean rank table `f` on a subset `S : Finset (Fin 4)` as a real vector. -/
@[expose] def evalBool4 (f : Bool → Bool → Bool → Bool → ℕ) (S : Finset (Fin 4)) : ℝ :=
  (f (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
     (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) : ℝ)

/-- Concatenates the generator lists selected by the four Boolean membership flags. -/
private def selectGens {α : Type*} (gens : Fin 4 → List α) (b0 b1 b2 b3 : Bool) : List α :=
  (if b0 then gens 0 else []) ++ (if b1 then gens 1 else []) ++
  (if b2 then gens 2 else []) ++ (if b3 then gens 3 else [])

private lemma fin4_iSup_eq_of_mem {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (W : Fin 4 → Submodule R M) (S : Finset (Fin 4)) :
    (⨆ i ∈ S, W i) =
      (if (0 : Fin 4) ∈ S then W 0 else ⊥) ⊔ (if (1 : Fin 4) ∈ S then W 1 else ⊥) ⊔
      (if (2 : Fin 4) ∈ S then W 2 else ⊥) ⊔ (if (3 : Fin 4) ∈ S then W 3 else ⊥) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    fin_cases i
    · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (by simp_all)))
    · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right (by simp_all)))
    · exact le_sup_of_le_left (le_sup_of_le_right (by simp_all))
    · exact le_sup_of_le_right (by simp_all)
  · refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;>
      · split_ifs with h
        · exact le_biSup W h
        · exact bot_le

private lemma evalBool4_mem_of_spanList {p m : ℕ} [Fact (Nat.Prime p)]
    (gens : Fin 4 → List (Fin m → ZMod p))
    (f : Bool → Bool → Bool → Bool → ℕ)
    (hcheck : ∀ b0 b1 b2 b3 : Bool,
      (spanList (selectGens gens b0 b1 b2 b3)).length = p ^ f b0 b1 b2 b3) :
    evalBool4 f ∈ SubspaceRankCone 4 := by
  let W : Fin 4 → Submodule (ZMod p) (Fin m → ZMod p) :=
    fun i => Submodule.span (ZMod p) ((gens i).toFinset : Set (Fin m → ZMod p))
  -- Identify `subspaceRankVec W` pointwise with `evalBool4 f` via `spanList` cardinality.
  have heq : subspaceRankVec W = evalBool4 f := by
    funext S
    let b0 := decide ((0 : Fin 4) ∈ S)
    let b1 := decide ((1 : Fin 4) ∈ S)
    let b2 := decide ((2 : Fin 4) ∈ S)
    let b3 := decide ((3 : Fin 4) ∈ S)
    let vs := selectGens gens b0 b1 b2 b3
    have hif : ∀ i : Fin 4,
        Submodule.span (ZMod p)
          (((if decide (i ∈ S) then gens i else []).toFinset : Set (Fin m → ZMod p))) =
        if i ∈ S then W i else ⊥ := fun i => by
      by_cases hi : i ∈ S <;> simp [W, hi]
    have hU_eq :
        (⨆ i ∈ S, W i) = Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p)) := by
      rw [fin4_iSup_eq_of_mem]
      simp only [vs, selectGens, b0, b1, b2, b3, List.toFinset_append, Finset.coe_union,
        Submodule.span_union, hif]
    unfold subspaceRankVec evalBool4
    rw [hU_eq, finrank_span_eq_of_spanList_length vs (hcheck b0 b1 b2 b3)]
  rw [← heq]
  exact IsSubspaceRankCone.of_subspace ⟨ZMod p, inferInstance, inferInstance, m, W, rfl⟩

private def rayRank1 (M : Finset (Fin 4)) : Finset (Fin 4) → ℝ :=
  fun S => if (M ∩ S).Nonempty then 1 else 0

private lemma rayRank1_mem (M : Finset (Fin 4)) : rayRank1 M ∈ SubspaceRankCone 4 := by
  let W : Fin 4 → Submodule (ZMod 2) (Fin 1 → ZMod 2) :=
    fun i => if i ∈ M then ⊤ else ⊥
  refine IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 1, W, ?_⟩
  funext S
  unfold rayRank1 subspaceRankVec
  by_cases hne : (M ∩ S).Nonempty
  · simp only [hne, ↓reduceIte]
    obtain ⟨i, hi⟩ := hne
    have htop : (⨆ j ∈ S, W j) = ⊤ := top_unique (by
      have hiM : i ∈ M := (Finset.mem_inter.mp hi).1
      have hiS : i ∈ S := (Finset.mem_inter.mp hi).2
      have hWi : W i = ⊤ := by simp [W, hiM]
      exact hWi ▸ le_biSup W hiS)
    rw [htop, finrank_top, Module.finrank_pi]
    norm_num
  · simp only [hne, ↓reduceIte]
    have hbot : (⨆ j ∈ S, W j) = ⊥ := bot_unique (iSup₂_le fun j hj => by
      have hjM : j ∉ M := fun hm => hne ⟨j, Finset.mem_inter.mpr ⟨hm, hj⟩⟩
      simp [W, hjM])
    rw [hbot]
    simp

/-- Entropy-style set function induced by an atom assignment `μ : Finset (Fin 4) → ℝ`,
summing `μ A` over all subsets `A` intersecting `S`. -/
@[expose] def muToVec (μ : Finset (Fin 4) → ℝ) : Finset (Fin 4) → ℝ :=
  fun S => ∑ A ∈ (Finset.univ.filter fun A : Finset (Fin 4) => (A ∩ S).Nonempty), μ A

private lemma muToVec_eq_sum_rayRank1 (μ : Finset (Fin 4) → ℝ) :
    muToVec μ = fun S => ∑ A : Finset (Fin 4), μ A * rayRank1 A S := by
  funext S
  unfold muToVec rayRank1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring

/-- Any nonnegative atom assignment induces a vector in `SubspaceRankCone 4` as a conic
combination of the 15 rank-1 subspace rays over $\mathbb{F}_2$. -/
theorem muToVec_mem_of_nonneg {μ : Finset (Fin 4) → ℝ} (hnn : ∀ A, 0 ≤ μ A) :
    muToVec μ ∈ SubspaceRankCone 4 := by
  rw [muToVec_eq_sum_rayRank1]
  exact subspaceRankCone_sum_mem Finset.univ fun A _ =>
    IsSubspaceRankCone.smul (hnn A) (rayRank1_mem A)

/-- Explicit 16-case enumeration of all subsets of `Fin 4`. -/
theorem finset_fin4_cases (A : Finset (Fin 4)) :
    A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {3} ∨
    A = {0, 1} ∨ A = {0, 2} ∨ A = {0, 3} ∨ A = {1, 2} ∨ A = {1, 3} ∨ A = {2, 3} ∨
    A = {1, 2, 3} ∨ A = {0, 2, 3} ∨ A = {0, 1, 3} ∨ A = {0, 1, 2} ∨ A = Finset.univ := by
  have hall : (Finset.univ : Finset (Finset (Fin 4))) =
      {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
       {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}, Finset.univ} := by decide
  have hmem : A ∈ ({∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
      {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}, Finset.univ} : Finset (Finset (Fin 4))) :=
    hall ▸ Finset.mem_univ A
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-! ### Boolean Rank Tables of the 6 Extreme-Ray Orbits and 2 Composite Stage-2 Generators -/

/-- Number of `true` flags among four Booleans. -/
@[expose] def bcount (b0 b1 b2 b3 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)

/-- Rank table of the uniform matroid $U_{3,4}$. -/
@[expose] def rayU34B (b0 b1 b2 b3 : Bool) : ℕ := min 3 (bcount b0 b1 b2 b3)

/-- Rank table of the uniform matroid $U_{2,4}$ (realized over $\mathbb{F}_3$). -/
@[expose] def rayU24B (b0 b1 b2 b3 : Bool) : ℕ := min 2 (bcount b0 b1 b2 b3)

/-- Rank table of $U_{2,3}$ supported on `{1, 2, 3}` with coordinate `0` trivial. -/
@[expose] def rayU23B (_ b1 b2 b3 : Bool) : ℕ := min 2 (bcount false b1 b2 b3)

/-- Rank table of spanned $U_{2,3}$ with coordinate `0` spanning the full 2-dimensional ambient
space. -/
@[expose] def rayU23SpanB (b0 b1 b2 b3 : Bool) : ℕ :=
  if b0 then 2 else min 2 (bcount false b1 b2 b3)

/-- Rank table of the 4-dimensional star ray with 1-dimensional center at coordinate `0`
(composite `Stage2Valid` generator `rayU23B + rayU24B`, not an extreme ray of `IngletonCone 4`). -/
@[expose] def rayStar4B (b0 b1 b2 b3 : Bool) : ℕ :=
  let c := bcount b0 b1 b2 b3
  if c = 0 then 0 else if b0 ∧ c = 1 then 1 else if c = 1 then 2 else if b0 ∧ c = 2 then 3 else 4

/-- Rank table of the 3-dimensional plane ray with 2-dimensional center at coordinate `0`. -/
@[expose] def rayPlaneB (b0 b1 b2 b3 : Bool) : ℕ :=
  let c := bcount b0 b1 b2 b3
  if c = 0 then 0 else if b0 ∧ c = 1 then 2 else if c = 1 then 1 else if !b0 ∧ c = 2 then 2 else 3

/-- Rank table of the duplicated-element ray over $\mathbb{F}_2^2$ with coordinates `0` and `1`
coinciding. -/
@[expose] def rayDupB (b0 b1 b2 b3 : Bool) : ℕ :=
  if !(b0 || b1 || b2 || b3) then 0
  else if (!b2 && !b3) || (!b0 && !b1 && (b2 != b3)) then 1 else 2

/-- Rank table of the 5-dimensional pairwise-4 ray (composite `Stage2Valid` generator
`rayU34B + rayU24B`, not an extreme ray of `IngletonCone 4`). -/
@[expose] def rayQuad5B (b0 b1 b2 b3 : Bool) : ℕ :=
  let c := bcount b0 b1 b2 b3
  if c = 0 then 0 else if c = 1 then 2 else if c = 2 then 4 else 5

/-! ### Realizations of the Six Small-Ambient Rays via `spanList` -/

/-- $U_{3,4}$ lies in `SubspaceRankCone 4` (realized over $\mathbb{F}_2^3$). -/
theorem rayU34_mem : evalBool4 rayU34B ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 3)
    ![[![1, 0, 0]], [![0, 1, 0]], [![0, 0, 1]], [![1, 1, 1]]] rayU34B (by decide)

/-- $U_{2,4}$ lies in `SubspaceRankCone 4` (realized over $\mathbb{F}_3^2$). -/
theorem rayU24_mem : evalBool4 rayU24B ∈ SubspaceRankCone 4 :=
  @evalBool4_mem_of_spanList 3 2 ⟨Nat.prime_three⟩
    ![[![1, 0]], [![0, 1]], [![1, 1]], [![1, 2]]] rayU24B (by decide)

/-- $U_{2,3}$ on `{1, 2, 3}` lies in `SubspaceRankCone 4` (realized over $\mathbb{F}_2^2$). -/
theorem rayU23_mem : evalBool4 rayU23B ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 2)
    ![[], [![1, 0]], [![0, 1]], [![1, 1]]] rayU23B (by decide)

/-- Spanned $U_{2,3}$ lies in `SubspaceRankCone 4` (realized over $\mathbb{F}_2^2$). -/
theorem rayU23Span_mem : evalBool4 rayU23SpanB ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 2)
    ![[![1, 0], ![0, 1]], [![1, 0]], [![0, 1]], [![1, 1]]] rayU23SpanB (by decide)

/-- The 3-dimensional plane ray lies in `SubspaceRankCone 4` (realized over $\mathbb{F}_2^3$). -/
theorem rayPlane_mem : evalBool4 rayPlaneB ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 3)
    ![[![1, 1, 0], ![0, 1, 1]], [![1, 0, 0]], [![0, 1, 0]], [![0, 0, 1]]] rayPlaneB (by decide)

/-- The duplicated-element ray lies in `SubspaceRankCone 4` (realized over $\mathbb{F}_2^2$). -/
theorem rayDup_mem : evalBool4 rayDupB ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 2)
    ![[![1, 0]], [![1, 0]], [![0, 1]], [![1, 1]]] rayDupB (by decide)

/-! ### Composite Stage-2 Generators via Cone Addition -/

/-- The 4-dimensional star ray (`rayU23B + rayU24B`) lies in `SubspaceRankCone 4` by cone addition
from `rayU23_mem` and `rayU24_mem`. -/
theorem rayStar4_mem : evalBool4 rayStar4B ∈ SubspaceRankCone 4 := by
  have heq : evalBool4 rayStar4B = evalBool4 rayU23B + evalBool4 rayU24B := by
    funext S
    have hpt : ∀ b0 b1 b2 b3 : Bool,
        rayStar4B b0 b1 b2 b3 = rayU23B b0 b1 b2 b3 + rayU24B b0 b1 b2 b3 := by decide
    simp only [evalBool4, Pi.add_apply, hpt, Nat.cast_add]
  rw [heq]
  exact IsSubspaceRankCone.add rayU23_mem rayU24_mem

/-- The 5-dimensional pairwise-4 ray (`rayU34B + rayU24B`) lies in `SubspaceRankCone 4` by cone
addition from `rayU34_mem` and `rayU24_mem`. -/
theorem rayQuad5_mem : evalBool4 rayQuad5B ∈ SubspaceRankCone 4 := by
  have heq : evalBool4 rayQuad5B = evalBool4 rayU34B + evalBool4 rayU24B := by
    funext S
    have hpt : ∀ b0 b1 b2 b3 : Bool,
        rayQuad5B b0 b1 b2 b3 = rayU34B b0 b1 b2 b3 + rayU24B b0 b1 b2 b3 := by decide
    simp only [evalBool4, Pi.add_apply, hpt, Nat.cast_add]
  rw [heq]
  exact IsSubspaceRankCone.add rayU34_mem rayU24_mem

-- Witness that `rayStar4B` and `rayQuad5B` are composite sums of non-proportional rays in
-- `SubspaceRankCone 4 = IngletonCone 4` (checked on `{0}`, `{1}`, and `{0, 1, 2}`).
private example :
    evalBool4 rayStar4B = evalBool4 rayU23B + evalBool4 rayU24B ∧
      evalBool4 rayQuad5B = evalBool4 rayU34B + evalBool4 rayU24B ∧
      (∀ c : ℝ, evalBool4 rayU23B ≠ c • evalBool4 rayU24B) ∧
      (∀ c : ℝ, evalBool4 rayU24B ≠ c • evalBool4 rayU23B) ∧
      (∀ c : ℝ, evalBool4 rayU34B ≠ c • evalBool4 rayU24B) ∧
      (∀ c : ℝ, evalBool4 rayU24B ≠ c • evalBool4 rayU34B) := by
  have hstar : evalBool4 rayStar4B = evalBool4 rayU23B + evalBool4 rayU24B := by
    funext S
    have hpt : ∀ b0 b1 b2 b3 : Bool,
        rayStar4B b0 b1 b2 b3 = rayU23B b0 b1 b2 b3 + rayU24B b0 b1 b2 b3 := by decide
    simp only [evalBool4, Pi.add_apply, hpt, Nat.cast_add]
  have hquad : evalBool4 rayQuad5B = evalBool4 rayU34B + evalBool4 rayU24B := by
    funext S
    have hpt : ∀ b0 b1 b2 b3 : Bool,
        rayQuad5B b0 b1 b2 b3 = rayU34B b0 b1 b2 b3 + rayU24B b0 b1 b2 b3 := by decide
    simp only [evalBool4, Pi.add_apply, hpt, Nat.cast_add]
  refine ⟨hstar, hquad, ?_, ?_, ?_, ?_⟩
  · intro c h
    have h0 := congrFun h ({0} : Finset (Fin 4))
    have h1 := congrFun h ({1} : Finset (Fin 4))
    norm_num [evalBool4, rayU23B, rayU24B, bcount] at h0 h1
    norm_num [← h0] at h1
  · intro c h
    have h0 := congrFun h ({0} : Finset (Fin 4))
    norm_num [evalBool4, rayU23B, rayU24B, bcount] at h0
  · intro c h
    have h0 := congrFun h ({0} : Finset (Fin 4))
    have h012 := congrFun h ({0, 1, 2} : Finset (Fin 4))
    norm_num [evalBool4, rayU34B, rayU24B, bcount] at h0 h012
    norm_num [← h0] at h012
  · intro c h
    have h0 := congrFun h ({0} : Finset (Fin 4))
    have h012 := congrFun h ({0, 1, 2} : Finset (Fin 4))
    norm_num [evalBool4, rayU34B, rayU24B, bcount] at h0 h012
    norm_num [← h0] at h012

end Cslib.Probability.PMF.IngletonConeFour
