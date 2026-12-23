/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity

/-!
# The Nash bargaining solution

This module formalizes the two-player **Nash bargaining solution** and its axiomatic uniqueness
theorem ([JainMahdian2007], Section 15.6.3, Definition 15.27 and **Theorem 15.28**; Nash 1950):

On compact convex 2-player feasible utility sets `X ⊆ ℝ × ℝ` with disagreement point `d ∈ X` and at
least one strictly individually rational outcome `x > d`, maximizing the Nash product
`(x₁ - d₁)(x₂ - d₂)` over `{x ∈ X | x ≥ d}` attains a unique maximizer `nashBargainingSolution`
that is the *unique* bargaining solution satisfying Pareto optimality (weak or strong), symmetry,
positive affine scale invariance, and independence of irrelevant alternatives.

For the **Shapley value** of transferable-utility cost-sharing games ([JainMahdian2007], Sections
15.6.1–15.6.2 and Exercise 15.2), see `CslibFrontier.GameTheory.Cooperative.ShapleyValue`.

## Main definitions

* `Cslib.GameTheory.BargainingProblem`,
  `Cslib.GameTheory.BargainingProblem.individuallyRational`,
  `Cslib.GameTheory.BargainingProblem.nashProduct`,
  `Cslib.GameTheory.nashBargainingSolution`: 2-player Nash bargaining problem and Nash product
  maximizer ([JainMahdian2007], Section 15.6.3).
* `Cslib.GameTheory.IsBargainingSolution`, `Cslib.GameTheory.IsParetoOptimal`,
  `Cslib.GameTheory.IsWeaklyParetoOptimal`, `Cslib.GameTheory.IsSymmetricBargaining`,
  `Cslib.GameTheory.IsScaleInvariant`, `Cslib.GameTheory.SatisfiesIIA`: Nash bargaining axioms
  ([JainMahdian2007], Definition 15.27).

## Main results

* `Cslib.GameTheory.isGreatest_nashBargainingSolution`,
  `Cslib.GameTheory.nashBargainingSolution_unique_maximizer`: existence and strict-concavity
  uniqueness of the Nash product maximizer over individually rational outcomes.
* `Cslib.GameTheory.eq_nashBargainingSolution_of_axioms`,
  `Cslib.GameTheory.existsUnique_nashBargainingSolution`,
  `Cslib.GameTheory.existsUnique_nashBargainingSolution_paretoOptimal`: **Theorem 15.28 (Nash's
  bargaining theorem)** of [JainMahdian2007].

## References

* [JainMahdian2007]
-/

public section

namespace Cslib.GameTheory

/-- A 2-player **Nash bargaining problem** ([JainMahdian2007], Section 15.6.3, pp. 404–405; Nash
1950): a compact, convex feasible utility set `feasible : Set (ℝ × ℝ)` containing a disagreement
outcome `disagreement ∈ feasible` and at least one strictly individually rational outcome `x` with
`disagreement.1 < x.1` and `disagreement.2 < x.2`. -/
structure BargainingProblem where
  /-- Set of feasible utility pairs `(u₁, u₂)`. -/
  feasible : Set (ℝ × ℝ)
  /-- Disagreement outcome `(d₁, d₂)` if negotiations break down. -/
  disagreement : ℝ × ℝ
  /-- The disagreement outcome is feasible. -/
  disagreement_mem : disagreement ∈ feasible
  /-- The feasible set is convex (e.g. closed under lotteries). -/
  convex : Convex ℝ feasible
  /-- The feasible set is compact. -/
  isCompact : IsCompact feasible
  /-- Both players can strictly gain over disagreement. -/
  exists_strictlyIR : ∃ x ∈ feasible, disagreement.1 < x.1 ∧ disagreement.2 < x.2

namespace BargainingProblem

/-- Individually rational feasible subset `{x ∈ feasible | d₁ ≤ x₁ ∧ d₂ ≤ x₂}`. -/
def individuallyRational (B : BargainingProblem) : Set (ℝ × ℝ) :=
  B.feasible ∩ {x : ℝ × ℝ | B.disagreement.1 ≤ x.1 ∧ B.disagreement.2 ≤ x.2}

@[simp]
theorem mem_individuallyRational (B : BargainingProblem) {x : ℝ × ℝ} :
    x ∈ B.individuallyRational ↔
      x ∈ B.feasible ∧ B.disagreement.1 ≤ x.1 ∧ B.disagreement.2 ≤ x.2 := by
  rfl

/-- Nash product `(x₁ - d₁) * (x₂ - d₂)` ([JainMahdian2007], Theorem 15.28). -/
def nashProduct (B : BargainingProblem) (x : ℝ × ℝ) : ℝ :=
  (x.1 - B.disagreement.1) * (x.2 - B.disagreement.2)

@[simp]
theorem nashProduct_apply (B : BargainingProblem) (x : ℝ × ℝ) :
    B.nashProduct x = (x.1 - B.disagreement.1) * (x.2 - B.disagreement.2) := by
  rfl

theorem isCompact_individuallyRational (B : BargainingProblem) :
    IsCompact B.individuallyRational :=
  B.isCompact.inter_right ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd))

theorem convex_individuallyRational (B : BargainingProblem) :
    Convex ℝ B.individuallyRational :=
  B.convex.inter ((convex_Ici B.disagreement.1).prod (convex_Ici B.disagreement.2))

theorem individuallyRational_nonempty (B : BargainingProblem) :
    B.individuallyRational.Nonempty :=
  ⟨B.disagreement, B.disagreement_mem, le_rfl, le_rfl⟩

/-- Apply an independent positive affine rescaling `(x₁, x₂) ↦ (a₁ x₁ + b₁, a₂ x₂ + b₂)` (`a₁, a₂
> 0`) to a bargaining problem ([JainMahdian2007], Section 15.6.3, pp. 404–405). -/
def mapAffine (B : BargainingProblem) (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (b₁ b₂ : ℝ) : BargainingProblem where
  feasible := (fun x : ℝ × ℝ => (a₁ * x.1 + b₁, a₂ * x.2 + b₂)) '' B.feasible
  disagreement := (a₁ * B.disagreement.1 + b₁, a₂ * B.disagreement.2 + b₂)
  disagreement_mem := ⟨B.disagreement, B.disagreement_mem, rfl⟩
  convex := B.convex.affine_image
    { toFun := fun x => (a₁ * x.1 + b₁, a₂ * x.2 + b₂)
      linear :=
        { toFun := fun x => (a₁ * x.1, a₂ * x.2)
          map_add' := fun _ _ => by ext <;> dsimp <;> ring
          map_smul' := fun _ _ => by ext <;> dsimp <;> ring }
      map_vadd' := fun _ _ => by ext <;> change _ = _ + _ <;> dsimp <;> ring }
  isCompact := B.isCompact.image <|
    ((continuous_const.mul continuous_fst).add continuous_const).prodMk
      ((continuous_const.mul continuous_snd).add continuous_const)
  exists_strictlyIR := match B.exists_strictlyIR with
    | ⟨x, hx, hx₁, hx₂⟩ => ⟨(a₁ * x.1 + b₁, a₂ * x.2 + b₂), ⟨x, hx, rfl⟩,
        by linarith [mul_lt_mul_of_pos_left hx₁ ha₁],
        by linarith [mul_lt_mul_of_pos_left hx₂ ha₂]⟩

@[simp]
theorem mapAffine_feasible (B : BargainingProblem) (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (b₁ b₂ : ℝ) :
    (B.mapAffine a₁ a₂ ha₁ ha₂ b₁ b₂).feasible =
      (fun x : ℝ × ℝ => (a₁ * x.1 + b₁, a₂ * x.2 + b₂)) '' B.feasible := by
  rfl

@[simp]
theorem mapAffine_disagreement (B : BargainingProblem) (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (b₁ b₂ : ℝ) :
    (B.mapAffine a₁ a₂ ha₁ ha₂ b₁ b₂).disagreement =
      (a₁ * B.disagreement.1 + b₁, a₂ * B.disagreement.2 + b₂) := by
  rfl

/-- A bargaining problem is **symmetric** ([JainMahdian2007], Definition 15.27) if
`d₁ = d₂` and `(x₁, x₂) ∈ feasible ↔ (x₂, x₁) ∈ feasible`. -/
@[expose] def IsSymmetric (B : BargainingProblem) : Prop :=
  B.disagreement.1 = B.disagreement.2 ∧ ∀ x : ℝ × ℝ, x ∈ B.feasible ↔ x.swap ∈ B.feasible

end BargainingProblem

section NashBargaining

private theorem exists_nashMaximizer (B : BargainingProblem) :
    ∃ xStar ∈ B.individuallyRational,
      ∀ y ∈ B.individuallyRational, B.nashProduct y ≤ B.nashProduct xStar := by
  obtain ⟨xStar, hxStar, hmax⟩ := B.isCompact_individuallyRational.exists_isMaxOn
    B.individuallyRational_nonempty
    ((continuous_fst.sub continuous_const).mul (continuous_snd.sub continuous_const)).continuousOn
  exact ⟨xStar, hxStar, fun y hy => isMaxOn_iff.1 hmax y hy⟩

/-- The **Nash bargaining solution** `nashBargainingSolution B` ([JainMahdian2007], Theorem 15.28;
Nash 1950): the unique point in `B.individuallyRational` maximizing `(x₁ - d₁)(x₂ - d₂)`. -/
noncomputable def nashBargainingSolution (B : BargainingProblem) : ℝ × ℝ :=
  (exists_nashMaximizer B).choose

theorem nashBargainingSolution_mem_individuallyRational (B : BargainingProblem) :
    nashBargainingSolution B ∈ B.individuallyRational :=
  (exists_nashMaximizer B).choose_spec.1

theorem nashBargainingSolution_mem (B : BargainingProblem) :
    nashBargainingSolution B ∈ B.feasible :=
  (nashBargainingSolution_mem_individuallyRational B).1

theorem le_nashProduct_nashBargainingSolution (B : BargainingProblem) {y : ℝ × ℝ}
    (hy : y ∈ B.individuallyRational) :
    B.nashProduct y ≤ B.nashProduct (nashBargainingSolution B) :=
  (exists_nashMaximizer B).choose_spec.2 y hy

/-- `nashBargainingSolution B` achieves the maximum of `B.nashProduct` over
`B.individuallyRational`. -/
theorem isGreatest_nashBargainingSolution (B : BargainingProblem) :
    IsGreatest (B.nashProduct '' B.individuallyRational)
      (B.nashProduct (nashBargainingSolution B)) :=
  ⟨⟨nashBargainingSolution B, nashBargainingSolution_mem_individuallyRational B, rfl⟩,
   fun _ ⟨_, hy, h⟩ => h ▸ le_nashProduct_nashBargainingSolution B hy⟩

theorem nashProduct_nashBargainingSolution_pos (B : BargainingProblem) :
    0 < B.nashProduct (nashBargainingSolution B) := by
  obtain ⟨x, hx, hx₁, hx₂⟩ := B.exists_strictlyIR
  exact (mul_pos (sub_pos.2 hx₁) (sub_pos.2 hx₂)).trans_le
    (le_nashProduct_nashBargainingSolution B ⟨hx, hx₁.le, hx₂.le⟩)

theorem disagreement_lt_nashBargainingSolution (B : BargainingProblem) :
    B.disagreement.1 < (nashBargainingSolution B).1 ∧
      B.disagreement.2 < (nashBargainingSolution B).2 := by
  obtain ⟨_, h₁, h₂⟩ := nashBargainingSolution_mem_individuallyRational B
  have hpos := nashProduct_nashBargainingSolution_pos B
  rw [BargainingProblem.nashProduct_apply] at hpos
  exact ⟨lt_of_le_of_ne h₁ fun heq => absurd hpos (by simp [← heq]),
    lt_of_le_of_ne h₂ fun heq => absurd hpos (by simp [← heq])⟩

/-- Strict concavity / AM-GM uniqueness: `nashBargainingSolution B` is the *unique* point in
`B.individuallyRational` attaining the maximum Nash product. -/
theorem nashBargainingSolution_unique_maximizer (B : BargainingProblem) {y : ℝ × ℝ}
    (hy : y ∈ B.individuallyRational)
    (hge : B.nashProduct (nashBargainingSolution B) ≤ B.nashProduct y) :
    y = nashBargainingSolution B := by
  set x := nashBargainingSolution B
  have ⟨_, _, hy₂⟩ := hy
  have hprod : (y.1 - B.disagreement.1) * (y.2 - B.disagreement.2) =
      (x.1 - B.disagreement.1) * (x.2 - B.disagreement.2) :=
    le_antisymm (le_nashProduct_nashBargainingSolution B hy) hge
  obtain ⟨hx₁, hx₂⟩ := disagreement_lt_nashBargainingSolution B
  set u₁ := x.1 - B.disagreement.1
  set u₂ := x.2 - B.disagreement.2
  set v₁ := y.1 - B.disagreement.1
  set v₂ := y.2 - B.disagreement.2
  have hu₁ : 0 < u₁ := sub_pos.2 hx₁
  have hu₂ : 0 < u₂ := sub_pos.2 hx₂
  let m : ℝ × ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm_le : B.nashProduct m ≤ u₁ * u₂ :=
    le_nashProduct_nashBargainingSolution B (B.convex_individuallyRational
      (nashBargainingSolution_mem_individuallyRational B) hy
      (by norm_num) (by norm_num) (by norm_num))
  have hm_prod : 4 * B.nashProduct m = (u₁ + v₁) * (u₂ + v₂) := by
    simp only [BargainingProblem.nashProduct, m, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, u₁, u₂, v₁, v₂]
    ring
  have hsq_nonpos : u₁ * (v₂ - u₂) ^ 2 ≤ 0 := by
    rw [show u₁ * (v₂ - u₂) ^ 2 =
        v₂ * (u₁ * v₂ + v₁ * u₂ - 2 * (u₁ * u₂)) + u₂ * (u₁ * u₂ - v₁ * v₂) by ring,
      hprod, sub_self, mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hy₂) (by nlinarith)
  have hv₂_eq : v₂ = u₂ := sub_eq_zero.1 <| sq_eq_zero_iff.1 <|
    le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos hu₁) (sq_nonneg _)
  have hv₁_eq : v₁ = u₁ := mul_right_cancel₀ hu₂.ne' (hv₂_eq ▸ hprod)
  ext <;> dsimp only [u₁, u₂, v₁, v₂] at hv₁_eq hv₂_eq <;> linarith

/-- A **bargaining solution** selects a feasible outcome `φ B ∈ B.feasible` for every bargaining
problem `B` ([JainMahdian2007], Definition 15.27). -/
@[expose] def IsBargainingSolution (φ : BargainingProblem → ℝ × ℝ) : Prop :=
  ∀ B : BargainingProblem, φ B ∈ B.feasible

/-- **Strong Pareto Optimality**: no feasible outcome weakly improves both players and strictly
improves at least one. -/
@[expose] def IsParetoOptimal (φ : BargainingProblem → ℝ × ℝ) : Prop :=
  ∀ B : BargainingProblem,
    ¬ ∃ p ∈ B.feasible, (φ B).1 ≤ p.1 ∧ (φ B).2 ≤ p.2 ∧ p ≠ φ B

/-- **Weak Pareto Optimality** ([JainMahdian2007], Definition 15.27 verbatim: "there is no point
`p ∈ X` with `p > φ(X)`, coordinate-wise"): no feasible outcome strictly improves both players. -/
@[expose] def IsWeaklyParetoOptimal (φ : BargainingProblem → ℝ × ℝ) : Prop :=
  ∀ B : BargainingProblem,
    ¬ ∃ p ∈ B.feasible, (φ B).1 < p.1 ∧ (φ B).2 < p.2

theorem IsParetoOptimal.isWeaklyParetoOptimal {φ : BargainingProblem → ℝ × ℝ}
    (hpo : IsParetoOptimal φ) : IsWeaklyParetoOptimal φ :=
  fun B ⟨p, hp, h₁, h₂⟩ => hpo B ⟨p, hp, h₁.le, h₂.le, fun heq => h₁.ne' (congr_arg Prod.fst heq)⟩

/-- **Symmetry** ([JainMahdian2007], Definition 15.27): on a symmetric bargaining problem, both
players receive equal utility `(φ B).1 = (φ B).2`. -/
@[expose] def IsSymmetricBargaining (φ : BargainingProblem → ℝ × ℝ) : Prop :=
  ∀ B : BargainingProblem, B.IsSymmetric → (φ B).1 = (φ B).2

/-- **Positive Affine Scale Invariance** ([JainMahdian2007], Section 15.6.3, pp. 404–405, combining
translation to `d = (0, 0)` and Definition 15.27 Scale Independence): independently rescaling each
player's utility by `u_i ↦ a_i u_i + b_i` (`a_i > 0`) transforms the chosen outcome identically. -/
@[expose] def IsScaleInvariant (φ : BargainingProblem → ℝ × ℝ) : Prop :=
  ∀ (B : BargainingProblem) (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (b₁ b₂ : ℝ),
    φ (B.mapAffine a₁ a₂ ha₁ ha₂ b₁ b₂) = (a₁ * (φ B).1 + b₁, a₂ * (φ B).2 + b₂)

/-- **Independence of Irrelevant Alternatives (IIA)** ([JainMahdian2007], Definition 15.27): if
`B₁` and `B₂` share the same disagreement point, `B₁.feasible ⊆ B₂.feasible`, and `φ B₂ ∈
B₁.feasible`, then `φ B₁ = φ B₂`. -/
@[expose] def SatisfiesIIA (φ : BargainingProblem → ℝ × ℝ) : Prop :=
  ∀ B₁ B₂ : BargainingProblem,
    B₁.disagreement = B₂.disagreement →
    B₁.feasible ⊆ B₂.feasible →
    φ B₂ ∈ B₁.feasible →
    φ B₁ = φ B₂

theorem nashBargainingSolution_isBargainingSolution :
    IsBargainingSolution nashBargainingSolution :=
  nashBargainingSolution_mem

theorem nashBargainingSolution_isParetoOptimal :
    IsParetoOptimal nashBargainingSolution := by
  rintro B ⟨p, hp, h₁, h₂, hne⟩
  obtain ⟨hd₁, hd₂⟩ := disagreement_lt_nashBargainingSolution B
  exact hne <| nashBargainingSolution_unique_maximizer B ⟨hp, hd₁.le.trans h₁, hd₂.le.trans h₂⟩ <|
    mul_le_mul (sub_le_sub_right h₁ _) (sub_le_sub_right h₂ _)
      (sub_nonneg.2 hd₂.le) (sub_nonneg.2 (hd₁.le.trans h₁))

theorem nashBargainingSolution_isSymmetric :
    IsSymmetricBargaining nashBargainingSolution := by
  intro B ⟨hd, hswap⟩
  set x := nashBargainingSolution B
  obtain ⟨hx_mem, hx₁, hx₂⟩ := nashBargainingSolution_mem_individuallyRational B
  have hprod_eq : B.nashProduct x ≤ B.nashProduct x.swap := by
    simp only [BargainingProblem.nashProduct, Prod.fst_swap, Prod.snd_swap, hd]
    exact (mul_comm _ _).le
  exact (congr_arg Prod.fst <| nashBargainingSolution_unique_maximizer B
    ⟨(hswap x).1 hx_mem, hd ▸ hx₂, hd.symm ▸ hx₁⟩ hprod_eq).symm

theorem nashBargainingSolution_isScaleInvariant :
    IsScaleInvariant nashBargainingSolution := by
  intro B a₁ a₂ ha₁ ha₂ b₁ b₂
  set B' := B.mapAffine a₁ a₂ ha₁ ha₂ b₁ b₂
  set x := nashBargainingSolution B
  obtain ⟨hx_mem, hx₁, hx₂⟩ := nashBargainingSolution_mem_individuallyRational B
  have hTxIR : (a₁ * x.1 + b₁, a₂ * x.2 + b₂) ∈ B'.individuallyRational :=
    ⟨⟨x, hx_mem, rfl⟩,
      by simpa only [B', BargainingProblem.mapAffine_disagreement, add_le_add_iff_right] using
          mul_le_mul_of_nonneg_left hx₁ ha₁.le,
      by simpa only [B', BargainingProblem.mapAffine_disagreement, add_le_add_iff_right] using
          mul_le_mul_of_nonneg_left hx₂ ha₂.le⟩
  refine (nashBargainingSolution_unique_maximizer B' hTxIR ?_).symm
  obtain ⟨⟨y, hy, hy_eq⟩, hy₁, hy₂⟩ := nashBargainingSolution_mem_individuallyRational B'
  rw [← hy_eq] at hy₁ hy₂ ⊢
  have hscale (z : ℝ × ℝ) :
      B'.nashProduct (a₁ * z.1 + b₁, a₂ * z.2 + b₂) = (a₁ * a₂) * B.nashProduct z := by
    simp only [BargainingProblem.nashProduct, B', BargainingProblem.mapAffine_disagreement]
    ring
  rw [hscale y, hscale x]
  exact mul_le_mul_of_nonneg_left (le_nashProduct_nashBargainingSolution B
    ⟨hy, le_of_mul_le_mul_left (le_of_add_le_add_right hy₁) ha₁,
      le_of_mul_le_mul_left (le_of_add_le_add_right hy₂) ha₂⟩) (mul_pos ha₁ ha₂).le

theorem nashBargainingSolution_satisfiesIIA :
    SatisfiesIIA nashBargainingSolution := by
  intro B₁ B₂ hd hsub hmem
  obtain ⟨_, hx₁, hx₂⟩ := nashBargainingSolution_mem_individuallyRational B₂
  refine (nashBargainingSolution_unique_maximizer B₁ ⟨hmem, hd.symm ▸ hx₁, hd.symm ▸ hx₂⟩ ?_).symm
  obtain ⟨hy_mem, hy₁, hy₂⟩ := nashBargainingSolution_mem_individuallyRational B₁
  simpa only [BargainingProblem.nashProduct, hd] using
    le_nashProduct_nashBargainingSolution B₂ ⟨hsub hy_mem, hd ▸ hy₁, hd ▸ hy₂⟩

/-- Supporting-hyperplane tangent inequality at normalized `(1, 1)`: if `(1, 1)` maximizes `y₁ y₂`
on `{y ∈ X | y₁, y₂ ≥ 0}` for a convex set `X`, then `y₁ + y₂ ≤ 2` for *every* `y ∈ X`. -/
private theorem sum_le_two_of_unit_nashMax {B : BargainingProblem} (hd : B.disagreement = (0, 0))
    (hx : nashBargainingSolution B = (1, 1)) {y : ℝ × ℝ} (hy : y ∈ B.feasible) :
    y.1 + y.2 ≤ 2 := by
  by_contra hgt
  set a : ℝ := y.1 - 1 with ha_def
  set b : ℝ := y.2 - 1 with hb_def
  have hab : 0 < a + b := by linarith [ha_def, hb_def]
  set D₁ : ℝ := |a| + |b| + 1 with hD₁_def
  set D₂ : ℝ := |a * b| + 1 with hD₂_def
  have hD₁ : 1 ≤ D₁ := by linarith [hD₁_def, abs_nonneg a, abs_nonneg b]
  have hD₂ : 0 < D₂ := by positivity
  let t : ℝ := min (1 / D₁) ((a + b) / (2 * D₂))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have htD₁ : t * D₁ ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have ht_le1 : t ≤ 1 := by nlinarith
  have htD₂ : t * (2 * D₂) ≤ a + b := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  let z : ℝ × ℝ := (1 - t) • ((1 : ℝ), (1 : ℝ)) + t • y
  have hz_eq : z = (1 + t * a, 1 + t * b) := by
    ext <;> simp only [z, a, b, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  have hcoord (r : ℝ) (hr : |r| ≤ D₁) : 0 ≤ 1 + t * r := by
    nlinarith [neg_abs_le r]
  have hzIR : z ∈ B.individuallyRational :=
    ⟨B.convex (hx ▸ nashBargainingSolution_mem B) hy (by linarith) ht_pos.le (by ring),
      hd ▸ hz_eq ▸ hcoord a (by linarith [hD₁_def, abs_nonneg b]),
      hd ▸ hz_eq ▸ hcoord b (by linarith [hD₁_def, abs_nonneg a])⟩
  have hle_max : B.nashProduct z ≤ 1 := by
    simpa [hx, BargainingProblem.nashProduct, hd] using le_nashProduct_nashBargainingSolution B hzIR
  have hz_prod : B.nashProduct z = 1 + t * (a + b + t * (a * b)) := by
    rw [BargainingProblem.nashProduct, hz_eq, hd]
    ring
  have hlin : 0 < a + b + t * (a * b) := by
    nlinarith [neg_abs_le (a * b), (by linarith [hD₂_def] : |a * b| ≤ D₂)]
  linarith [mul_pos ht_pos hlin]

/-- **Theorem 15.28 (Nash's bargaining uniqueness theorem)** (Nash 1950; [JainMahdian2007],
Definition 15.27 & Theorem 15.28, pp. 404–405): any bargaining solution satisfying Weak Pareto
Optimality, Symmetry, Positive Affine Scale Invariance, and Independence of Irrelevant Alternatives
equals `nashBargainingSolution`. -/
theorem eq_nashBargainingSolution_of_axioms {φ : BargainingProblem → ℝ × ℝ}
    (hsol : IsBargainingSolution φ)
    (hwpo : IsWeaklyParetoOptimal φ)
    (hsym : IsSymmetricBargaining φ)
    (hscale : IsScaleInvariant φ)
    (hiia : SatisfiesIIA φ) :
    φ = nashBargainingSolution := by
  funext B
  set d := B.disagreement
  set x := nashBargainingSolution B
  obtain ⟨hd₁, hd₂⟩ := disagreement_lt_nashBargainingSolution B
  set u₁ : ℝ := x.1 - d.1 with hu₁_def
  set u₂ : ℝ := x.2 - d.2 with hu₂_def
  have hu₁ : 0 < u₁ := sub_pos.2 hd₁
  have hu₂ : 0 < u₂ := sub_pos.2 hd₂
  have ha₁ : 0 < u₁⁻¹ := inv_pos.2 hu₁
  have ha₂ : 0 < u₂⁻¹ := inv_pos.2 hu₂
  set B' := B.mapAffine u₁⁻¹ u₂⁻¹ ha₁ ha₂ (-(u₁⁻¹ * d.1)) (-(u₂⁻¹ * d.2))
  have hd' : B'.disagreement = (0, 0) := by
    ext <;> simp only [B', BargainingProblem.mapAffine_disagreement] <;> ring
  have hx' : nashBargainingSolution B' = (1, 1) := by
    rw [nashBargainingSolution_isScaleInvariant]
    simp only [Prod.mk.injEq, ← sub_eq_add_neg, ← mul_sub]
    exact ⟨inv_mul_cancel₀ hu₁.ne', inv_mul_cancel₀ hu₂.ne'⟩
  obtain ⟨y₀, _, hy₀_max⟩ := B'.isCompact.exists_isMaxOn ⟨B'.disagreement, B'.disagreement_mem⟩
    ((continuous_fst.neg.max continuous_snd.neg).continuousOn :
      ContinuousOn (fun y : ℝ × ℝ => max (-y.1) (-y.2)) B'.feasible)
  let R : ℝ := max 1 (max (-y₀.1) (-y₀.2))
  have hR_one : 1 ≤ R := le_max_left _ _
  let H : Set (ℝ × ℝ) := {y : ℝ × ℝ | -R ≤ y.1 ∧ -R ≤ y.2 ∧ y.1 + y.2 ≤ 2}
  have h1_mem_H : ((1 : ℝ), (1 : ℝ)) ∈ H := ⟨by linarith, by linarith, by norm_num⟩
  have hsub_H : B'.feasible ⊆ H := fun y hy => by
    have hmax : max (-y.1) (-y.2) ≤ R := (isMaxOn_iff.1 hy₀_max y hy).trans (le_max_right 1 _)
    exact ⟨by linarith [le_max_left (-y.1) (-y.2)], by linarith [le_max_right (-y.1) (-y.2)],
      sum_le_two_of_unit_nashMax hd' hx' hy⟩
  have hH_convex : Convex ℝ H := by
    rintro p ⟨hp₁, hp₂, hps⟩ q ⟨hq₁, hq₂, hqs⟩ u v hu hv huv
    simp only [H, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hH_closed : IsClosed H := by
    simp only [H, Set.ofPred_and]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hH_compact : IsCompact H := ((isCompact_Icc (a := -R) (b := 2 + R)).prod
    (isCompact_Icc (a := -R) (b := 2 + R))).of_isClosed_subset hH_closed
    fun _ ⟨h₁, h₂, hs⟩ => ⟨⟨h₁, by linarith⟩, h₂, by linarith⟩
  let B'' : BargainingProblem :=
    ⟨H, (0, 0), ⟨by linarith, by linarith, by norm_num⟩, hH_convex, hH_compact,
      ⟨(1, 1), h1_mem_H, by norm_num, by norm_num⟩⟩
  have hB''_sym : B''.IsSymmetric := ⟨rfl, fun y => by
    simp only [B'', H, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
    exact ⟨fun ⟨h₁, h₂, hs⟩ => ⟨h₂, h₁, by linarith⟩, fun ⟨h₂, h₁, hs⟩ => ⟨h₁, h₂, by linarith⟩⟩⟩
  have hφB'' : φ B'' = (1, 1) := by
    obtain ⟨_, _, hsum⟩ := hsol B''
    have hsym_eq : (φ B'').1 = (φ B'').2 := hsym B'' hB''_sym
    have h1 : (φ B'').1 = 1 := le_antisymm (by linarith)
      (not_lt.1 fun hlt => hwpo B'' ⟨(1, 1), h1_mem_H, hlt, hsym_eq ▸ hlt⟩)
    exact Prod.ext h1 (hsym_eq.symm.trans h1)
  have hφB_scale : (u₁⁻¹ * (φ B).1 + -(u₁⁻¹ * d.1), u₂⁻¹ * (φ B).2 + -(u₂⁻¹ * d.2)) = (1, 1) :=
    (hscale B u₁⁻¹ u₂⁻¹ ha₁ ha₂ _ _).symm.trans <|
      (hiia B' B'' hd' hsub_H (hφB''.symm ▸ hx' ▸ nashBargainingSolution_mem B')).trans hφB''
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hφB_scale
  have h₁' := (inv_mul_eq_one₀ hu₁.ne').1 (show u₁⁻¹ * ((φ B).1 - d.1) = 1 by linarith)
  have h₂' := (inv_mul_eq_one₀ hu₂.ne').1 (show u₂⁻¹ * ((φ B).2 - d.2) = 1 by linarith)
  ext <;> linarith [hu₁_def, hu₂_def]

/-- **Theorem 15.28 (Nash's bargaining theorem, existence and uniqueness)** ([JainMahdian2007],
Definition 15.27 & Theorem 15.28, pp. 404–405): `nashBargainingSolution` is the unique bargaining
solution satisfying Weak Pareto Optimality, Symmetry, Positive Affine Scale Invariance, and
Independence of Irrelevant Alternatives (and likewise under Strong Pareto Optimality). -/
theorem existsUnique_nashBargainingSolution :
    ∃! φ : BargainingProblem → ℝ × ℝ,
      IsBargainingSolution φ ∧ IsWeaklyParetoOptimal φ ∧ IsSymmetricBargaining φ ∧
        IsScaleInvariant φ ∧ SatisfiesIIA φ :=
  ⟨nashBargainingSolution,
    ⟨nashBargainingSolution_isBargainingSolution,
      nashBargainingSolution_isParetoOptimal.isWeaklyParetoOptimal,
      nashBargainingSolution_isSymmetric,
      nashBargainingSolution_isScaleInvariant,
      nashBargainingSolution_satisfiesIIA⟩,
    fun _ ⟨hsol, hwpo, hsym, hscale, hiia⟩ =>
      eq_nashBargainingSolution_of_axioms hsol hwpo hsym hscale hiia⟩

theorem existsUnique_nashBargainingSolution_paretoOptimal :
    ∃! φ : BargainingProblem → ℝ × ℝ,
      IsBargainingSolution φ ∧ IsParetoOptimal φ ∧ IsSymmetricBargaining φ ∧
        IsScaleInvariant φ ∧ SatisfiesIIA φ :=
  ⟨nashBargainingSolution,
    ⟨nashBargainingSolution_isBargainingSolution,
      nashBargainingSolution_isParetoOptimal,
      nashBargainingSolution_isSymmetric,
      nashBargainingSolution_isScaleInvariant,
      nashBargainingSolution_satisfiesIIA⟩,
    fun _ ⟨hsol, hpo, hsym, hscale, hiia⟩ =>
      eq_nashBargainingSolution_of_axioms hsol hpo.isWeaklyParetoOptimal hsym hscale hiia⟩

end NashBargaining

end Cslib.GameTheory
