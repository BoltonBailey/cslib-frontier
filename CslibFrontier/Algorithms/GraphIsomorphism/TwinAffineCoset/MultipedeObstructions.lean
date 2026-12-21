/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Multipede
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.WeisfeilerLeman
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Internal.MultipedeFiber
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Algebraic classification, fractional isomorphism, `2`-WL, and `STS(9)` multipede obstructions

Classifies automorphisms and isomorphisms of uncolored spine-anchored multipedes
(`card_multipedeVertex_of_isThreeUniform`, `multipedeFlipIso`, `multipedeAutMulEquiv`,
`subsingleton_aut_multipedeGraph_of_injective`, `nonempty_iso_multipedeGraph_iff_sub_mem_range`),
constructs exact rational doubly-stochastic fractional isomorphisms (`IsFractionalIso`,
`multipedeFractionalIsoMatrix`, `isFractionalIso_multipedeFractionalIsoMatrix`), proves `2`-WL
single-graph foot collapse and two-graph histogram indistinguishability under linear
`3`-uniformity (`wlColoring_two_feet_eq_of_isLinearThreeUniform`,
`wlHistogram_two_multipedeGraph_eq`), and instantiates the `89`-vertex strictly rigid `STS(9)`
(`AG(2, 3)`) obstruction bundle (`sts9Matrix`, `sts9_multipede_obstruction`).
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset

open SimpleGraph Finset Internal
open Cslib.ForMathlib.Equiv (exists_apply_eq_iff_map_univ_eq)

/-! ### Vertex count, flip isomorphisms, and exact automorphism classification -/

/-- Exact vertex count of a `3`-uniform spine-anchored multipede: `3 * s + 5 * m + 2`. -/
theorem card_multipedeVertex_of_isThreeUniform {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (h3 : IsThreeUniform A) (b : Fin m → ZMod 2) :
    Fintype.card (MultipedeVertex m s A b) = 3 * s + 5 * m + 2 := by
  have hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card :=
    fun j => (h3 j).symm ▸ (by decide : 2 ≤ 3)
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := vertexFiber (A := A) (b := b)) (fun _ _ => Finset.mem_univ _)]
  simp_rw [card_filter_vertexFiber A hrow b]
  have hpar : (∑ j : Fin m, fiberCard A (.parity j)) = 4 * m := by
    have h4 (j : Fin m) : fiberCard A (.parity j) = 4 := by
      simp only [fiberCard]
      rw [h3 j]
      rfl
    simp [h4, Nat.mul_comm]
  rw [sum_multipedeFiber, hpar]
  simp only [fiberCard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Any solution `γ` of `A.mulVec γ = b₁ - b₂` induces an explicit graph isomorphism
`multipedeGraph A b₁ ≃g multipedeGraph A b₂` fixing the spine and flipping each foot pair `i`
by `γ i`. -/
def multipedeFlipIso {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b₁ b₂ : Fin m → ZMod 2) (γ : Fin s → ZMod 2) (hγ : A.mulVec γ = b₁ - b₂) :
    multipedeGraph A b₁ ≃g multipedeGraph A b₂ where
  toEquiv := multipedeShiftEquiv γ (fun _ k => γ k.val) fun j => by
    rw [← mulVec_eq_sum_support A γ j, hγ, Pi.sub_apply, sub_eq_add_neg, CharTwo.neg_eq]
  map_rel_iff' {x y} := by
    cases x <;> cases y
    all_goals try solve | simp [multipedeShiftEquiv]
    simp only [multipedeShiftEquiv, Equiv.coe_fn_mk, multipedeGraph_adj_foot_foot, ne_eq]
    exact and_congr_right fun h => by
      rw [h]
      exact not_congr add_right_cancel_iff

/-- `multipedeFlipIso` shifts each foot `foot i x` by `γ i`. -/
@[simp] theorem multipedeFlipIso_foot {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b₁ b₂ : Fin m → ZMod 2) (γ : Fin s → ZMod 2) (hγ : A.mulVec γ = b₁ - b₂)
    (i : Fin s) (x : ZMod 2) :
    multipedeFlipIso A b₁ b₂ γ hγ (.foot i x) = .foot i (x + γ i) := by rfl

private theorem multipede_iso_eq_flipIso {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    {b₁ b₂ : Fin m → ZMod 2} (φ : multipedeGraph A b₁ ≃g multipedeGraph A b₂) :
    ∃ (γ : Fin s → ZMod 2) (hγ : A.mulVec γ = b₁ - b₂), φ = multipedeFlipIso A b₁ b₂ γ hγ := by
  have hfib := vertexFiber_iso_eq A hs hrow φ
  have hfoot (i : Fin s) (x : ZMod 2) : ∃ y : ZMod 2, φ (.foot i x) = .foot i y := by
    have h := hfib (.foot i x)
    cases hφ : φ (.foot i x) <;> rw [hφ] at h <;> simp only [vertexFiber] at h <;> cases h
    exact ⟨_, rfl⟩
  let γ : Fin s → ZMod 2 := fun i => if φ (.foot i 0) = .foot i 0 then 0 else 1
  have hγ_foot (i : Fin s) (x : ZMod 2) : φ (.foot i x) = .foot i (x + γ i) := by
    obtain ⟨y₀, hy₀⟩ := hfoot i 0
    have hγi : γ i = y₀ := by
      dsimp only [γ]
      rw [hy₀]
      rcases ZMod.eq_zero_or_one y₀ with rfl | rfl <;> simp
    rw [hγi]
    rcases ZMod.eq_zero_or_one x with rfl | rfl
    · simpa using hy₀
    · obtain ⟨y₁, hy₁⟩ := hfoot i 1
      have hne : y₀ ≠ y₁ := fun heq =>
        zero_ne_one (by injection φ.injective (hy₀.trans (heq ▸ hy₁.symm)))
      have hy1 : y₁ = 1 + y₀ := by
        rcases ZMod.eq_zero_or_one y₀ with rfl | rfl <;>
          rcases ZMod.eq_zero_or_one y₁ with rfl | rfl <;>
          first | exact absurd rfl hne | rfl
      exact hy1 ▸ hy₁
  have hparity (j : Fin m) (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b₁ j) :
      ∃ (α' : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα' : ∑ u, α' u = b₂ j),
        φ (.parity j α hα) = .parity j α' hα' ∧ ∀ u, α' u = α u + γ u.val := by
    have h := hfib (.parity j α hα)
    cases hφ : φ (.parity j α hα) <;> rw [hφ] at h <;> simp only [vertexFiber] at h <;> cases h
    rename_i α' hα'
    refine ⟨α', hα', rfl, fun u => ?_⟩
    have hadj : (multipedeGraph A b₂).Adj (.parity j α' hα') (.foot u.val (α u + γ u.val)) := by
      rw [← hφ, ← hγ_foot u.val (α u), φ.map_adj_iff]
      exact (multipedeGraph_adj_parity_foot ..).2 ⟨u.property, rfl⟩
    exact ((multipedeGraph_adj_parity_foot j α' hα' u.val _).1 hadj).2
  have hγ : A.mulVec γ = b₁ - b₂ := funext fun j => by
    obtain ⟨u₀⟩ := nonempty_row_support hrow j
    let α : {i : Fin s // A j i ≠ 0} → ZMod 2 := fun u => if u = u₀ then b₁ j else 0
    have hα : ∑ u, α u = b₁ j := by simp [α]
    obtain ⟨α', hα', -, hα'eq⟩ := hparity j α hα
    have hsum : ∑ u, (α u + γ u.val) = b₂ j := by simpa [hα'eq] using hα'
    rw [Finset.sum_add_distrib, hα, ← mulVec_eq_sum_support A γ j] at hsum
    rw [Pi.sub_apply, sub_eq_add_neg, CharTwo.neg_eq]
    simpa [← add_assoc, CharTwo.add_self_eq_zero] using congrArg (b₁ j + ·) hsum
  refine ⟨γ, hγ, ?_⟩
  ext x
  have h := hfib x
  cases x with
  | foot i bit => exact hγ_foot i bit
  | parity j α hα =>
    obtain ⟨α', hα', hφeq, hα'eq⟩ := hparity j α hα
    rw [hφeq]
    simp only [multipedeFlipIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, multipedeShiftEquiv,
      MultipedeVertex.parity.injEq, heq_eq_eq, true_and]
    exact funext hα'eq
  | segHub _ | clsHub _ | tailMid | tailLeaf =>
    cases hφ : φ _ <;> rw [hφ] at h <;> simp only [vertexFiber] at h <;> cases h
    rfl

private theorem flipVec_eq_of_eq_flipIso {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} {φ : multipedeGraph A b ≃g multipedeGraph A b}
    {γ : Fin s → ZMod 2} {hγ : A.mulVec γ = b - b}
    (hφ : φ = multipedeFlipIso A b b γ hγ) :
    (fun i => if φ (.foot i 0) = .foot i 0 then (0 : ZMod 2) else 1) = γ := by
  funext i
  have h1 : φ (.foot i 0) = .foot i (γ i) := by
    simpa [multipedeFlipIso_foot] using congrArg (fun f => f (.foot i 0)) hφ
  rw [h1]
  rcases ZMod.eq_zero_or_one (γ i) with hgi | hgi <;> simp [hgi]

private theorem multipedeAutMulEquiv_left_inv {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (φ : multipedeGraph A b ≃g multipedeGraph A b)
    (hker : A.mulVec (fun i => if φ (.foot i 0) = .foot i 0 then (0 : ZMod 2) else 1) = b - b) :
    multipedeFlipIso A b b (fun i => if φ (.foot i 0) = .foot i 0 then 0 else 1) hker = φ := by
  obtain ⟨γ, hγ, hφ⟩ := multipede_iso_eq_flipIso A hs hrow φ
  have hγeq := flipVec_eq_of_eq_flipIso hφ
  ext x
  rw [congrArg (fun f => f x) hφ]
  cases x with
  | foot _ _ => simp [multipedeFlipIso_foot, hγeq]
  | parity _ _ _ =>
    simp only [multipedeFlipIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, multipedeShiftEquiv,
      MultipedeVertex.parity.injEq, heq_eq_eq, true_and]
    funext u
    exact congrArg (_ + ·) (congrFun hγeq u.val)
  | segHub _ | clsHub _ | tailMid | tailLeaf => rfl

private theorem multipedeAutMulEquiv_map_mul {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (φ ψ : multipedeGraph A b ≃g multipedeGraph A b) (i : Fin s) :
    (if (φ * ψ) (.foot i 0) = .foot i 0 then (0 : ZMod 2) else 1) =
      (if φ (.foot i 0) = .foot i 0 then 0 else 1) +
        (if ψ (.foot i 0) = .foot i 0 then 0 else 1) := by
  obtain ⟨γφ, _, hφ⟩ := multipede_iso_eq_flipIso A hs hrow φ
  obtain ⟨γψ, _, hψ⟩ := multipede_iso_eq_flipIso A hs hrow ψ
  have hφf (x : ZMod 2) : φ (.foot i x) = .foot i (x + γφ i) := by
    simpa [multipedeFlipIso_foot] using congrArg (fun f => f (.foot i x)) hφ
  have hψf (x : ZMod 2) : ψ (.foot i x) = .foot i (x + γψ i) := by
    simpa [multipedeFlipIso_foot] using congrArg (fun f => f (.foot i x)) hψ
  have hmul : (φ * ψ) (.foot i 0) = .foot i (γψ i + γφ i) := by
    rw [RelIso.mul_apply, hψf 0, zero_add, hφf]
  simp only [hmul, show φ (.foot i 0) = .foot i (γφ i) by simpa using hφf 0,
    show ψ (.foot i 0) = .foot i (γψ i) by simpa using hψf 0,
    MultipedeVertex.foot.injEq, true_and]
  exact (show ∀ x y : ZMod 2,
    (if y + x = 0 then (0 : ZMod 2) else 1) =
      (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1) by decide) (γφ i) (γψ i)

/-- Explicit group isomorphism between the automorphism group `multipedeGraph A b ≃g
multipedeGraph A b` and `Multiplicative (LinearMap.ker A.mulVecLin)`. -/
def multipedeAutMulEquiv {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) :
    (multipedeGraph A b ≃g multipedeGraph A b) ≃*
      Multiplicative (LinearMap.ker A.mulVecLin) where
  toFun φ := Multiplicative.ofAdd ⟨fun i => if φ (.foot i 0) = .foot i 0 then 0 else 1, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    obtain ⟨γ, hγ, hφ⟩ := multipede_iso_eq_flipIso A hs hrow φ
    rw [flipVec_eq_of_eq_flipIso hφ, hγ, sub_self]⟩
  invFun g :=
    multipedeFlipIso A b b (Multiplicative.toAdd g).val
      ((LinearMap.mem_ker.1 (Multiplicative.toAdd g).property).trans (sub_self b).symm)
  left_inv φ := multipedeAutMulEquiv_left_inv A hs hrow b φ _
  right_inv g := Multiplicative.toAdd.injective <| Subtype.ext <| by
    have hker : A.mulVec (Multiplicative.toAdd g).val = b - b :=
      (LinearMap.mem_ker.1 (Multiplicative.toAdd g).property).trans (sub_self b).symm
    simpa only [toAdd_ofAdd] using
      flipVec_eq_of_eq_flipIso (φ := multipedeFlipIso A b b (Multiplicative.toAdd g).val hker) rfl
  map_mul' φ ψ := Multiplicative.toAdd.injective <| Subtype.ext <| funext fun i => by
    simpa only [toAdd_mul, toAdd_ofAdd, Submodule.coe_add, Pi.add_apply] using
      multipedeAutMulEquiv_map_mul A hs hrow b φ ψ i

/-- The inverse of `multipedeAutMulEquiv` shifts each foot `foot i x` by `(toAdd γ).val i`. -/
@[simp] theorem multipedeAutMulEquiv_symm_foot {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (γ : Multiplicative (LinearMap.ker A.mulVecLin))
    (i : Fin s) (x : ZMod 2) :
    (multipedeAutMulEquiv A hs hrow b).symm γ (.foot i x) =
      MultipedeVertex.foot i (x + (Multiplicative.toAdd γ).val i) := by rfl

/-- **Strict rigidity of full-column-rank multipedes:** when `A.mulVecLin` is injective,
`multipedeGraph A b` has no nontrivial automorphisms (`|Aut| = 1`). -/
theorem subsingleton_aut_multipedeGraph_of_injective {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (hinj : Function.Injective A.mulVecLin) (b : Fin m → ZMod 2) :
    Subsingleton (multipedeGraph A b ≃g multipedeGraph A b) := by
  refine ⟨fun φ₁ φ₂ => ?_⟩
  obtain ⟨γ₁, hγ₁, rfl⟩ := multipede_iso_eq_flipIso A hs hrow φ₁
  obtain ⟨γ₂, hγ₂, rfl⟩ := multipede_iso_eq_flipIso A hs hrow φ₂
  have h1 : γ₁ = 0 := hinj (by simpa [Matrix.mulVecLin_apply] using hγ₁)
  have h2 : γ₂ = 0 := hinj (by simpa [Matrix.mulVecLin_apply] using hγ₂)
  subst h1
  subst h2
  rfl

/-- **Exact isomorphism classification of uncolored multipedes:** `multipedeGraph A b₁` and
`multipedeGraph A b₂` are isomorphic iff `b₁ - b₂ ∈ LinearMap.range A.mulVecLin`. -/
theorem nonempty_iso_multipedeGraph_iff_sub_mem_range {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b₁ b₂ : Fin m → ZMod 2) :
    Nonempty (multipedeGraph A b₁ ≃g multipedeGraph A b₂) ↔
      b₁ - b₂ ∈ LinearMap.range A.mulVecLin := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨γ, hγ, -⟩ := multipede_iso_eq_flipIso A hs hrow φ
    exact ⟨γ, hγ⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨multipedeFlipIso A b₁ b₂ γ hγ⟩

/-! ### Rational fractional isomorphism across arbitrary twists -/

/-- `S` is a rational doubly-stochastic fractional isomorphism from `G` to `H`: all entries are
nonnegative, all rows and columns sum to `1`, and `S * H.adjMatrix ℚ = G.adjMatrix ℚ * S`. -/
@[expose] def IsFractionalIso {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (S : Matrix V W ℚ) : Prop :=
  (∀ u v, 0 ≤ S u v) ∧
  (∀ u, ∑ v, S u v = 1) ∧
  (∀ v, ∑ u, S u v = 1) ∧
  S * H.adjMatrix ℚ = G.adjMatrix ℚ * S

/-- The block-uniform rational matrix intertwining the fiber partitions of `multipedeGraph A b₁`
and `multipedeGraph A b₂`. -/
@[expose] def multipedeFractionalIsoMatrix {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b₁ b₂ : Fin m → ZMod 2) :
    Matrix (MultipedeVertex m s A b₁) (MultipedeVertex m s A b₂) ℚ :=
  fun u v =>
    match u, v with
    | .tailLeaf, .tailLeaf => 1
    | .tailMid, .tailMid => 1
    | .segHub i₁, .segHub i₂ => if i₁ = i₂ then 1 else 0
    | .clsHub j₁, .clsHub j₂ => if j₁ = j₂ then 1 else 0
    | .foot i₁ _, .foot i₂ _ => if i₁ = i₂ then (1 : ℚ) / 2 else 0
    | .parity j₁ _ _, .parity j₂ _ _ =>
      if j₁ = j₂ then
        (1 : ℚ) / (2 ^ ((Finset.univ.filter fun i : Fin s => A j₁ i ≠ 0).card - 1))
      else 0
    | _, _ => 0

private theorem multipedeFractionalIsoMatrix_eq_fiber {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (b₁ b₂ : Fin m → ZMod 2)
    (u : MultipedeVertex m s A b₁) (v : MultipedeVertex m s A b₂) :
    multipedeFractionalIsoMatrix A b₁ b₂ u v =
      if vertexFiber u = vertexFiber v then (1 : ℚ) / (fiberCard A (vertexFiber u) : ℚ) else 0 := by
  cases u <;> cases v <;> simp [multipedeFractionalIsoMatrix, vertexFiber, fiberCard]

private theorem fiberCard_pos {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (f : MultipedeFiber m s) : 0 < fiberCard A f := by
  cases f <;> simp [fiberCard]

/-- Every entry of `multipedeFractionalIsoMatrix` is nonnegative. -/
theorem multipedeFractionalIsoMatrix_nonneg {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b₁ b₂ : Fin m → ZMod 2) (u : MultipedeVertex m s A b₁) (v : MultipedeVertex m s A b₂) :
    0 ≤ multipedeFractionalIsoMatrix A b₁ b₂ u v := by
  rw [multipedeFractionalIsoMatrix_eq_fiber]
  split_ifs <;> positivity

/-- Every row of `multipedeFractionalIsoMatrix` sums to `1`. -/
theorem multipedeFractionalIsoMatrix_row_sum {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b₁ b₂ : Fin m → ZMod 2) (u : MultipedeVertex m s A b₁) :
    ∑ v : MultipedeVertex m s A b₂, multipedeFractionalIsoMatrix A b₁ b₂ u v = 1 := by
  simp_rw [multipedeFractionalIsoMatrix_eq_fiber, eq_comm (a := vertexFiber u)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_filter_vertexFiber A hrow b₂ (vertexFiber u)]
  have hne : (fiberCard A (vertexFiber u) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (fiberCard_pos A _).ne'
  exact mul_one_div_cancel hne

/-- Every column of `multipedeFractionalIsoMatrix` sums to `1`. -/
theorem multipedeFractionalIsoMatrix_col_sum {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b₁ b₂ : Fin m → ZMod 2) (v : MultipedeVertex m s A b₂) :
    ∑ u : MultipedeVertex m s A b₁, multipedeFractionalIsoMatrix A b₁ b₂ u v = 1 := by
  have hsym (u : MultipedeVertex m s A b₁) :
      multipedeFractionalIsoMatrix A b₁ b₂ u v = multipedeFractionalIsoMatrix A b₂ b₁ v u := by
    rw [multipedeFractionalIsoMatrix_eq_fiber, multipedeFractionalIsoMatrix_eq_fiber]
    by_cases h : vertexFiber u = vertexFiber v
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hsym]
  exact multipedeFractionalIsoMatrix_row_sum A hrow b₂ b₁ v

private theorem sum_adj_indicator_fiber {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (u : MultipedeVertex m s A b) (f : MultipedeFiber m s) :
    (∑ w : MultipedeVertex m s A b,
      (if (multipedeGraph A b).Adj u w then (1 : ℚ) else 0) *
        (if vertexFiber w = f then (1 : ℚ) / (fiberCard A f : ℚ) else 0)) =
      (fiberNeighborCount A (vertexFiber u) f : ℚ) / (fiberCard A f : ℚ) := by
  have hrew (w : MultipedeVertex m s A b) :
      (if (multipedeGraph A b).Adj u w then (1 : ℚ) else 0) *
        (if vertexFiber w = f then (1 : ℚ) / (fiberCard A f : ℚ) else 0) =
      if w ∈ ((multipedeGraph A b).neighborFinset u).filter (vertexFiber · = f) then
        (1 : ℚ) / (fiberCard A f : ℚ) else 0 := by
    simp only [Finset.mem_filter, mem_neighborFinset]
    by_cases h1 : (multipedeGraph A b).Adj u w <;>
      by_cases h2 : vertexFiber w = f <;> simp [h1, h2]
  simp_rw [hrew]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    card_neighborFinset_filter_vertexFiber A hrow b u f, mul_one_div]

/-- **Exact rational fractional isomorphism commutation across arbitrary twists:**
`S * A(G_{b₂}) = A(G_{b₁}) * S` holds identically over `ℚ` for every `b₁, b₂`, defeating fractional
isomorphism (LP, Sinkhorn, and Sherali–Adams level-1) relaxations even when `G_{b₁} ≄g G_{b₂}` and
both graphs are strictly rigid. -/
theorem multipedeFractionalIsoMatrix_mul_adj {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b₁ b₂ : Fin m → ZMod 2) :
    multipedeFractionalIsoMatrix A b₁ b₂ * (multipedeGraph A b₂).adjMatrix ℚ =
      (multipedeGraph A b₁).adjMatrix ℚ * multipedeFractionalIsoMatrix A b₁ b₂ := by
  ext u v
  simp only [Matrix.mul_apply, adjMatrix_apply, multipedeFractionalIsoMatrix_eq_fiber]
  have hL : (∑ w : MultipedeVertex m s A b₂,
      (if vertexFiber u = vertexFiber w then (1 : ℚ) / (fiberCard A (vertexFiber u) : ℚ) else 0) *
        (if (multipedeGraph A b₂).Adj w v then (1 : ℚ) else 0)) =
      (fiberNeighborCount A (vertexFiber v) (vertexFiber u) : ℚ) /
        (fiberCard A (vertexFiber u) : ℚ) := by
    rw [← sum_adj_indicator_fiber A hrow b₂ v (vertexFiber u)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hcomm : (multipedeGraph A b₂).Adj v w ↔ (multipedeGraph A b₂).Adj w v :=
      (multipedeGraph A b₂).adj_comm v w
    by_cases h1 : (multipedeGraph A b₂).Adj w v <;>
      by_cases h2 : vertexFiber u = vertexFiber w <;>
      simp [h1, h2, hcomm, eq_comm]
  have hR : (∑ w : MultipedeVertex m s A b₁,
      (if (multipedeGraph A b₁).Adj u w then (1 : ℚ) else 0) *
        (if vertexFiber w = vertexFiber v then (1 : ℚ) / (fiberCard A (vertexFiber w) : ℚ)
          else 0)) =
      (fiberNeighborCount A (vertexFiber u) (vertexFiber v) : ℚ) /
        (fiberCard A (vertexFiber v) : ℚ) := by
    rw [← sum_adj_indicator_fiber A hrow b₁ u (vertexFiber v)]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : vertexFiber w = vertexFiber v <;> simp [h]
  rw [hL, hR]
  have hcu : (fiberCard A (vertexFiber u) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (fiberCard_pos A _).ne'
  have hcv : (fiberCard A (vertexFiber v) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (fiberCard_pos A _).ne'
  rw [div_eq_div_iff hcu hcv, mul_comm, ← Nat.cast_mul,
    fiberCard_mul_fiberNeighborCount_comm A hrow (vertexFiber v) (vertexFiber u),
    Nat.cast_mul, mul_comm]

/-- `multipedeFractionalIsoMatrix A b₁ b₂` is an exact rational doubly-stochastic fractional
isomorphism between `multipedeGraph A b₁` and `multipedeGraph A b₂` whenever every row of `A`
has weight at least `2`. -/
theorem isFractionalIso_multipedeFractionalIsoMatrix {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b₁ b₂ : Fin m → ZMod 2) :
    IsFractionalIso (multipedeGraph A b₁) (multipedeGraph A b₂)
      (multipedeFractionalIsoMatrix A b₁ b₂) :=
  ⟨multipedeFractionalIsoMatrix_nonneg A b₁ b₂,
   multipedeFractionalIsoMatrix_row_sum A hrow b₁ b₂,
   multipedeFractionalIsoMatrix_col_sum A hrow b₁ b₂,
   multipedeFractionalIsoMatrix_mul_adj A hrow b₁ b₂⟩

/-! ### `2`-WL single-graph foot collapse and two-graph histogram indistinguishability -/

private def vertexVal {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} : MultipedeVertex m s A b → Fin s → Option (ZMod 2)
  | .foot i x, k => if k = i then some x else none
  | .parity j α _, k => if h : A j k ≠ 0 then some (α ⟨k, h⟩) else none
  | .segHub _, _ | .clsHub _, _ | .tailMid, _ | .tailLeaf, _ => none

private def localShift {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b₁ b₂ : Fin m → ZMod 2} (u : MultipedeVertex m s A b₁) (w : MultipedeVertex m s A b₂)
    (k : Fin s) : Option (ZMod 2) :=
  match vertexVal u k, vertexVal w k with
  | some x, some y => some (x + y)
  | _, _ => none

private def PairRel {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b₁ b₂ : Fin m → ZMod 2}
    (u : Fin 2 → MultipedeVertex m s A b₁) (w : Fin 2 → MultipedeVertex m s A b₂) : Prop :=
  (∀ t : Fin 2, vertexFiber (u t) = vertexFiber (w t)) ∧
    ∀ k : Fin s, ∀ d₀ d₁ : ZMod 2,
      localShift (u 0) (w 0) k = some d₀ → localShift (u 1) (w 1) k = some d₁ → d₀ = d₁

private theorem zmod2_add_eq_iff {x₁ y₁ x₂ y₂ : ZMod 2} (h : x₁ + y₁ = x₂ + y₂) :
    x₁ = x₂ ↔ y₁ = y₂ :=
  (show ∀ a b c d : ZMod 2, a + b = c + d → (a = c ↔ b = d) by decide) x₁ y₁ x₂ y₂ h

private theorem pairRel_eq_and_adj_iff {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b₁ b₂ : Fin m → ZMod 2}
    {u₁ u₂ : MultipedeVertex m s A b₁} {w₁ w₂ : MultipedeVertex m s A b₂}
    (hf1 : vertexFiber u₁ = vertexFiber w₁) (hf2 : vertexFiber u₂ = vertexFiber w₂)
    (hshift : ∀ k d₁ d₂,
      localShift u₁ w₁ k = some d₁ → localShift u₂ w₂ k = some d₂ → d₁ = d₂) :
    (u₁ = u₂ ↔ w₁ = w₂) ∧ ((multipedeGraph A b₁).Adj u₁ u₂ ↔ (multipedeGraph A b₂).Adj w₁ w₂) := by
  have hfp {i : Fin s} {x y : ZMod 2} {j : Fin m}
      {α β : {k : Fin s // A j k ≠ 0} → ZMod 2}
      (hs : ∀ hi : A j i ≠ 0, x + y = α ⟨i, hi⟩ + β ⟨i, hi⟩) :
      (∃ hi : A j i ≠ 0, α ⟨i, hi⟩ = x) ↔ ∃ hi : A j i ≠ 0, β ⟨i, hi⟩ = y :=
    exists_congr fun hi => by
      simpa only [eq_comm] using zmod2_add_eq_iff (hs hi)
  cases u₁ <;> cases w₁ <;> simp only [vertexFiber] at hf1 <;> cases hf1 <;>
    cases u₂ <;> cases w₂ <;> simp only [vertexFiber] at hf2 <;> cases hf2
  all_goals try solve | simp
  · rename_i i₁ x₁ y₁ i₂ x₂ y₂
    by_cases hi : i₁ = i₂
    · subst hi
      have hb := zmod2_add_eq_iff (hshift i₁ (x₁ + y₁) (x₂ + y₂)
        (by simp [localShift, vertexVal]) (by simp [localShift, vertexVal]))
      simp [hb]
    · simp [hi]
  · rename_i i x y j α hα β hβ
    exact ⟨by simp, by
      simpa only [multipedeGraph_adj_foot_parity] using hfp fun hi =>
        hshift i _ _ (by simp [localShift, vertexVal]) (by simp [localShift, vertexVal, hi])⟩
  · rename_i j α hα β hβ i x y
    exact ⟨by simp, by
      simpa only [multipedeGraph_adj_parity_foot] using hfp fun hi =>
        (hshift i _ _ (by simp [localShift, vertexVal, hi]) (by simp [localShift, vertexVal])).symm⟩
  · rename_i j₁ α₁ hα₁ β₁ hβ₁ j₂ α₂ hα₂ β₂ hβ₂
    refine ⟨?_, by simp⟩
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [MultipedeVertex.parity.injEq, true_and, heq_eq_eq, funext_iff]
      exact forall_congr' fun k =>
        zmod2_add_eq_iff (hshift k.val (α₁ k + β₁ k) (α₂ k + β₂ k)
          (by simp [localShift, vertexVal, k.property])
          (by simp [localShift, vertexVal, k.property]))
    · simp [hj]

private theorem pairRel_tupleAtom {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b₁ b₂ : Fin m → ZMod 2}
    {u : Fin 2 → MultipedeVertex m s A b₁} {w : Fin 2 → MultipedeVertex m s A b₂}
    (hR : PairRel u w) :
    (multipedeGraph A b₁).tupleAtom u = (multipedeGraph A b₂).tupleAtom w := by
  rw [tupleAtom_eq_iff]
  intro t₁ t₂
  refine pairRel_eq_and_adj_iff (hR.1 t₁) (hR.1 t₂) fun k d₁ d₂ h1 h2 => ?_
  fin_cases t₁ <;> fin_cases t₂
  · exact Option.some.inj (h1.symm.trans h2)
  · exact hR.2 k d₁ d₂ h1 h2
  · exact (hR.2 k d₂ d₁ h2 h1).symm
  · exact Option.some.inj (h1.symm.trans h2)

private def combinedShift {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b₁ b₂ : Fin m → ZMod 2}
    (u : Fin 2 → MultipedeVertex m s A b₁) (w : Fin 2 → MultipedeVertex m s A b₂)
    (k : Fin s) : Option (ZMod 2) :=
  match localShift (u 0) (w 0) k with
  | some d => some d
  | none => localShift (u 1) (w 1) k

private def shiftDom {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} : MultipedeVertex m s A b → Finset (Fin s)
  | .foot i _ => {i}
  | .parity j _ _ => Finset.univ.filter fun i : Fin s => A j i ≠ 0
  | .segHub _ | .clsHub _ | .tailMid | .tailLeaf => ∅

private theorem localShift_isSome_iff_mem_shiftDom {m s : ℕ}
    {A : Matrix (Fin m) (Fin s) (ZMod 2)} {b₁ b₂ : Fin m → ZMod 2}
    {u : MultipedeVertex m s A b₁} {w : MultipedeVertex m s A b₂}
    (hf : vertexFiber u = vertexFiber w) (k : Fin s) :
    (localShift u w k).isSome ↔ k ∈ shiftDom u := by
  cases u <;> cases w <;> simp only [vertexFiber] at hf <;> cases hf
  · rename_i i _ _
    by_cases hki : k = i <;> simp [hki, localShift, vertexVal, shiftDom]
  · rename_i j _ _ _ _
    by_cases hjk : A j k ≠ 0 <;> simp [hjk, localShift, vertexVal, shiftDom]
  all_goals simp [localShift, vertexVal, shiftDom]

private theorem exists_parity_of_supp_subset_shiftDom_union {m s : ℕ}
    {A : Matrix (Fin m) (Fin s) (ZMod 2)} (hlin : IsLinearThreeUniform A) {b₁ : Fin m → ZMod 2}
    {u : Fin 2 → MultipedeVertex m s A b₁} {j : Fin m}
    (hfull : (Finset.univ.filter fun i : Fin s => A j i ≠ 0) ⊆ shiftDom (u 0) ∪ shiftDom (u 1)) :
    ∃ (t : Fin 2) (α : _) (hα : _), u t = .parity j α hα := by
  let suppJ : Finset (Fin s) := Finset.univ.filter fun i : Fin s => A j i ≠ 0
  by_contra hneither
  push Not at hneither
  have hcard_inter (v : MultipedeVertex m s A b₁) (hv : ∀ α hα, v ≠ .parity j α hα) :
      (suppJ ∩ shiftDom v).card ≤ 1 := by
    cases v with
    | foot i _ => exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp [shiftDom])
    | parity j' α hα =>
      have hne : j ≠ j' := fun h => by
        subst h
        exact hv α hα rfl
      have heq : suppJ ∩ shiftDom (.parity j' α hα) =
          Finset.univ.filter fun i : Fin s => A j i ≠ 0 ∧ A j' i ≠ 0 := by
        ext i
        simp [suppJ, shiftDom]
      rw [heq]
      exact hlin.2 j j' hne
    | segHub _ | clsHub _ | tailMid | tailLeaf => simp [shiftDom]
  have hsub : suppJ ⊆ (suppJ ∩ shiftDom (u 0)) ∪ (suppJ ∩ shiftDom (u 1)) := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hfull]
  exact absurd ((hlin.1 j).symm.trans_le ((Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (hcard_inter (u 0) (hneither 0)) (hcard_inter (u 1) (hneither 1))))))
    (by decide)

private theorem combinedShift_eq_some_of_localShift {m s : ℕ}
    {A : Matrix (Fin m) (Fin s) (ZMod 2)} {b₁ b₂ : Fin m → ZMod 2}
    {u : Fin 2 → MultipedeVertex m s A b₁} {w : Fin 2 → MultipedeVertex m s A b₂}
    (hR : PairRel u w) {t : Fin 2} {k : Fin s} {d : ZMod 2}
    (h : localShift (u t) (w t) k = some d) :
    combinedShift u w k = some d := by
  unfold combinedShift
  fin_cases t
  · simp only [Fin.zero_eta] at h
    rw [h]
  · simp only [Fin.mk_one] at h
    cases h0 : localShift (u 0) (w 0) k with
    | none => exact h
    | some d₀ => exact congrArg some (hR.2 k d₀ d h0 h)

private theorem combinedShift_isSome_iff {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b₁ b₂ : Fin m → ZMod 2} {u : Fin 2 → MultipedeVertex m s A b₁}
    {w : Fin 2 → MultipedeVertex m s A b₂} (hR : PairRel u w) (k : Fin s) :
    (combinedShift u w k).isSome ↔ k ∈ shiftDom (u 0) ∪ shiftDom (u 1) := by
  rw [Finset.mem_union, ← localShift_isSome_iff_mem_shiftDom (hR.1 0),
    ← localShift_isSome_iff_mem_shiftDom (hR.1 1)]
  unfold combinedShift
  cases localShift (u 0) (w 0) k <;> simp

private theorem exists_clause_shift {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hlin : IsLinearThreeUniform A) {b₁ b₂ : Fin m → ZMod 2}
    {u : Fin 2 → MultipedeVertex m s A b₁} {w : Fin 2 → MultipedeVertex m s A b₂}
    (hR : PairRel u w) (j : Fin m) :
    ∃ δ : {i : Fin s // A j i ≠ 0} → ZMod 2,
      (∑ k, δ k = b₁ j + b₂ j) ∧
      ∀ k : {i : Fin s // A j i ≠ 0}, ∀ d : ZMod 2,
        combinedShift u w k.val = some d → δ k = d := by
  let suppJ : Finset (Fin s) := Finset.univ.filter fun i : Fin s => A j i ≠ 0
  by_cases hfull : suppJ ⊆ shiftDom (u 0) ∪ shiftDom (u 1)
  · obtain ⟨t, α, hα, hut⟩ := exists_parity_of_supp_subset_shiftDom_union hlin hfull
    have hft := hR.1 t
    cases hwt : w t <;> rw [hut, hwt] at hft <;> simp only [vertexFiber] at hft <;> cases hft
    rename_i β hβ
    refine ⟨fun k => α k + β k, by rw [Finset.sum_add_distrib, hα, hβ], fun k d hcomb => ?_⟩
    have hls : localShift (u t) (w t) k.val = some (α k + β k) := by
      rw [hut, hwt]
      simp [localShift, vertexVal, k.property]
    exact Option.some.inj ((combinedShift_eq_some_of_localShift hR hls).symm.trans hcomb)
  · obtain ⟨iStar, hiStar_supp, hiStar_not⟩ :
        ∃ i ∈ suppJ, i ∉ shiftDom (u 0) ∪ shiftDom (u 1) := by
      simpa [Finset.subset_iff] using hfull
    let uStar : {i : Fin s // A j i ≠ 0} := ⟨iStar, (Finset.mem_filter.1 hiStar_supp).2⟩
    let base : {i : Fin s // A j i ≠ 0} → ZMod 2 := fun k => (combinedShift u w k.val).getD 0
    refine ⟨fun k => if k = uStar then
        b₁ j + b₂ j + ∑ r : {r : {i : Fin s // A j i ≠ 0} // r ≠ uStar}, base r.val
      else base k, ?_, ?_⟩
    · rw [Fintype.sum_eq_add_sum_subtype_ne _ uStar]
      simp only [↓reduceIte]
      rw [Fintype.sum_congr _ _ fun r => ite_eq_right r.property, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    · intro k d hcomb
      have hne : k ≠ uStar := by
        rintro rfl
        exact hiStar_not
          ((combinedShift_isSome_iff hR iStar).1 (Option.isSome_iff_exists.2 ⟨d, hcomb⟩))
      simp [hne, base, hcomb]

private theorem tupleAtom_snoc_eq_of_pairRel {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b₁ b₂ : Fin m → ZMod 2}
    {u : Fin 2 → MultipedeVertex m s A b₁} {w : Fin 2 → MultipedeVertex m s A b₂}
    {v : MultipedeVertex m s A b₁} {v' : MultipedeVertex m s A b₂}
    (hR : PairRel u w)
    (hupd : ∀ t : Fin 2, PairRel (Function.update u t v) (Function.update w t v')) :
    (multipedeGraph A b₁).tupleAtom (Fin.snoc u v) =
      (multipedeGraph A b₂).tupleAtom (Fin.snoc w v') := by
  rw [tupleAtom_eq_iff]
  intro i j
  have hat0 := tupleAtom_eq_iff.1 (pairRel_tupleAtom hR)
  have hatU0 := tupleAtom_eq_iff.1 (pairRel_tupleAtom (hupd 0))
  have hatU1 := tupleAtom_eq_iff.1 (pairRel_tupleAtom (hupd 1))
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.snoc_apply_zero]
  · simp
  · exact hat0 0 1
  · exact hatU1 0 1
  · exact hat0 1 0
  · simp
  · exact hatU0 1 0
  · exact hatU1 1 0
  · exact hatU0 0 1
  · simp

private theorem exists_bijection_pairRel {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hlin : IsLinearThreeUniform A) {b₁ b₂ : Fin m → ZMod 2}
    {u : Fin 2 → MultipedeVertex m s A b₁} {w : Fin 2 → MultipedeVertex m s A b₂}
    (hR : PairRel u w) :
    ∃ f : MultipedeVertex m s A b₁ ≃ MultipedeVertex m s A b₂,
      ∀ v : MultipedeVertex m s A b₁,
        (multipedeGraph A b₁).tupleAtom (Fin.snoc u v) =
          (multipedeGraph A b₂).tupleAtom (Fin.snoc w (f v)) ∧
        ∀ t : Fin 2, PairRel (Function.update u t v) (Function.update w t (f v)) := by
  let δClause : (j : Fin m) → {i : Fin s // A j i ≠ 0} → ZMod 2 :=
    fun j => Classical.choose (exists_clause_shift A hlin hR j)
  have hδSum (j : Fin m) : ∑ k, δClause j k = b₁ j + b₂ j :=
    (Classical.choose_spec (exists_clause_shift A hlin hR j)).1
  have hδAgree (j : Fin m) (k : {i : Fin s // A j i ≠ 0}) (d : ZMod 2) :
      combinedShift u w k.val = some d → δClause j k = d :=
    (Classical.choose_spec (exists_clause_shift A hlin hR j)).2 k d
  let f : MultipedeVertex m s A b₁ ≃ MultipedeVertex m s A b₂ :=
    multipedeShiftEquiv (fun i => (combinedShift u w i).getD 0) δClause hδSum
  have hfiber (v : MultipedeVertex m s A b₁) : vertexFiber v = vertexFiber (f v) := by
    cases v <;> rfl
  have hcompat (v : MultipedeVertex m s A b₁) (t : Fin 2) (k : Fin s) (d₁ d₂ : ZMod 2)
      (h1 : localShift (u t) (w t) k = some d₁) (h2 : localShift v (f v) k = some d₂) :
      d₁ = d₂ := by
    have hcomb := combinedShift_eq_some_of_localShift hR h1
    cases v with
    | foot i x =>
      dsimp only [f, multipedeShiftEquiv, Equiv.coe_fn_mk, localShift, vertexVal] at h2
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte, Option.some.injEq] at h2
        simpa [← add_assoc, CharTwo.add_self_eq_zero, hcomb] using h2
      · simp [hki] at h2
    | parity j α hα =>
      dsimp only [f, multipedeShiftEquiv, Equiv.coe_fn_mk, localShift, vertexVal] at h2
      by_cases hjk : A j k ≠ 0
      · simp only [dite_eq_left_of_eq_true (eq_true hjk), Option.some.injEq] at h2
        simpa [← add_assoc, CharTwo.add_self_eq_zero, hδAgree j ⟨k, hjk⟩ d₁ hcomb] using h2
      · simp [hjk] at h2
    | segHub _ | clsHub _ | tailMid | tailLeaf =>
      dsimp only [f, multipedeShiftEquiv, localShift, vertexVal] at h2
      cases h2
  refine ⟨f, fun v => ?_⟩
  have hupd (t : Fin 2) : PairRel (Function.update u t v) (Function.update w t (f v)) := by
    refine ⟨fun t' => ?_, fun k d₀ d₁ h0 h1 => ?_⟩
    · by_cases htt' : t' = t
      · subst htt'
        simp [hfiber]
      · simp [htt', hR.1 t']
    · fin_cases t
      · exact (hcompat v 1 k d₁ d₀ h1 h0).symm
      · exact hcompat v 0 k d₀ d₁ h0 h1
  exact ⟨tupleAtom_snoc_eq_of_pairRel hR hupd, hupd⟩

private theorem wlColoring_eq_of_pairRel {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hlin : IsLinearThreeUniform A) {b₁ b₂ : Fin m → ZMod 2} :
    ∀ (r : ℕ) (u : Fin 2 → MultipedeVertex m s A b₁) (w : Fin 2 → MultipedeVertex m s A b₂),
      PairRel u w →
      (multipedeGraph A b₁).wlColoring r u = (multipedeGraph A b₂).wlColoring r w
  | 0, _, _, hR => by
    rw [wlColoring_zero, wlColoring_zero]
    exact pairRel_tupleAtom hR
  | r + 1, u, w, hR => by
    rw [wlColoring_succ_eq_iff]
    refine ⟨wlColoring_eq_of_pairRel A hlin r u w hR, ?_⟩
    obtain ⟨f, hf⟩ := exists_bijection_pairRel A hlin hR
    rw [← exists_apply_eq_iff_map_univ_eq]
    refine ⟨f, fun v => ?_⟩
    rw [wlStepProfile_eq_iff]
    exact ⟨(hf v).1.symm, fun t => (wlColoring_eq_of_pairRel A hlin r _ _ ((hf v).2 t)).symm⟩

/-- **Single-graph `2`-WL foot-pair collapse under linear `3`-uniformity:** for every segment `i`
and every round `r`, `foot i 0` and `foot i 1` receive identical `2`-WL colors inside
`multipedeGraph A b`, even when `A` is injective and `|Aut(multipedeGraph A b)| = 1`. -/
theorem wlColoring_two_feet_eq_of_isLinearThreeUniform {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hlin : IsLinearThreeUniform A)
    (b : Fin m → ZMod 2) (i : Fin s) (r : ℕ) :
    (multipedeGraph A b).wlColoring r (![MultipedeVertex.foot i 0, MultipedeVertex.foot i 0]) =
      (multipedeGraph A b).wlColoring r
        (![MultipedeVertex.foot i 1, MultipedeVertex.foot i 1]) :=
  wlColoring_eq_of_pairRel A hlin r _ _ ⟨fun t => by fin_cases t <;> rfl,
    fun _ _ _ h0 h1 => Option.some.inj (h0.symm.trans h1)⟩

/-- **Two-graph `2`-WL histogram indistinguishability:** for every linear `3`-uniform `A`, any
two twists `b₁, b₂` produce identical `2`-WL histograms in every round `r`, even when
`b₁ - b₂ ∉ im(A)` so the graphs are non-isomorphic. -/
theorem wlHistogram_two_multipedeGraph_eq {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hlin : IsLinearThreeUniform A)
    (b₁ b₂ : Fin m → ZMod 2) (r : ℕ) :
    (multipedeGraph A b₁).wlHistogram 2 r = (multipedeGraph A b₂).wlHistogram 2 r := by
  have hBaseRel : PairRel (A := A) (b₁ := b₁) (b₂ := b₂)
      (![MultipedeVertex.tailLeaf, MultipedeVertex.tailLeaf])
      (![MultipedeVertex.tailLeaf, MultipedeVertex.tailLeaf]) :=
    ⟨fun t => by fin_cases t <;> rfl, fun _ _ _ h0 _ => by simp [localShift, vertexVal] at h0⟩
  obtain ⟨g, hg⟩ := exists_bijection_pairRel A hlin hBaseRel
  have hPair (v₁ : MultipedeVertex m s A b₁) : PairRel (![v₁, v₁]) (![g v₁, g v₁]) := by
    have hf := (hg v₁).2 0 |>.1 0
    simp only [Function.update_self] at hf
    exact ⟨fun t => by fin_cases t <;> exact hf,
      fun _ _ _ h0 h1 => Option.some.inj (h0.symm.trans h1)⟩
  let f2 (v₁ : MultipedeVertex m s A b₁) : MultipedeVertex m s A b₁ ≃ MultipedeVertex m s A b₂ :=
    Classical.choose (exists_bijection_pairRel A hlin (hPair v₁))
  have hf2 (v₁ v₂ : MultipedeVertex m s A b₁) :
      PairRel (Function.update (![v₁, v₁]) 1 v₂) (Function.update (![g v₁, g v₁]) 1 (f2 v₁ v₂)) :=
    (Classical.choose_spec (exists_bijection_pairRel A hlin (hPair v₁)) v₂).2 1
  let Φ : (Fin 2 → MultipedeVertex m s A b₁) ≃ (Fin 2 → MultipedeVertex m s A b₂) :=
    { toFun := fun p => ![g (p 0), f2 (p 0) (p 1)]
      invFun := fun q => ![g.symm (q 0), (f2 (g.symm (q 0))).symm (q 1)]
      left_inv := fun p => funext fun t => by fin_cases t <;> simp
      right_inv := fun q => funext fun t => by fin_cases t <;> simp }
  rw [wlHistogram_eq, wlHistogram_eq, ← exists_apply_eq_iff_map_univ_eq]
  refine ⟨Φ, fun p => ?_⟩
  have hrel : PairRel p (Φ p) := by
    have hp1 : Function.update (![p 0, p 0]) 1 (p 1) = p := funext fun t => by fin_cases t <;> rfl
    have hp2 : Function.update (![g (p 0), g (p 0)]) 1 (f2 (p 0) (p 1)) = Φ p :=
      funext fun t => by fin_cases t <;> rfl
    simpa only [hp1, hp2] using hf2 (p 0) (p 1)
  exact (wlColoring_eq_of_pairRel A hlin r p (Φ p) hrel).symm

/-! ### Concrete `89`-vertex strictly rigid `STS(9)` (`AG(2, 3)`) witness -/

/-- The `12 × 9` incidence matrix of the affine plane `AG(2, 3)` (`STS(9)`): `12` lines of size
`3` on `9` points over `ZMod 2`, forming a full-column-rank linear `3`-uniform hypergraph. -/
@[expose] def sts9Matrix : Matrix (Fin 12) (Fin 9) (ZMod 2) :=
  Matrix.of fun j i =>
    match j.val with
    | 0 => if i.val = 0 ∨ i.val = 1 ∨ i.val = 2 then 1 else 0
    | 1 => if i.val = 3 ∨ i.val = 4 ∨ i.val = 5 then 1 else 0
    | 2 => if i.val = 6 ∨ i.val = 7 ∨ i.val = 8 then 1 else 0
    | 3 => if i.val = 0 ∨ i.val = 3 ∨ i.val = 6 then 1 else 0
    | 4 => if i.val = 1 ∨ i.val = 4 ∨ i.val = 7 then 1 else 0
    | 5 => if i.val = 2 ∨ i.val = 5 ∨ i.val = 8 then 1 else 0
    | 6 => if i.val = 0 ∨ i.val = 4 ∨ i.val = 8 then 1 else 0
    | 7 => if i.val = 1 ∨ i.val = 5 ∨ i.val = 6 then 1 else 0
    | 8 => if i.val = 2 ∨ i.val = 3 ∨ i.val = 7 then 1 else 0
    | 9 => if i.val = 0 ∨ i.val = 5 ∨ i.val = 7 then 1 else 0
    | 10 => if i.val = 1 ∨ i.val = 3 ∨ i.val = 8 then 1 else 0
    | _ => if i.val = 2 ∨ i.val = 4 ∨ i.val = 6 then 1 else 0

/-- `sts9Matrix` is linear `3`-uniform (`12` triples on `9` points). -/
theorem isLinearThreeUniform_sts9Matrix : IsLinearThreeUniform sts9Matrix := by
  refine ⟨fun j => by fin_cases j <;> decide, fun j₁ j₂ hne => ?_⟩
  fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide

private theorem sum_mulVec_eq_sum_colSum {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (S : Finset (Fin m)) (w : Fin m → ZMod 2) (γ : Fin s → ZMod 2) :
    (∑ j ∈ S, w j * A.mulVec γ j) = ∑ k : Fin s, (∑ j ∈ S, w j * A j k) * γ k := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- `sts9Matrix` has full column rank `9` over `ZMod 2` (`ker = {0}`). -/
theorem injective_mulVecLin_sts9Matrix : Function.Injective sts9Matrix.mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro γ hγ
  have hrows : ∀ j : Fin 12, sts9Matrix.mulVec γ j = 0 := fun j => congrFun hγ j
  have htot : ∑ k : Fin 9, γ k = 0 := by
    have h012 := sum_mulVec_eq_sum_colSum sts9Matrix {0, 1, 2} (fun _ => 1) γ
    have hone : ∀ k : Fin 9,
        (∑ j ∈ ({0, 1, 2} : Finset (Fin 12)), (1 : ZMod 2) * sts9Matrix j k) = 1 :=
      fun k => by fin_cases k <;> decide
    simp_rw [hrows, mul_zero, Finset.sum_const_zero, hone, one_mul] at h012
    exact h012.symm
  funext i
  have hlines := sum_mulVec_eq_sum_colSum sts9Matrix Finset.univ (fun j => sts9Matrix j i) γ
  have hcoeff : ∀ k : Fin 9, (∑ j : Fin 12, sts9Matrix j i * sts9Matrix j k) =
      if k = i then 0 else 1 := fun k => by fin_cases i <;> fin_cases k <;> decide
  simp only [hrows, mul_zero, Finset.sum_const_zero, hcoeff] at hlines
  have hsub : (∑ k : Fin 9, (if k = i then (0 : ZMod 2) else 1) * γ k) =
      (∑ k : Fin 9, γ k) + γ i := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, Fintype.sum_eq_add_sum_subtype_ne γ i]
    simp only [↓reduceIte, zero_mul, zero_add]
    rw [Fintype.sum_congr _ (fun k : {k : Fin 9 // k ≠ i} => γ k.val) fun k => by simp [k.property],
      add_comm (γ i), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hsub, htot, zero_add] at hlines
  exact hlines.symm

/-- `Pi.single 0 1` lies outside the column space of `sts9Matrix`, witnessed by the parity relation
`(row 0 + row 1 + row 2) + (row 3 + row 4 + row 5) = 0`. -/
theorem single_zero_notMem_range_sts9Matrix :
    (Pi.single (0 : Fin 12) (1 : ZMod 2)) ∉ LinearMap.range sts9Matrix.mulVecLin := by
  rintro ⟨γ, hγ⟩
  have hsum := sum_mulVec_eq_sum_colSum sts9Matrix {0, 1, 2, 3, 4, 5} (fun _ => 1) γ
  have hzero : ∀ k : Fin 9,
      (∑ j ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)), (1 : ZMod 2) * sts9Matrix j k) = 0 :=
    fun k => by fin_cases k <;> decide
  simp_rw [hzero, zero_mul, Finset.sum_const_zero, one_mul] at hsum
  have h1 : (∑ j ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)),
      (Pi.single (0 : Fin 12) (1 : ZMod 2) : Fin 12 → ZMod 2) j) = 1 := by decide
  rw [Matrix.mulVecLin_apply] at hγ
  rw [hγ] at hsum
  exact zero_ne_one (hsum.symm.trans h1)

/-- **Concrete 89-vertex rigid multipede obstruction bundle:** `G₀ = multipedeGraph sts9Matrix 0`
and `G₁ = multipedeGraph sts9Matrix (Pi.single 0 1)` each have `89` vertices, trivial automorphism
group (`|Aut| = 1`), are non-isomorphic (`G₀ ≄g G₁`), admit an exact rational doubly-stochastic
fractional isomorphism (`IsFractionalIso`), have identical `2`-WL histograms in every round, and
exhibit single-graph `2`-WL foot-pair collapse on every segment despite strict rigidity. -/
theorem sts9_multipede_obstruction :
    Fintype.card (MultipedeVertex 12 9 sts9Matrix 0) = 89 ∧
    Subsingleton (multipedeGraph sts9Matrix 0 ≃g multipedeGraph sts9Matrix 0) ∧
    Subsingleton (multipedeGraph sts9Matrix (Pi.single 0 1) ≃g
      multipedeGraph sts9Matrix (Pi.single 0 1)) ∧
    IsEmpty (multipedeGraph sts9Matrix 0 ≃g multipedeGraph sts9Matrix (Pi.single 0 1)) ∧
    IsFractionalIso (multipedeGraph sts9Matrix 0)
      (multipedeGraph sts9Matrix (Pi.single 0 1))
      (multipedeFractionalIsoMatrix sts9Matrix 0 (Pi.single 0 1)) ∧
    (∀ r : ℕ, (multipedeGraph sts9Matrix 0).wlHistogram 2 r =
      (multipedeGraph sts9Matrix (Pi.single 0 1)).wlHistogram 2 r) ∧
    (∀ (i : Fin 9) (r : ℕ),
      (multipedeGraph sts9Matrix 0).wlColoring r
        (![MultipedeVertex.foot i 0, MultipedeVertex.foot i 0]) =
      (multipedeGraph sts9Matrix 0).wlColoring r
        (![MultipedeVertex.foot i 1, MultipedeVertex.foot i 1])) := by
  have hlin := isLinearThreeUniform_sts9Matrix
  have hrow : ∀ j : Fin 12, 2 ≤ (Finset.univ.filter fun i : Fin 9 => sts9Matrix j i ≠ 0).card :=
    fun j => (hlin.1 j).symm ▸ (by decide : 2 ≤ 3)
  have hinj := injective_mulVecLin_sts9Matrix
  refine ⟨by rw [card_multipedeVertex_of_isThreeUniform sts9Matrix hlin.1 0],
    subsingleton_aut_multipedeGraph_of_injective sts9Matrix (by decide) hrow hinj 0,
    subsingleton_aut_multipedeGraph_of_injective sts9Matrix (by decide) hrow hinj _,
    ?_,
    isFractionalIso_multipedeFractionalIsoMatrix sts9Matrix hrow 0 (Pi.single 0 1),
    wlHistogram_two_multipedeGraph_eq sts9Matrix hlin 0 (Pi.single 0 1),
    wlColoring_two_feet_eq_of_isLinearThreeUniform sts9Matrix hlin 0⟩
  rw [← not_nonempty_iff, nonempty_iso_multipedeGraph_iff_sub_mem_range sts9Matrix (by decide) hrow]
  simpa [CharTwo.neg_eq] using single_zero_notMem_range_sts9Matrix

end Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset
