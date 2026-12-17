/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Krawtchouk
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Foundations for Perfect Codes, Steiner Systems, and Lloyd's Polynomial

This module defines `Real`-free Hamming weight and distance on `Fin n → α`, unrestricted
(not necessarily linear) `e`-perfect codes (`IsPerfectCode`), Steiner systems `S(t, k, v)`
(`IsSteinerSystem`), and Lloyd's polynomial `lloydPoly q n e ∈ ℚ[X]`.

It establishes the exact Hamming sphere-packing law (`card_mul_sphereVol_eq_of_isPerfectCode`),
minimum-distance characterizations of perfect codes, Steiner-system block-count identities,
and general finite-field linear-code puncturing and self-duality machinery shared by the binary
and ternary Golay code constructions.

## Main definitions

* `Cslib.Code.TietavainenGolay.codeWordWeight`, `Cslib.Code.TietavainenGolay.codeWordDist`:
  computable Hamming weight and distance on `Fin n → α` without importing `Real`.
* `Cslib.Code.TietavainenGolay.IsPerfectCode`: partition of `Fin n → α` by closed Hamming balls
  of radius `e`.
* `Cslib.Code.TietavainenGolay.IsSteinerSystem`: Steiner system `S(t, k, v)` on `Fin v`.
* `Cslib.Code.TietavainenGolay.lloydPoly`: Lloyd's polynomial
  `Ψ_e(X; n, q) = ∑_{j=0}^e K_j(X; n, q) ∈ ℚ[X]`.
* `Cslib.Code.TietavainenGolay.IsLinearPerfectCode`: bundled invariants of a linear `e`-perfect
  `[m, k, ≥ d]_p` code over `ZMod p`.
* `Cslib.Code.TietavainenGolay.punctureLin`: coordinate-puncturing linear map on `Fin (m + 1) → F`.

## Main results

* `Cslib.Code.TietavainenGolay.card_mul_sphereVol_eq_of_isPerfectCode`: exact sphere-packing
  cardinality identity for every `e`-perfect code over a finite alphabet.
* `Cslib.Code.TietavainenGolay.selfDual_of_range_injective`: self-duality criterion for an
  injective half-dimension isotropic encoding map.
* `Cslib.Code.TietavainenGolay.puncture_perfectCode_at`: puncturing an extended
  `[m + 1, k, ≥ 2e + 2]_p` linear code with exact sphere-packing parameters yields an `e`-perfect
  `[m, k, ≥ 2e + 1]_p` code.

## Implementation notes

* All definitions avoid `Real` (checked by `assert_not_exists Real`) so that sphere-packing,
  Golay, and Krawtchouk arguments remain purely combinatorial and rational-algebraic.
* `IsLinearPerfectCode` packages the finrank, minimum-weight, cardinality, and perfection
  invariants of a punctured linear code as a `Prop`-valued structure, avoiding repeated conjunction
  unpacking in the binary and ternary Golay constructions.
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

/-! ### Hamming Weight, Distance, and Unrestricted Perfect Codes -/

section Metric

/-- Computable Hamming weight of a word in `Fin n → α` (zero `Real` dependency). -/
@[expose] def codeWordWeight {α : Type u} [Zero α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) : ℕ :=
  (univ.filter fun i : Fin n => x i ≠ 0).card

variable {α : Type u} [DecidableEq α] {n : ℕ}

/-- Computable Hamming distance between two words in `Fin n → α` (zero `Real` dependency). -/
@[expose] def codeWordDist (x y : Fin n → α) : ℕ :=
  (univ.filter fun i : Fin n => x i ≠ y i).card

/-- An unrestricted (not necessarily linear) finite code `C : Finset (Fin n → α)` is *`e`-perfect*
if the closed Hamming balls of radius `e` around codewords `c ∈ C` partition `Fin n → α`. -/
@[expose] def IsPerfectCode (e : ℕ) (C : Finset (Fin n → α)) : Prop :=
  ∀ z : Fin n → α, ∃! c : Fin n → α, c ∈ C ∧ codeWordDist z c ≤ e

/-- Symmetry of Hamming distance `codeWordDist`. -/
lemma codeWordDist_comm (x y : Fin n → α) :
    codeWordDist x y = codeWordDist y x := by
  unfold codeWordDist
  congr 1
  ext i
  simp [ne_comm]

/-- Hamming distance vanishes if and only if the two words are equal. -/
private lemma codeWordDist_eq_zero {x y : Fin n → α} :
    codeWordDist x y = 0 ↔ x = y := by
  unfold codeWordDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    by_contra hne
    exact h (mem_univ i) hne
  · rintro rfl i _
    simp

/-- Hamming distance is bounded above by the word length `n`. -/
lemma codeWordDist_le_length (x y : Fin n → α) :
    codeWordDist x y ≤ n := by
  simpa [codeWordDist] using Finset.card_filter_le (univ : Finset (Fin n)) (fun i => x i ≠ y i)

/-- Triangle inequality for `codeWordDist`. -/
lemma codeWordDist_triangle (x y z : Fin n → α) :
    codeWordDist x z ≤ codeWordDist x y + codeWordDist y z := by
  unfold codeWordDist
  calc
    (univ.filter fun i : Fin n => x i ≠ z i).card
        ≤ ((univ.filter fun i : Fin n => x i ≠ y i) ∪
            (univ.filter fun i : Fin n => y i ≠ z i)).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
          by_cases hxy : x i = y i
          · exact Or.inr (hxy ▸ hi)
          · exact Or.inl hxy
    _ ≤ (univ.filter fun i : Fin n => x i ≠ y i).card +
          (univ.filter fun i : Fin n => y i ≠ z i).card :=
        Finset.card_union_le _ _

/-- The zero word has Hamming weight `0`. -/
lemma codeWordWeight_zero [Zero α] :
    codeWordWeight (0 : Fin n → α) = 0 := by
  simp [codeWordWeight]

/-- Hamming weight vanishes if and only if the word is `0`. -/
lemma codeWordWeight_eq_zero [Zero α] {x : Fin n → α} :
    codeWordWeight x = 0 ↔ x = 0 := by
  simpa [codeWordWeight, codeWordDist] using (codeWordDist_eq_zero (x := x) (y := 0))

/-- Hamming distance to `0` equals Hamming weight. -/
lemma codeWordDist_zero [Zero α] (x : Fin n → α) :
    codeWordDist x 0 = codeWordWeight x := rfl

/-- Over an additive group, Hamming distance equals the weight of the difference. -/
lemma codeWordDist_sub [AddGroup α] (x y : Fin n → α) :
    codeWordDist x y = codeWordWeight (x - y) := by
  unfold codeWordDist codeWordWeight
  congr 1
  ext i
  simp [sub_ne_zero]

/-- Fibers of a function `f` over distinct values in `t` are pairwise disjoint. -/
lemma pairwiseDisjoint_filter_eq {β γ : Type*} [DecidableEq γ]
    (s : Finset β) (t : Finset γ) (f : β → γ) :
    Set.PairwiseDisjoint (t : Set γ) (fun b => s.filter fun a => f a = b) := by
  intro b₁ _ b₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  exact hne ((Finset.mem_filter.mp ha₁).right.symm.trans (Finset.mem_filter.mp ha₂).right)

/-- Decomposition of the Hamming sphere of radius `j` into coordinate-difference fibers. -/
lemma sphere_eq_biUnion_fibers [Fintype α] (c : Fin n → α) (j : ℕ) :
    (univ.filter fun z : Fin n → α => codeWordDist z c = j) =
      (univ.powersetCard j).biUnion fun Δ =>
        univ.filter fun z : Fin n → α => (univ.filter fun i => z i ≠ c i) = Δ := by
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ]
  exact ⟨fun hz => ⟨univ.filter fun i => z i ≠ c i, hz, rfl⟩, fun ⟨_, hΔ, rfl⟩ => hΔ⟩

/-- Equivalence between words differing from `c` on exact coordinate set `Δ` and non-`c i` choices
on `Δ`. -/
@[expose] def sphereFiberEquiv [Fintype α] (c : Fin n → α) (Δ : Finset (Fin n)) :
    {z : Fin n → α // z ∈ univ.filter fun z : Fin n → α =>
      (univ.filter fun i => z i ≠ c i) = Δ} ≃
      (∀ i : Δ, {a : α // a ≠ c i.val}) where
  toFun z i := ⟨z.val i.val, by
    have hz := (Finset.mem_filter.mp z.property).right
    have hi : i.val ∈ univ.filter (fun k => z.val k ≠ c k) := by
      rw [hz]
      exact i.property
    exact (Finset.mem_filter.mp hi).right⟩
  invFun g := ⟨fun i => if hi : i ∈ Δ then (g ⟨i, hi⟩).val else c i, by
    simp only [mem_filter, mem_univ, true_and]
    ext i
    simp only [mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ Δ
    · simp [hi, (g ⟨i, hi⟩).property]
    · simp [hi]⟩
  left_inv z := by
    ext i
    have hz := (Finset.mem_filter.mp z.property).right
    by_cases hi : i ∈ Δ
    · simp [hi]
    · simp only [hi, dite_false]
      by_contra hne
      have hi_mem : i ∈ univ.filter (fun k => z.val k ≠ c k) :=
        Finset.mem_filter.mpr ⟨mem_univ i, Ne.symm hne⟩
      rw [hz] at hi_mem
      exact hi hi_mem
  right_inv g := by
    ext i
    simp [i.property]

/-- Cardinality of the Hamming sphere of radius `j` around any center `c`. -/
private lemma card_sphere_eq [Fintype α] (c : Fin n → α) (j : ℕ) :
    (univ.filter fun z : Fin n → α => codeWordDist z c = j).card =
      n.choose j * (Fintype.card α - 1) ^ j := by
  rw [sphere_eq_biUnion_fibers c j, Finset.card_biUnion (pairwiseDisjoint_filter_eq _ _ _)]
  have hfiber : ∀ Δ ∈ (univ : Finset (Fin n)).powersetCard j,
      (univ.filter fun z : Fin n → α => (univ.filter fun i => z i ≠ c i) = Δ).card =
        (Fintype.card α - 1) ^ j := by
    intro Δ hΔ
    have hcardΔ : Δ.card = j := (Finset.mem_powersetCard.mp hΔ).right
    rw [← Fintype.card_coe, Fintype.card_congr (sphereFiberEquiv c Δ), Fintype.card_pi]
    have hsub : ∀ i : Δ, Fintype.card {a : α // a ≠ c i.val} = Fintype.card α - 1 := by
      intro i
      rw [Fintype.card_subtype_compl]
      congr 1
    simp [hsub, hcardΔ]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  simp

/-- Cardinality of the closed Hamming ball of radius `e` around any center `c`. -/
private lemma card_ball_eq [Fintype α] (c : Fin n → α) (e : ℕ) :
    (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e).card =
      ∑ j ∈ range (e + 1), n.choose j * (Fintype.card α - 1) ^ j := by
  have hpart :
      (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) =
        (range (e + 1)).biUnion fun j =>
          univ.filter fun z : Fin n → α => codeWordDist z c = j := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
    constructor
    · intro hz
      exact ⟨codeWordDist z c, Nat.lt_succ_of_le hz, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact Nat.le_of_lt_succ hj
  rw [hpart, Finset.card_biUnion (pairwiseDisjoint_filter_eq _ _ _)]
  exact Finset.sum_congr rfl fun j _ => card_sphere_eq c j

/-- Exact sphere-packing cardinality law for every `e`-perfect code over a finite alphabet `α`. -/
theorem card_mul_sphereVol_eq_of_isPerfectCode {α : Type u} [Fintype α] [DecidableEq α]
    {n e : ℕ} {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    C.card * (∑ j ∈ range (e + 1), n.choose j * (Fintype.card α - 1) ^ j) =
      Fintype.card α ^ n := by
  -- Express `univ` as the disjoint union of closed radius-`e` balls around codewords.
  have huniv :
      (univ : Finset (Fin n → α)) =
        C.biUnion fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e := by
    ext z
    simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
    obtain ⟨c, ⟨hcC, hdz⟩, _⟩ := hC z
    exact ⟨c, hcC, hdz⟩
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → α))
      (fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨c, _, huniq⟩ := hC z
    have h1 : c₁ = c := huniq c₁ ⟨hc₁, (Finset.mem_filter.mp hz₁).right⟩
    have h2 : c₂ = c := huniq c₂ ⟨hc₂, (Finset.mem_filter.mp hz₂).right⟩
    exact hne (h1.trans h2.symm)
  -- Sum the uniform ball cardinalities across `C`.
  have hcard : (univ : Finset (Fin n → α)).card =
      ∑ c ∈ C, (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e).card := by
    conv_lhs => rw [huniv]
    exact Finset.card_biUnion hdisj
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
  rw [hcard]
  have hterm : ∀ c ∈ C, (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e).card =
      ∑ j ∈ range (e + 1), n.choose j * (Fintype.card α - 1) ^ j :=
    fun c _ => card_ball_eq c e
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- A code with minimum pairwise distance at least `2e + 1` that meets the sphere-packing bound
with equality is `e`-perfect. -/
lemma isPerfectCode_of_minDist_of_card [Fintype α]
    {e : ℕ} {C : Finset (Fin n → α)}
    (hd : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * e + 1 ≤ codeWordDist c₁ c₂)
    (hcard : C.card * (∑ j ∈ range (e + 1), n.choose j * (Fintype.card α - 1) ^ j) =
      Fintype.card α ^ n) :
    IsPerfectCode e C := by
  -- Minimum distance `≥ 2e + 1` makes the radius-`e` balls pairwise disjoint.
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → α))
      (fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have h1 := (Finset.mem_filter.mp hz₁).right
    have h2 := (Finset.mem_filter.mp hz₂).right
    have htri := codeWordDist_triangle c₁ z c₂
    rw [codeWordDist_comm c₁ z] at htri
    have hmin := hd c₁ hc₁ c₂ hc₂ hne
    omega
  -- By the sphere-packing equality, the disjoint union of balls covers `univ`.
  have hbi_card :
      (C.biUnion fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e).card =
        (univ : Finset (Fin n → α)).card := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ c ∈ C, (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e).card =
        ∑ j ∈ range (e + 1), n.choose j * (Fintype.card α - 1) ^ j :=
      fun c _ => card_ball_eq c e
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hcard]
    simp
  have hbi_eq :
      (C.biUnion fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) = univ :=
    Finset.eq_univ_of_card _ hbi_card
  -- Extract existence from coverage and uniqueness from the triangle inequality.
  intro z
  have hz : z ∈ C.biUnion fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e := by
    rw [hbi_eq]
    exact mem_univ z
  rw [Finset.mem_biUnion] at hz
  obtain ⟨c, hcC, hzc⟩ := hz
  refine ⟨c, ⟨hcC, (Finset.mem_filter.mp hzc).right⟩, ?_⟩
  rintro c' ⟨hc'C, hzc'⟩
  by_contra hne
  have hmin := hd c' hc'C c hcC hne
  have htri := codeWordDist_triangle c' z c
  rw [codeWordDist_comm c' z] at htri
  have hzc_le := (Finset.mem_filter.mp hzc).right
  omega

/-- Distinct codewords in an `e`-perfect code lie at Hamming distance at least `2e + 1`. -/
lemma minDist_of_isPerfectCode {e : ℕ}
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C)
    {c₁ c₂ : Fin n → α} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) :
    2 * e + 1 ≤ codeWordDist c₁ c₂ := by
  by_contra hlt
  push Not at hlt
  let D : Finset (Fin n) := univ.filter fun i => c₁ i ≠ c₂ i
  have hD : D.card = codeWordDist c₁ c₂ := rfl
  let k : ℕ := min e D.card
  obtain ⟨S, hSD, hScard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right e D.card)
  let z : Fin n → α := fun i => if i ∈ S then c₂ i else c₁ i
  have hz1 : codeWordDist z c₁ ≤ e := by
    have hsub : (univ.filter fun i => z i ≠ c₁ i) ⊆ S := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, z] at hi
      by_contra hiS
      simp [hiS] at hi
    calc
      codeWordDist z c₁ ≤ S.card := Finset.card_le_card hsub
      _ = k := hScard
      _ ≤ e := Nat.min_le_left e D.card
  have hz2 : codeWordDist z c₂ ≤ e := by
    have hsub : (univ.filter fun i => z i ≠ c₂ i) ⊆ D \ S := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, z] at hi
      rw [Finset.mem_sdiff]
      by_cases hiS : i ∈ S
      · simp [hiS] at hi
      · simp only [hiS, ite_false] at hi
        exact ⟨Finset.mem_filter.mpr ⟨mem_univ i, hi⟩, hiS⟩
    have hle : codeWordDist z c₂ ≤ D.card - S.card := by
      finset_card [codeWordDist]
    omega
  obtain ⟨c, _, huniq⟩ := hC z
  exact hne ((huniq c₁ ⟨hc₁, hz1⟩).trans (huniq c₂ ⟨hc₂, hz2⟩).symm)

end Metric

/-! ### Steiner Systems and Lloyd's Polynomial -/

/-- A *Steiner system `S(t, k, v)`* on `Fin v`: a family `ℬ` of `k`-subsets of `Fin v` such that
every `t`-subset of `Fin v` is contained in a unique block `B ∈ ℬ`. -/
@[expose] def IsSteinerSystem (t k v : ℕ) (ℬ : Finset (Finset (Fin v))) : Prop :=
  (∀ B ∈ ℬ, B.card = k) ∧
  ∀ T : Finset (Fin v), T.card = t → ∃! B : Finset (Fin v), B ∈ ℬ ∧ T ⊆ B

/-- Double-counting identity `|ℬ| * C(k, t) = C(v, t)` for any Steiner system `S(t, k, v)`. -/
private lemma card_mul_choose_of_isSteinerSystem {t k v : ℕ} {ℬ : Finset (Finset (Fin v))}
    (hS : IsSteinerSystem t k v ℬ) :
    ℬ.card * k.choose t = v.choose t := by
  have h1 :
      ∑ T ∈ (univ : Finset (Fin v)).powersetCard t,
        (ℬ.filter fun B => T ⊆ B).card = v.choose t := by
    have hterm : ∀ T ∈ (univ : Finset (Fin v)).powersetCard t,
        (ℬ.filter fun B => T ⊆ B).card = 1 := by
      intro T hT
      have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).right
      obtain ⟨B, ⟨hBℬ, hTB⟩, huniq⟩ := hS.right T hTcard
      rw [Finset.card_eq_one]
      refine ⟨B, ?_⟩
      ext B'
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => huniq B' h, fun h => h ▸ ⟨hBℬ, hTB⟩⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
    simp
  have h2 :
      ∑ T ∈ (univ : Finset (Fin v)).powersetCard t,
        (ℬ.filter fun B => T ⊆ B).card = ℬ.card * k.choose t := by
    calc
      ∑ T ∈ (univ : Finset (Fin v)).powersetCard t, (ℬ.filter fun B => T ⊆ B).card
          = ∑ T ∈ (univ : Finset (Fin v)).powersetCard t,
              ∑ B ∈ ℬ, if T ⊆ B then 1 else 0 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.card_filter]
      _ = ∑ B ∈ ℬ, ∑ T ∈ (univ : Finset (Fin v)).powersetCard t,
            if T ⊆ B then 1 else 0 := Finset.sum_comm
      _ = ∑ B ∈ ℬ, (B.powersetCard t).card := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [← Finset.card_filter]
            congr 1
            ext T
            simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
            tauto
      _ = ∑ B ∈ ℬ, k.choose t := by
            refine Finset.sum_congr rfl fun B hB => ?_
            rw [Finset.card_powersetCard, hS.left B hB]
      _ = ℬ.card * k.choose t := by rw [Finset.sum_const, smul_eq_mul]
  exact h2.symm.trans h1

/-- Exact block count of a Steiner system `S(t, k, v)` given a witness `b * C(k, t) = C(v, t)`. -/
lemma card_of_isSteinerSystem_eq {t k v b : ℕ} {ℬ : Finset (Finset (Fin v))}
    (hS : IsSteinerSystem t k v ℬ) (hpos : 0 < k.choose t) (heq : b * k.choose t = v.choose t) :
    ℬ.card = b :=
  Nat.eq_of_mul_eq_mul_right hpos ((card_mul_choose_of_isSteinerSystem hS).trans heq.symm)

/-- Lloyd's polynomial `Ψ_e(X; n, q) = ∑_{j=0}^e K_j(X; n, q) ∈ ℚ[X]`. -/
@[expose] noncomputable def lloydPoly (q n e : ℕ) : Polynomial ℚ :=
  ∑ j ∈ range (e + 1), Polynomial.krawtchoukPoly ℚ (q : ℚ) n j

/-! ### Small Prime-Field Arithmetic and Binary Weight Identities -/

section SmallPrimeFields

/-- Weight identity for the sum of two binary words in terms of their common support. -/
lemma codeWordWeight_add_zmod2 {m : ℕ} (x y : Fin m → ZMod 2) :
    codeWordWeight (x + y) +
      2 * (univ.filter fun i : Fin m => x i ≠ 0 ∧ y i ≠ 0).card =
      codeWordWeight x + codeWordWeight y := by
  unfold codeWordWeight
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases ZMod.eq_zero_or_one (x i) with hx | hx <;>
    rcases ZMod.eq_zero_or_one (y i) with hy | hy <;>
    simp only [Pi.add_apply, hx, hy] <;> decide

/-- Over `ZMod 2`, Hamming distance equals the weight of the sum. -/
lemma codeWordDist_zmod2_eq_weight_add {m : ℕ} (x y : Fin m → ZMod 2) :
    codeWordDist x y = codeWordWeight (x + y) := by
  rw [codeWordDist_sub]
  congr 1
  funext i
  simp only [Pi.sub_apply, Pi.add_apply]
  rcases ZMod.eq_zero_or_one (x i) with ha | ha <;>
    rcases ZMod.eq_zero_or_one (y i) with hb | hb <;>
    rw [ha, hb] <;> decide

end SmallPrimeFields

/-! ### Linear-Code Self-Duality, Puncturing, and Support Steiner Systems -/

section LinearCodes

/-- An injective linear map from `Fin k → F` to `Fin (2k) → F` whose image is isotropic has
self-dual range. -/
lemma selfDual_of_range_injective {F : Type u} [Field F] {k n : ℕ}
    (f : (Fin k → F) →ₗ[F] (Fin n → F)) (hf : Function.Injective f)
    (hkn : 2 * k = n)
    (horth : ∀ a b : Fin k → F, dotProduct (f a) (f b) = 0) :
    ∀ y : Fin n → F, (∀ c ∈ LinearMap.range f, dotProduct c y = 0) ↔ y ∈ LinearMap.range f := by
  -- Build a parity-check map against the basis images `f (Pi.single r 1)` and prove surjectivity
  -- via a left inverse `g` of `f`.
  have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hf
  obtain ⟨g, hgf⟩ := f.exists_leftInverse_of_injective hker
  let check : (Fin n → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun y r => dotProduct (f (Pi.single r 1)) y
      map_add' := fun y₁ y₂ => by
        ext r
        exact dotProduct_add _ y₁ y₂
      map_smul' := fun s y => by
        ext r
        exact dotProduct_smul s _ y }
  have hcheck_surj : Function.Surjective check := by
    intro b
    refine ⟨fun i => ∑ r : Fin k, b r * g (Pi.single i 1) r, ?_⟩
    ext s
    change ∑ i : Fin n, f (Pi.single s 1) i * (∑ r : Fin k, b r * g (Pi.single i 1) r) = b s
    calc
      ∑ i : Fin n, f (Pi.single s 1) i * (∑ r : Fin k, b r * g (Pi.single i 1) r)
          = ∑ r : Fin k, b r * ∑ i : Fin n, f (Pi.single s 1) i * g (Pi.single i 1) r := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ r : Fin k, b r * (g (f (Pi.single s 1))) r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            have hdecomp : f (Pi.single s 1) =
                ∑ i : Fin n, f (Pi.single s 1) i • Pi.single i (1 : F) := by
              ext j
              simp [Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [hdecomp]
            rw [map_sum]
            simp [Finset.sum_apply, smul_eq_mul]
      _ = ∑ r : Fin k, b r * (Pi.single s (1 : F) : Fin k → F) r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hgf_s : g (f (Pi.single s 1)) = Pi.single s (1 : F) :=
              LinearMap.congr_fun hgf (Pi.single s 1)
            rw [hgf_s]
      _ = b s := by
            simp [Pi.single_apply]
  -- Identify `ker check` with the orthogonal complement of `range f` and compare dimensions.
  have hker_eq : ∀ y : Fin n → F,
      y ∈ LinearMap.ker check ↔ ∀ c ∈ LinearMap.range f, dotProduct c y = 0 := by
    intro y
    constructor
    · intro hy c hc
      obtain ⟨a, rfl⟩ := hc
      have ha : a = ∑ r : Fin k, a r • Pi.single r (1 : F) := by
        ext s
        simp [Finset.sum_apply, Pi.single_apply]
      rw [ha, map_sum, sum_dotProduct]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [map_smul, smul_dotProduct]
      have h0 : dotProduct (f (Pi.single r 1)) y = 0 :=
        congr_fun (LinearMap.mem_ker.mp hy) r
      rw [h0, smul_zero]
    · intro hy
      rw [LinearMap.mem_ker]
      ext r
      exact hy (f (Pi.single r 1)) ⟨Pi.single r 1, rfl⟩
  have hle : LinearMap.range f ≤ LinearMap.ker check := by
    intro c hc
    rw [hker_eq]
    obtain ⟨a, rfl⟩ := hc
    rintro _ ⟨b, rfl⟩
    exact horth b a
  have hfr_range : Module.finrank F (LinearMap.range f) = k := by
    rw [LinearMap.finrank_range_of_inj hf, Module.finrank_fin_fun]
  have hfr_ker : Module.finrank F (LinearMap.ker check) = k := by
    have hsum := LinearMap.finrank_range_add_finrank_ker check
    rw [LinearMap.range_eq_top.mpr hcheck_surj, finrank_top,
      Module.finrank_fin_fun, Module.finrank_fin_fun] at hsum
    omega
  have heq : LinearMap.range f = LinearMap.ker check :=
    Submodule.eq_of_le_of_finrank_eq hle (hfr_range.trans hfr_ker.symm)
  intro y
  rw [← hker_eq, ← heq]

/-- Cardinality of a finite-field linear code equals `|F| ^ finrank F C`. -/
lemma card_finset_of_submodule {F : Type u} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    (univ.filter fun c : Fin n → F => c ∈ C).card =
      Fintype.card F ^ Module.finrank F C := by
  have h1 : (univ.filter fun c : Fin n → F => c ∈ C).card = Fintype.card C := by
    rw [Fintype.card_subtype]
  exact h1.trans (Module.card_eq_pow_finrank (K := F) (V := C))

/-- Linear puncturing map deleting coordinate `p : Fin (m + 1)`. -/
@[expose] def punctureLin (F : Type u) [Semiring F] {m : ℕ} (p : Fin (m + 1)) :
    (Fin (m + 1) → F) →ₗ[F] (Fin m → F) where
  toFun c i := c (p.succAbove i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Puncturing a word at coordinate `p` changes its Hamming weight by `0` or `1`. -/
private lemma codeWordWeight_puncture_add_one {α : Type u} [Zero α] [DecidableEq α] {m : ℕ}
    (p : Fin (m + 1)) (c : Fin (m + 1) → α) :
    codeWordWeight c =
      codeWordWeight (fun i : Fin m => c (p.succAbove i)) + (if c p ≠ 0 then 1 else 0) := by
  unfold codeWordWeight
  simp_rw [Finset.card_filter]
  rw [Fin.sum_univ_succAbove _ p, add_comm]

/-- Bundled invariants of a linear `e`-perfect `[m, k, ≥ d]_p` code over `ZMod p`. -/
structure IsLinearPerfectCode (p m k d e : ℕ) [NeZero p]
    (C : Submodule (ZMod p) (Fin m → ZMod p)) : Prop where
  /-- Dimension of the linear code over `ZMod p`. -/
  finrank_eq : Module.finrank (ZMod p) C = k
  /-- Minimum nonzero Hamming weight is at least `d`. -/
  minWeight_ge : ∀ c ∈ C, c ≠ 0 → d ≤ codeWordWeight c
  /-- Exact codeword cardinality `p ^ k`. -/
  card_eq : ∀ [DecidablePred (· ∈ C)],
    (univ.filter fun x : Fin m → ZMod p => x ∈ C).card = p ^ k
  /-- The finite codeword set forms an `e`-perfect code. -/
  isPerfectCode : ∀ [DecidablePred (· ∈ C)],
    IsPerfectCode e (univ.filter fun x : Fin m → ZMod p => x ∈ C)

/-- Puncturing a linear `[m + 1, k, ≥ 2e + 2]_p` code whose punctured sphere-packing product equals
`p ^ m` produces a linear `e`-perfect `[m, k, ≥ 2e + 1]_p` code. -/
lemma puncture_perfectCode_at {p m k e : ℕ} [Fact (Nat.Prime p)]
    (C : Submodule (ZMod p) (Fin (m + 1) → ZMod p))
    (hfrC : Module.finrank (ZMod p) C = k)
    (hminC : ∀ c ∈ C, c ≠ 0 → 2 * e + 2 ≤ codeWordWeight c)
    (hvol : p ^ k * (∑ j ∈ range (e + 1), m.choose j * (p - 1) ^ j) = p ^ m)
    (pt : Fin (m + 1)) :
    IsLinearPerfectCode p m k (2 * e + 1) e (C.map (punctureLin (ZMod p) pt)) := by
  set f := punctureLin (ZMod p) pt
  -- Puncturing is injective on `C` because nonzero codewords have weight `≥ 2e + 2 ≥ 2`.
  have hinj : Function.Injective (f.domRestrict C) := by
    intro c₁ c₂ h
    ext1
    by_contra hne
    have hsub : c₁.val - c₂.val ∈ C := C.sub_mem c₁.property c₂.property
    have hmin := hminC _ hsub (sub_ne_zero.mpr hne)
    have hp0 : (fun i : Fin m => (c₁.val - c₂.val) (pt.succAbove i)) = 0 := by
      funext i
      exact sub_eq_zero.mpr (congr_fun h i)
    have hwp := codeWordWeight_puncture_add_one pt (c₁.val - c₂.val)
    rw [hp0, codeWordWeight_zero] at hwp
    split_ifs at hwp <;> omega
  have hfr : Module.finrank (ZMod p) (C.map f) = k := by
    have hrg : LinearMap.range (f.domRestrict C) = C.map f := by
      ext x
      simp [Submodule.mem_map]
    rw [← hrg, LinearMap.finrank_range_of_inj hinj, hfrC]
  have hmin' : ∀ c ∈ C.map f, c ≠ 0 → 2 * e + 1 ≤ codeWordWeight c := by
    rintro c ⟨w, hw, rfl⟩ hne
    have hw_ne : w ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    have hw_min := hminC w hw hw_ne
    have hwp := codeWordWeight_puncture_add_one pt w
    change codeWordWeight w = codeWordWeight (f w) + (if w pt ≠ 0 then 1 else 0) at hwp
    split_ifs at hwp <;> omega
  -- Cardinality and sphere-packing equality imply `e`-perfection.
  have hcard : ∀ [DecidablePred (· ∈ C.map f)],
      (univ.filter fun x : Fin m → ZMod p => x ∈ C.map f).card = p ^ k := by
    intro _
    rw [card_finset_of_submodule, hfr, ZMod.card]
  refine ⟨hfr, hmin', hcard, ?_⟩
  intro _
  apply isPerfectCode_of_minDist_of_card
  · intro c₁ hc₁ c₂ hc₂ hne
    rw [codeWordDist_sub]
    exact hmin' (c₁ - c₂) ((C.map f).sub_mem (Finset.mem_filter.mp hc₁).right
      (Finset.mem_filter.mp hc₂).right) (sub_ne_zero.mpr hne)
  · rw [hcard, ZMod.card]
    exact hvol

/-- Convert an `IsLinearPerfectCode` witness into the existential perfect-code statement. -/
lemma exists_linear_perfectCode_of_at {p m k d e : ℕ} [NeZero p]
    {C : Submodule (ZMod p) (Fin m → ZMod p)}
    (h : IsLinearPerfectCode p m k d e C) :
    ∃ (C₀ : Submodule (ZMod p) (Fin m → ZMod p)) (Cfin : Finset (Fin m → ZMod p)),
      (∀ x : Fin m → ZMod p, x ∈ Cfin ↔ x ∈ C₀) ∧
      Module.finrank (ZMod p) C₀ = k ∧
      (∀ c ∈ C₀, c ≠ 0 → d ≤ codeWordWeight c) ∧
      Cfin.card = p ^ k ∧
      IsPerfectCode e Cfin := by
  classical
  exact ⟨C, univ.filter (· ∈ C), fun _ => by simp, h.finrank_eq, h.minWeight_ge,
    h.card_eq, h.isPerfectCode⟩

/-- Preimage count of a subset `T` not containing `p` under `p.succAbove`. -/
lemma card_filter_succAbove_mem {m : ℕ} (p : Fin (m + 1)) (T : Finset (Fin (m + 1)))
    (hp : p ∉ T) :
    (univ.filter fun i : Fin m => p.succAbove i ∈ T).card = T.card := by
  refine Finset.card_bij (fun i _ => p.succAbove i) ?_ ?_ ?_
  · intro i hi
    exact (Finset.mem_filter.mp hi).right
  · intro i₁ _ i₂ _ heq
    exact Fin.succAbove_right_injective heq
  · intro q hq
    have hqp : q ≠ p := fun h => hp (h ▸ hq)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hqp
    exact ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, hq⟩, rfl⟩

/-- Given a word `z` of weight `> e` in a punctured `e`-perfect code, extract a nonzero extended
codeword `c ∈ C` whose puncture is within distance `e` of `z`. -/
lemma exists_puncture_closest_codeword {F : Type u} [Semiring F] [Fintype F] [DecidableEq F]
    {m e : ℕ} (C : Submodule F (Fin (m + 1) → F)) (p : Fin (m + 1))
    [DecidablePred (· ∈ C.map (punctureLin F p))]
    (hperf : IsPerfectCode e (univ.filter fun x : Fin m → F => x ∈ C.map (punctureLin F p)))
    {z : Fin m → F} (he : e < codeWordWeight z) :
    ∃ c ∈ C, codeWordDist z (punctureLin F p c) ≤ e ∧ c ≠ 0 ∧
      codeWordWeight (punctureLin F p c) ≤ codeWordWeight z + e ∧
      codeWordWeight c =
        codeWordWeight (punctureLin F p c) + (if c p ≠ 0 then 1 else 0) := by
  obtain ⟨c', ⟨hc'C, hdist⟩, _⟩ := hperf z
  obtain ⟨c, hcC, rfl⟩ := (Finset.mem_filter.mp hc'C).right
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, map_zero, codeWordDist_zero] at hdist
    omega
  have hfc_le : codeWordWeight (punctureLin F p c) ≤ codeWordWeight z + e := by
    have htri := codeWordDist_triangle (punctureLin F p c) z 0
    rw [codeWordDist_zero, codeWordDist_zero, codeWordDist_comm _ z] at htri
    omega
  exact ⟨c, hcC, hdist, hc_ne, hfc_le, codeWordWeight_puncture_add_one p c⟩

/-- Supports of weight-`k` codewords in `C` form a Steiner system `S(t, k, v)` whenever every
`t`-subset lies in the support of a weight-`k` codeword with unique support. -/
lemma isSteinerSystem_codeword_supports {α : Type u} {S : Type*} [Zero α] [Fintype α]
    [DecidableEq α] {t k v : ℕ} [SetLike S (Fin v → α)] (C : S) [DecidablePred (· ∈ C)]
    (hex : ∀ T : Finset (Fin v), T.card = t →
      ∃ c ∈ C, codeWordWeight c = k ∧ T ⊆ univ.filter fun i => c i ≠ 0)
    (huniq : ∀ T : Finset (Fin v), T.card = t → ∀ c₁ c₂ : Fin v → α,
      c₁ ∈ C → codeWordWeight c₁ = k → c₂ ∈ C → codeWordWeight c₂ = k →
      T ⊆ (univ.filter fun i => c₁ i ≠ 0) → T ⊆ (univ.filter fun i => c₂ i ≠ 0) →
      (univ.filter fun i => c₁ i ≠ 0) = (univ.filter fun i => c₂ i ≠ 0)) :
    IsSteinerSystem t k v
      ((univ.filter fun c : Fin v → α => c ∈ C ∧ codeWordWeight c = k).image
        fun c => univ.filter fun i : Fin v => c i ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro B hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    exact (Finset.mem_filter.mp hc).right.right
  · intro T hTcard
    obtain ⟨c, hcC, hwc, hTsub⟩ := hex T hTcard
    refine ⟨univ.filter fun i => c i ≠ 0,
      ⟨Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨mem_univ c, hcC, hwc⟩, rfl⟩, hTsub⟩, ?_⟩
    rintro B ⟨hB, hTB⟩
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hB
    rcases (Finset.mem_filter.mp hc₂).right with ⟨hc₂C, hwc₂⟩
    exact huniq T hTcard c₂ c hc₂C hwc₂ hcC hwc hTB hTsub

/-- Any word whose nonzero weight is at least `d` has weight `0` or `≥ d`. -/
lemma weight_zero_or_ge_of_minWeight {F : Type u} [Zero F] [DecidableEq F] {m d : ℕ}
    {c : Fin m → F} (hmin : c ≠ 0 → d ≤ codeWordWeight c) :
    codeWordWeight c = 0 ∨ d ≤ codeWordWeight c := by
  by_cases h0 : c = 0
  · left
    rw [h0, codeWordWeight_zero]
  · right
    exact hmin h0

/-- A linear code contains exactly one codeword of weight `0`. -/
lemma card_submodule_weight_zero {F : Type u} [Semiring F] [Fintype F] [DecidableEq F]
    {m : ℕ} (C : Submodule F (Fin m → F)) [DecidablePred (· ∈ C)] :
    (univ.filter fun c : Fin m → F => c ∈ C ∧ codeWordWeight c = 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_singleton, codeWordWeight_eq_zero]
  exact ⟨fun h => h.right, fun h => ⟨h ▸ C.zero_mem, h⟩⟩

/-- Partition of the cardinality of a code `C` by its allowed Hamming weights `ws`. -/
lemma card_filter_mem_eq_sum_weightCount {α : Type u} {S : Type*} [Zero α] [Fintype α]
    [DecidableEq α] {m : ℕ} [SetLike S (Fin m → α)] (C : S) [DecidablePred (· ∈ C)]
    (ws : Finset ℕ) (hws : ∀ c ∈ C, codeWordWeight c ∈ ws) :
    (univ.filter fun c : Fin m → α => c ∈ C).card =
      ∑ w ∈ ws, (univ.filter fun c : Fin m → α => c ∈ C ∧ codeWordWeight c = w).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := codeWordWeight) (t := ws)
    fun c hc => hws c (Finset.mem_filter.mp hc).right]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.filter_filter]

/-- Partition of the total Hamming weight sum of a code `C` by its allowed weights `ws`. -/
lemma sum_codeWordWeight_eq_sum_mul_weightCount {α : Type u} {S : Type*} [Zero α] [Fintype α]
    [DecidableEq α] {m : ℕ} [SetLike S (Fin m → α)] (C : S) [DecidablePred (· ∈ C)]
    (ws : Finset ℕ) (hws : ∀ c ∈ C, codeWordWeight c ∈ ws) :
    ∑ c ∈ univ.filter (fun c : Fin m → α => c ∈ C), codeWordWeight c =
      ∑ w ∈ ws, (univ.filter fun c : Fin m → α => c ∈ C ∧ codeWordWeight c = w).card * w := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := codeWordWeight) (t := ws)
    fun c hc => hws c (Finset.mem_filter.mp hc).right]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).right,
    Finset.sum_const, smul_eq_mul, Finset.filter_filter]

end LinearCodes

end Cslib.Code.TietavainenGolay
