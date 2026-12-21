/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UniformGram
import Mathlib.Combinatorics.Configuration
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Rat.Cast.Order

/-!
# Majumdar's Nonuniform Fisher Inequality, Fisher's BIBD Theorem, and de Bruijn–Erdős

This module develops three foundational theorems of finite incidence geometry and block-design
theory purely over `ℕ` and `ℚ` (without `Real`, enforced by `assert_not_exists Real`):

1. **Majumdar's nonuniform Fisher inequality ([Majumdar1953]):** any injective family of nonempty
   subsets of a finite set `κ` whose distinct members pairwise meet in `lam` points satisfies
   `|ι| ≤ |κ|` (`majumdar_card_le_of_card_inter_eq`). When some set has size `lam`, complements are
   pairwise disjoint; otherwise the positive-definite nonuniform Gram bound
   `Cslib.ForMathlib.Fintype.card_le_of_dotProduct_eq_ite_diag` in
   `CslibFrontier.Foundations.LinearAlgebra.Matrix.UniformGram` yields `|ι| ≤ |κ|` directly. This
   generalizes the uniform Fisher inequality in
   `CslibFrontier.Foundations.Combinatorics.SetFamily.Oddtown`.
2. **Fisher's BIBD parameter laws and inequality ([Fisher1940]):** general `(v, b, r, k, lam)`
   balanced incomplete block designs (`IsBIBD`), double-counting identities `v * r = b * k`
   (`IsBIBD.card_points_mul_point_eq`) and `r * (k - 1) = lam * (v - 1)`
   (`IsBIBD.point_mul_pred_eq`), and Fisher's inequality `v ≤ b`
   (`IsBIBD.card_points_le_card_blocks`).
3. **de Bruijn–Erdős linear-space theorem with equality characterization ([deBruijnErdos1948]):**
   for every finite linear space `L` on `|P| ≥ 2` points (`IsFiniteLinearSpace`), `|P| ≤ |L|`
   with equality `|L| = |P|` iff `L` is either a near-pencil (`IsNearPencil`) or a nondegenerate
   finite projective plane (`IsProjectivePlaneSpace`), and these two families are mutually
   exclusive (`de_bruijn_erdos_le_and_eq_iff`). The proof bridges `IsFiniteLinearSpace` to
   Mathlib's `Configuration.HasLines`, reusing `Configuration.HasLines.card_le`,
   `Configuration.HasLines.hasPoints`, and `Configuration.ProjectivePlane`.

## Main definitions

* `Cslib.Combinatorics.Design.IsBIBD`: general `(v, b, r, k, lam)` balanced incomplete block design.
* `Cslib.Combinatorics.Design.IsFiniteLinearSpace`: nondegenerate finite linear space on `P`.
* `Cslib.Combinatorics.Design.IsNearPencil`: near-pencil linear space on `|P| ≥ 3` points.
* `Cslib.Combinatorics.Design.IsProjectivePlaneSpace`: nondegenerate finite projective plane of
  order `n ≥ 2` presented as a linear space.

## Main results

* `Cslib.Combinatorics.Design.majumdar_card_le_of_card_inter_eq`: Majumdar's nonuniform Fisher
  inequality.
* `Cslib.Combinatorics.Design.IsBIBD.card_points_mul_point_eq`: BIBD incidence count
  `v * r = b * k`.
* `Cslib.Combinatorics.Design.IsBIBD.point_mul_pred_eq`: BIBD pair count
  `r * (k - 1) = lam * (v - 1)`.
* `Cslib.Combinatorics.Design.IsBIBD.card_points_le_card_blocks`: Fisher's inequality `v ≤ b`.
* `Cslib.Combinatorics.Design.IsNearPencil.card`: every near-pencil on `P` has `|P|` lines.
* `Cslib.Combinatorics.Design.de_bruijn_erdos_le_and_eq_iff`: de Bruijn–Erdős inequality
  `|P| ≤ |L|` and complete near-pencil / projective-plane equality characterization.

## References

* [R. A. Fisher, *An examination of the different possible solutions of a problem in incomplete
  blocks*][Fisher1940]
* [N. G. de Bruijn and P. Erdős, *On a combinatorial problem*][deBruijnErdos1948]
* [K. N. Majumdar, *On some theorems in combinatorics relating to incomplete block
  designs*][Majumdar1953]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Design

open Finset
open Cslib.ForMathlib.Fintype (card_le_of_dotProduct_eq_ite_diag)
open scoped BigOperators

/-! ### 1. Majumdar's nonuniform Fisher inequality -/

/-- **Majumdar's nonuniform Fisher inequality** ([Majumdar1953]): any injective family of nonempty
subsets of `κ` whose distinct members pairwise meet in `lam` points satisfies `|ι| ≤ |κ|`. -/
theorem majumdar_card_le_of_card_inter_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Finset κ) {lam : ℕ} (hInj : Function.Injective A) (hNe : ∀ i : ι, (A i).Nonempty)
    (hInter : ∀ i j : ι, i ≠ j → (A i ∩ A j).card = lam) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  by_cases hle1 : Fintype.card ι ≤ 1
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · omega
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
      have hκ : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨(hNe i₀).choose⟩
      omega
  · have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hge_lam (i : ι) : lam ≤ (A i).card := by
      obtain ⟨j, hij⟩ := exists_ne i
      exact (hInter i j hij.symm).symm.trans_le (card_le_card inter_subset_left)
    by_cases hex : ∃ i₀ : ι, (A i₀).card = lam
    · obtain ⟨i₀, hi₀⟩ := hex
      have hlam_pos : 1 ≤ lam := hi₀ ▸ card_pos.mpr (hNe i₀)
      have hsub (i : ι) : A i₀ ⊆ A i := by
        rcases eq_or_ne i i₀ with rfl | h
        · exact Subset.rfl
        · have heq : A i ∩ A i₀ = A i₀ :=
            eq_of_subset_of_card_le inter_subset_right (by rw [hInter i i₀ h, hi₀])
          exact heq ▸ inter_subset_left
      have hne_sd (i : ι) (hi : i ∈ (univ : Finset ι).erase i₀) : (A i \ A i₀).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
        exact ne_of_mem_erase hi (hInj (Subset.antisymm hemp (hsub i)))
      have hdisj : Set.PairwiseDisjoint (↑((univ : Finset ι).erase i₀) : Set ι)
          (fun i => A i \ A i₀) := fun i _ j _ hne =>
        disjoint_left.mpr fun x hxi hxj => by
          have heq : A i₀ = A i ∩ A j :=
            eq_of_subset_of_card_le (subset_inter (hsub i) (hsub j)) (by rw [hInter i j hne, hi₀])
          exact (mem_sdiff.mp hxi).2
            (heq ▸ mem_inter.mpr ⟨(mem_sdiff.mp hxi).1, (mem_sdiff.mp hxj).1⟩)
      have hcard_le : ((univ : Finset ι).erase i₀).card ≤ (univ \ A i₀).card :=
        calc ((univ : Finset ι).erase i₀).card
            = ∑ _i ∈ univ.erase i₀, 1 := by simp
          _ ≤ ∑ i ∈ univ.erase i₀, (A i \ A i₀).card :=
              sum_le_sum fun i hi => card_pos.mpr (hne_sd i hi)
          _ = ((univ.erase i₀).biUnion fun i => A i \ A i₀).card := (card_biUnion hdisj).symm
          _ ≤ (univ \ A i₀).card := card_le_card
              (biUnion_subset.mpr fun _ _ => sdiff_subset_sdiff (subset_univ _) Subset.rfl)
      rw [card_erase_of_mem (mem_univ _), card_sdiff_of_subset (subset_univ _),
        card_univ, card_univ, hi₀] at hcard_le
      omega
    · push Not at hex
      refine card_le_of_dotProduct_eq_ite_diag (K := ℚ)
        (fun i x => if x ∈ A i then 1 else 0) (fun i => ((A i).card : ℚ)) (lam : ℚ)
        (fun i j => ?_) (Nat.cast_nonneg lam)
        (fun i => Nat.cast_lt.mpr (lt_of_le_of_ne (hge_lam i) (Ne.symm (hex i))))
      have hdot : (fun x => if x ∈ A i then (1 : ℚ) else 0) ⬝ᵥ
          (fun x => if x ∈ A j then (1 : ℚ) else 0) = ((A i ∩ A j).card : ℚ) := by
        simp only [dotProduct, mul_ite, mul_one, mul_zero, ← ite_and, sum_boole]
        congr 2
        ext x
        simp [and_comm]
      rw [hdot]
      split_ifs with h
      · subst h; rw [inter_self]
      · rw [hInter i j h]

/-! ### 2. Balanced incomplete block designs and Fisher's inequality -/

/-- General `(v, b, r, k, lam)` balanced incomplete block design (`BIBD`) on finite point and block
types `P, B`. Incompleteness (`k < v`) and nontriviality (`2 ≤ v`, `1 ≤ lam`) are not bundled into
`IsBIBD` (so the parameter laws hold without them) and are passed explicitly to
`IsBIBD.card_points_le_card_blocks`. -/
structure IsBIBD {P B : Type*} [Fintype P] [Fintype B]
    (inc : P → B → Bool) (v b r k lam : ℕ) : Prop where
  card_points : Fintype.card P = v
  card_blocks : Fintype.card B = b
  card_block : ∀ bl : B, (univ.filter fun p : P => inc p bl = true).card = k
  card_point : ∀ p : P, (univ.filter fun bl : B => inc p bl = true).card = r
  card_pair : ∀ p₁ p₂ : P, p₁ ≠ p₂ →
    (univ.filter fun bl : B => inc p₁ bl = true ∧ inc p₂ bl = true).card = lam

/-- **BIBD incidence-count law:** `v * r = b * k`. -/
theorem IsBIBD.card_points_mul_point_eq {P B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v b r k lam : ℕ} (hD : IsBIBD inc v b r k lam) :
    v * r = b * k := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset P)) (t := (univ : Finset B)) (r := fun p bl => inc p bl = true)
  simp only [bipartiteAbove, bipartiteBelow, hD.card_point, hD.card_block, sum_const, card_univ,
    hD.card_points, hD.card_blocks, smul_eq_mul] at h
  exact h

/-- **BIBD pair-count law:** `r * (k - 1) = lam * (v - 1)` whenever `1 ≤ v`. -/
theorem IsBIBD.point_mul_pred_eq {P B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v b r k lam : ℕ} (hD : IsBIBD inc v b r k lam) (hv : 1 ≤ v) :
    r * (k - 1) = lam * (v - 1) := by
  classical
  obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp (by rw [hD.card_points]; omega : 0 < Fintype.card P)
  let Bp₀ : Finset B := univ.filter fun bl => inc p₀ bl = true
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Bp₀) (t := (univ : Finset P).erase p₀) (r := fun bl p => inc p bl = true)
  have hL : ∑ bl ∈ Bp₀, ((univ.erase p₀).bipartiteAbove (fun bl p => inc p bl = true) bl).card =
      r * (k - 1) := by
    calc _ = ∑ _bl ∈ Bp₀, (k - 1) := sum_congr rfl fun bl hbl => by
            have heq : (univ.erase p₀).bipartiteAbove (fun bl p => inc p bl = true) bl =
                (univ.filter fun p => inc p bl = true).erase p₀ := by
              ext p; simp [bipartiteAbove, and_comm]
            rw [heq, card_erase_of_mem (s := univ.filter fun p => inc p bl = true)
              (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hbl).2⟩), hD.card_block bl]
      _ = r * (k - 1) := by rw [sum_const, hD.card_point p₀, smul_eq_mul]
  have hR : ∑ p ∈ univ.erase p₀, (Bp₀.bipartiteBelow (fun bl p => inc p bl = true) p).card =
      lam * (v - 1) := by
    calc _ = ∑ _p ∈ univ.erase p₀, lam := sum_congr rfl fun p hp => by
            have heq : Bp₀.bipartiteBelow (fun bl p => inc p bl = true) p =
                univ.filter fun bl => inc p₀ bl = true ∧ inc p bl = true := by
              ext bl; simp [bipartiteBelow, Bp₀]
            rw [heq, hD.card_pair p₀ p (ne_of_mem_erase hp).symm]
      _ = lam * (v - 1) := by
            rw [sum_const, card_erase_of_mem (mem_univ p₀), card_univ, hD.card_points, smul_eq_mul,
              mul_comm]
  rw [← hL, ← hR]
  exact h

/-- **Fisher's inequality** ([Fisher1940]): every nontrivial BIBD (`2 ≤ v`, `1 ≤ lam`, `k < v`)
satisfies `v ≤ b`. -/
theorem IsBIBD.card_points_le_card_blocks {P B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v b r k lam : ℕ} (hD : IsBIBD inc v b r k lam)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) (hkv : k < v) : v ≤ b := by
  classical
  have hrk := hD.point_mul_pred_eq (by omega)
  have hlam_lt_r : lam < r := by
    by_contra h
    have h1 : r * (k - 1) ≤ lam * (k - 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : lam * (k - 1) < lam * (v - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  let A : P → Finset B := fun p => univ.filter fun bl => inc p bl = true
  have hInter (p₁ p₂ : P) (hne : p₁ ≠ p₂) : (A p₁ ∩ A p₂).card = lam := by
    rw [show A p₁ ∩ A p₂ = univ.filter fun bl => inc p₁ bl = true ∧ inc p₂ bl = true by
      ext bl; simp [A]]
    exact hD.card_pair p₁ p₂ hne
  have hInj : Function.Injective A := fun p₁ p₂ heq => by
    by_contra hne
    have hrlam : r = lam := by
      calc r = (A p₁).card := (hD.card_point p₁).symm
        _ = (A p₁ ∩ A p₂).card := by rw [heq, inter_self]
        _ = lam := hInter p₁ p₂ hne
    omega
  have hmaj := majumdar_card_le_of_card_inter_eq A hInj
    (fun p => card_pos.mp (by rw [hD.card_point p]; omega)) hInter
  rwa [hD.card_points, hD.card_blocks] at hmaj

/-! ### 3. Finite linear spaces and the de Bruijn–Erdős theorem -/

/-- Nondegenerate finite linear space on `P`: every line has `2 ≤ |ℓ| < |P|`, and every two
distinct points lie on a unique line in `L`. -/
structure IsFiniteLinearSpace {P : Type*} [Fintype P] (L : Finset (Finset P)) : Prop where
  two_le_card : ∀ ℓ ∈ L, 2 ≤ ℓ.card
  card_lt_univ : ∀ ℓ ∈ L, ℓ.card < Fintype.card P
  existsUnique_line : ∀ p q : P, p ≠ q → ∃! ℓ : Finset P, ℓ ∈ L ∧ p ∈ ℓ ∧ q ∈ ℓ

/-- A near-pencil on `P` (`|P| ≥ 3`): one line `univ.erase p₀` of size `|P| - 1` together with the
`|P| - 1` two-point lines `{p₀, q}` (`q ≠ p₀`). -/
@[expose] def IsNearPencil {P : Type*} [Fintype P] [DecidableEq P]
    (L : Finset (Finset P)) : Prop :=
  3 ≤ Fintype.card P ∧ ∃ p₀ : P,
    L = insert (univ.erase p₀) ((univ.erase p₀).image fun q => ({p₀, q} : Finset P))

/-- Every near-pencil on `P` has exactly `|P|` lines. -/
theorem IsNearPencil.card {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hNP : IsNearPencil L) :
    L.card = Fintype.card P := by
  obtain ⟨hP3, p₀, rfl⟩ := hNP
  have hnot : univ.erase p₀ ∉ (univ.erase p₀).image fun q => ({p₀, q} : Finset P) := by
    intro hm
    obtain ⟨q, _, hq⟩ := mem_image.mp hm
    exact (mem_erase.mp (hq ▸ mem_insert_self p₀ {q})).1 rfl
  have hinj : Set.InjOn (fun q => ({p₀, q} : Finset P)) ↑(univ.erase p₀) := by
    intro q₁ hq₁ q₂ _ heq
    dsimp only at heq
    have hm : q₁ ∈ ({p₀, q₂} : Finset P) := heq ▸ mem_insert_of_mem (mem_singleton_self q₁)
    simp only [mem_insert, mem_singleton] at hm
    exact hm.resolve_left (ne_of_mem_erase hq₁)
  rw [card_insert_of_notMem hnot, card_image_of_injOn hinj, card_erase_of_mem (mem_univ p₀),
    card_univ]
  omega

/-- A nondegenerate projective-plane linear space of order `n ≥ 2` on `P`. -/
@[expose] def IsProjectivePlaneSpace {P : Type*} [Fintype P] [DecidableEq P]
    (L : Finset (Finset P)) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ Fintype.card P = n ^ 2 + n + 1 ∧ L.card = n ^ 2 + n + 1 ∧
    (∀ ℓ ∈ L, ℓ.card = n + 1) ∧
    ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → (ℓ₁ ∩ ℓ₂).card = 1

section LinearSpaceHelpers

/-- Wrapper type of lines in `L` for bridging `IsFiniteLinearSpace` to
`Configuration.HasLines`. -/
private structure LineRef {P : Type*} (L : Finset (Finset P)) where
  val : Finset P
  mem : val ∈ L

private theorem LineRef.ext {P : Type*} {L : Finset (Finset P)} {a b : LineRef L}
    (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private instance {P : Type*} (L : Finset (Finset P)) : Membership P (LineRef L) :=
  ⟨fun l p => p ∈ l.val⟩

private def lineRefEquiv {P : Type*} (L : Finset (Finset P)) :
    LineRef L ≃ {ℓ : Finset P // ℓ ∈ L} where
  toFun l := ⟨l.val, l.mem⟩
  invFun l := ⟨l.val, l.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance {P : Type*} (L : Finset (Finset P)) : Fintype (LineRef L) :=
  Fintype.ofEquiv _ (lineRefEquiv L).symm

private theorem card_lineRef {P : Type*} (L : Finset (Finset P)) :
    Fintype.card (LineRef L) = L.card := by
  rw [Fintype.card_congr (lineRefEquiv L), Fintype.card_coe]

private theorem exists_line_notMem {P : Type*} [Fintype P]
    {L : Finset (Finset P)} (hP : 2 ≤ Fintype.card P) (hL : IsFiniteLinearSpace L) (p : P) :
    ∃ ℓ ∈ L, p ∉ ℓ := by
  have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q, hqp⟩ := exists_ne p
  obtain ⟨ℓ₁, ⟨hℓ₁L, hp1, hq1⟩, _⟩ := hL.existsUnique_line p q hqp.symm
  obtain ⟨r, _, hr_not⟩ := exists_mem_notMem_of_card_lt_card (s := ℓ₁) (t := univ)
    (by rw [card_univ]; exact hL.card_lt_univ ℓ₁ hℓ₁L)
  obtain ⟨ℓ₂, ⟨hℓ₂L, hq2, hr2⟩, _⟩ := hL.existsUnique_line q r (fun h => hr_not (h ▸ hq1))
  refine ⟨ℓ₂, hℓ₂L, fun hp2 => ?_⟩
  obtain ⟨_, _, huniq⟩ := hL.existsUnique_line p q hqp.symm
  exact hr_not (((huniq ℓ₂ ⟨hℓ₂L, hp2, hq2⟩).trans (huniq ℓ₁ ⟨hℓ₁L, hp1, hq1⟩).symm) ▸ hr2)

@[instance_reducible]
private noncomputable def hasLinesOfLinearSpace {P : Type*} [Fintype P]
    {L : Finset (Finset P)} (hP : 2 ≤ Fintype.card P) (hL : IsFiniteLinearSpace L) :
    Configuration.HasLines P (LineRef L) where
  exists_point l := by
    obtain ⟨p, _, hp⟩ := exists_mem_notMem_of_card_lt_card (s := l.val) (t := univ)
      (by rw [card_univ]; exact hL.card_lt_univ l.val l.mem)
    exact ⟨p, hp⟩
  exists_line p := by
    obtain ⟨ℓ, hℓL, hp⟩ := exists_line_notMem hP hL p
    exact ⟨⟨ℓ, hℓL⟩, hp⟩
  eq_or_eq {p₁ p₂ l₁ l₂} h₁ h₂ h₃ h₄ := by
    by_cases hp : p₁ = p₂
    · exact Or.inl hp
    · obtain ⟨_, _, huniq⟩ := hL.existsUnique_line p₁ p₂ hp
      exact Or.inr (LineRef.ext ((huniq l₁.val ⟨l₁.mem, h₁, h₂⟩).trans
        (huniq l₂.val ⟨l₂.mem, h₃, h₄⟩).symm))
  mkLine {p₁ p₂} h :=
    ⟨Classical.choose (hL.existsUnique_line p₁ p₂ h),
      (Classical.choose_spec (hL.existsUnique_line p₁ p₂ h)).1.1⟩
  mkLine_ax {p₁ p₂} h := (Classical.choose_spec (hL.existsUnique_line p₁ p₂ h)).1.2

private theorem pointCount_lineRef {P : Type*}
    {L : Finset (Finset P)} (l : LineRef L) :
    Configuration.pointCount P l = l.val.card := by
  let _ : Fintype {p : P // p ∈ l} := inferInstanceAs (Fintype ↥l.val)
  rw [Configuration.pointCount, Nat.card_eq_fintype_card]
  exact Fintype.card_coe l.val

private theorem isNearPencil_of_card_sdiff_eq_one {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hL : IsFiniteLinearSpace L) (hEq : L.card = Fintype.card P)
    {ℓ₀ : Finset P} (hℓ₀L : ℓ₀ ∈ L) (hdiff : (univ \ ℓ₀).card = 1) :
    IsNearPencil L := by
  obtain ⟨p₀, hp₀_eq⟩ := card_eq_one.mp hdiff
  have hℓ₀_eq : ℓ₀ = univ.erase p₀ := by
    ext x
    have hmem : x ∈ univ \ ℓ₀ ↔ x = p₀ := by rw [hp₀_eq, mem_singleton]
    simp only [mem_sdiff, mem_univ, true_and, mem_erase, and_true] at hmem ⊢
    tauto
  have hv_ge3 : 3 ≤ Fintype.card P := by
    have := hL.two_le_card ℓ₀ hℓ₀L
    have := hL.card_lt_univ ℓ₀ hℓ₀L
    omega
  refine ⟨hv_ge3, p₀, (eq_of_subset_of_card_le ?_
    (by rw [IsNearPencil.card ⟨hv_ge3, p₀, rfl⟩, hEq])).symm⟩
  refine insert_subset (hℓ₀_eq ▸ hℓ₀L) (image_subset_iff.mpr fun q hq => ?_)
  obtain ⟨ℓ, ⟨hℓL, hp₀ℓ, hqℓ⟩, _⟩ := hL.existsUnique_line p₀ q (ne_of_mem_erase hq).symm
  suffices h : ℓ = {p₀, q} from h ▸ hℓL
  ext x
  simp only [mem_insert, mem_singleton]
  refine ⟨fun hx => ?_, fun hx => hx.elim (· ▸ hp₀ℓ) (· ▸ hqℓ)⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨_, _, huniq⟩ := hL.existsUnique_line x q hnot.2
  have hℓ_eq : ℓ = ℓ₀ := (huniq ℓ ⟨hℓL, hx, hqℓ⟩).trans
    (huniq ℓ₀ ⟨hℓ₀L, hℓ₀_eq ▸ mem_erase.mpr ⟨hnot.1, mem_univ x⟩, hℓ₀_eq ▸ hq⟩).symm
  exact (mem_erase.mp (hℓ₀_eq ▸ hℓ_eq ▸ hp₀ℓ)).1 rfl

end LinearSpaceHelpers

open Configuration in
/-- **de Bruijn–Erdős finite linear space theorem** ([deBruijnErdos1948]): every finite linear
space `L` on `|P| ≥ 2` points satisfies `|P| ≤ |L|`, with equality `|L| = |P|` iff `L` is either a
near-pencil or a nondegenerate finite projective plane (mutually exclusive). -/
theorem de_bruijn_erdos_le_and_eq_iff {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hP : 2 ≤ Fintype.card P) (hL : IsFiniteLinearSpace L) :
    Fintype.card P ≤ L.card ∧
      ¬ (IsNearPencil L ∧ IsProjectivePlaneSpace L) ∧
      (L.card = Fintype.card P ↔ IsNearPencil L ∨ IsProjectivePlaneSpace L) := by
  classical
  let _ : HasLines P (LineRef L) := hasLinesOfLinearSpace hP hL
  have hle : Fintype.card P ≤ L.card := by
    simpa only [card_lineRef] using HasLines.card_le P (LineRef L)
  have hexcl : ¬ (IsNearPencil L ∧ IsProjectivePlaneSpace L) := by
    rintro ⟨⟨hP3, p₀, hNP⟩, ⟨n, hn2, _, _, hcard_n, _⟩⟩
    have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨q, hqp⟩ := exists_ne p₀
    have h2 : ({p₀, q} : Finset P).card = 2 := card_pair hqp.symm
    have h3 := hcard_n {p₀, q}
      (hNP ▸ mem_insert_of_mem (mem_image.mpr ⟨q, mem_erase.mpr ⟨hqp, mem_univ q⟩, rfl⟩))
    omega
  refine ⟨hle, hexcl, ⟨fun hEq => ?_, fun h => h.elim IsNearPencil.card
    (fun ⟨_, _, hcardP, hcardL, _, _⟩ => hcardL.trans hcardP.symm)⟩⟩
  by_cases hnp : ∃ ℓ₀ ∈ L, (univ \ ℓ₀).card = 1
  · obtain ⟨ℓ₀, hℓ₀L, hdiff⟩ := hnp
    exact Or.inl (isNearPencil_of_card_sdiff_eq_one hL hEq hℓ₀L hdiff)
  · push Not at hnp
    have hPL : Fintype.card P = Fintype.card (LineRef L) := by rw [card_lineRef, hEq]
    let _ : HasPoints P (LineRef L) := HasLines.hasPoints hPL
    have hge2 (ℓ : Finset P) (hℓL : ℓ ∈ L) : 1 < (univ \ ℓ).card := by
      have := hL.card_lt_univ ℓ hℓL
      have := hnp ℓ hℓL
      rw [card_sdiff_of_subset (subset_univ _), card_univ] at *
      omega
    have hcfg : ∃ (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : LineRef L),
        p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧ p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃ := by
      obtain ⟨ℓ₁, hℓ₁L⟩ := card_pos.mp (by omega : 0 < L.card)
      obtain ⟨p₂, hp₂, p₃, hp₃, hp23⟩ := one_lt_card.mp (hge2 ℓ₁ hℓ₁L)
      let l₂ : LineRef L := HasLines.mkLine hp23
      have hl₂ : p₂ ∈ l₂ ∧ p₃ ∈ l₂ := HasLines.mkLine_ax hp23
      obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := one_lt_card.mp (hge2 l₂.val l₂.mem)
      let l₃ : LineRef L := HasLines.mkLine (fun (h : p₂ = q₁) => (mem_sdiff.mp hq₁).2 (h ▸ hl₂.1))
      have hl₃ : p₂ ∈ l₃ ∧ q₁ ∈ l₃ := HasLines.mkLine_ax _
      have hp₃3 : p₃ ∉ l₃ := fun h => (mem_sdiff.mp hq₁).2 <|
        (Nondegenerate.eq_or_eq hl₂.1 hl₂.2 hl₃.1 h).resolve_left hp23 ▸ hl₃.2
      by_cases hq₂3 : q₂ ∈ l₃
      · let l₃' : LineRef L :=
          HasLines.mkLine (fun (h : p₃ = q₁) => (mem_sdiff.mp hq₁).2 (h ▸ hl₂.2))
        have hl₃' : p₃ ∈ l₃' ∧ q₁ ∈ l₃' := HasLines.mkLine_ax _
        refine ⟨q₂, p₃, p₂, ⟨ℓ₁, hℓ₁L⟩, l₂, l₃', (mem_sdiff.mp hq₂).2, fun h => hp₃3 ?_,
          (mem_sdiff.mp hp₃).2, hl₂.2, hl₃'.1, (mem_sdiff.mp hp₂).2, hl₂.1,
          fun h => (mem_sdiff.mp hq₁).2 ?_⟩
        · exact (Nondegenerate.eq_or_eq hl₃.2 hq₂3 hl₃'.2 h).resolve_left hq12 ▸ hl₃'.1
        · exact (Nondegenerate.eq_or_eq hl₂.1 hl₂.2 h hl₃'.1).resolve_left hp23 ▸ hl₃'.2
      · exact ⟨q₂, p₂, p₃, ⟨ℓ₁, hℓ₁L⟩, l₂, l₃, (mem_sdiff.mp hq₂).2, hq₂3, (mem_sdiff.mp hp₂).2,
          hl₂.1, hl₃.1, (mem_sdiff.mp hp₃).2, hl₂.2, hp₃3⟩
    let _ : ProjectivePlane P (LineRef L) := { exists_config := hcfg }
    refine Or.inr ⟨ProjectivePlane.order P (LineRef L), ProjectivePlane.one_lt_order P (LineRef L),
      ProjectivePlane.card_points P (LineRef L),
      by rw [← card_lineRef, ProjectivePlane.card_lines P (LineRef L)],
      fun ℓ hℓ => by simpa only [pointCount_lineRef] using
        ProjectivePlane.pointCount_eq P (⟨ℓ, hℓ⟩ : LineRef L),
      fun ℓ₁ h1 ℓ₂ h2 hne => ?_⟩
    obtain ⟨p, hp, huniq⟩ := HasPoints.existsUnique_point P (LineRef L)
      ⟨ℓ₁, h1⟩ ⟨ℓ₂, h2⟩ (fun h => hne (congrArg LineRef.val h))
    rw [show ℓ₁ ∩ ℓ₂ = {p} from by
      ext q
      simp only [mem_inter, mem_singleton]
      exact ⟨huniq q, fun hq => hq ▸ hp⟩, card_singleton]

/-! ### Non-vacuity witnesses -/

/-- Concrete non-vacuity witness: the triangle on `Fin 3` is a finite linear space and a
near-pencil attaining equality `|L| = |P| = 3`. -/
private example :
    let L : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
    IsFiniteLinearSpace L ∧ IsNearPencil L := by
  refine ⟨⟨by decide, by decide, ?_⟩, by decide, 0, by decide⟩
  intro p q hpq
  refine ⟨{p, q}, ?_, fun ℓ ⟨hℓ, hp, hq⟩ => ?_⟩
  · fin_cases p <;> fin_cases q <;> first | exact (hpq rfl).elim | decide
  · simp only [mem_insert, mem_singleton] at hℓ
    fin_cases p <;> fin_cases q <;> first
      | exact (hpq rfl).elim
      | (rcases hℓ with rfl | rfl | rfl <;> first
          | decide | exact absurd hp (by decide) | exact absurd hq (by decide))

/-- Concrete non-vacuity witness: the Fano plane on `Fin 7` (cyclic difference set `{0, 1, 3}`)
is a `(7, 7, 3, 3, 1)` BIBD. -/
private example :
    IsBIBD (fun (p b : Fin 7) => decide (p = b ∨ p = b + 1 ∨ p = b + 3)) 7 7 3 3 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

end Cslib.Combinatorics.Design
