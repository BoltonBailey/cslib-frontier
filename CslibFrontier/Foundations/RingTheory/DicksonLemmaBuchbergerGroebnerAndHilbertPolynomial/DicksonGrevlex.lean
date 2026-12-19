/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Order.UpperLower.Closure

import Mathlib.Data.Finsupp.PWO

/-!
# Dickson's Monomial Lemma and the Graded Reverse Lexicographic Order

Pure-order monomial theory on `Fin n →₀ ℕ` (`assert_not_exists Real`, `assert_not_exists Complex`):
unique finite minimal antichain bases (`∃!`), the ascending chain condition on monomial upper sets,
and the graded reverse lexicographic order `grevlex` separated from `MonomialOrder.degLex` in
`n = 3` variables.

## Main definitions

* `Cslib.RingTheory.BuchbergerGroebner.grevlex` (with `@[simp]` lemmas
  `Cslib.RingTheory.BuchbergerGroebner.grevlex_lt_iff` and
  `Cslib.RingTheory.BuchbergerGroebner.grevlex_le_iff`).

## Main results

* `Cslib.RingTheory.BuchbergerGroebner.dickson_existsUnique_minimal_basis`,
  `Cslib.RingTheory.BuchbergerGroebner.dickson_monoideal_acc`,
  `Cslib.RingTheory.BuchbergerGroebner.degLex_separates_grevlex_fin3`.

## References

* P. Gordan (1899), *Neuer Beweis des Hilbertschen Satzes über homogene Funktionen*; L. E. Dickson
  (1913), *Finiteness of the odd perfect and primitive abundant numbers with n distinct prime
  factors*, Amer. J. Math. 35, 413–422 (Lemma A).
* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer,
  2015 (Ch. 2 §§2, 4).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.BuchbergerGroebner

open scoped MonomialOrder

/-! ### 1. Gordan–Dickson minimal monomial basis (`∃!`) and upper-set ACC -/

private def minElems {n : ℕ} (M : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ) :=
  {α ∈ M | ∀ β ∈ M, β ≤ α → β = α}

private lemma exists_minElem_le {n : ℕ} (M : Set (Fin n →₀ ℕ))
    {α : Fin n →₀ ℕ} (hα : α ∈ M) : ∃ β ∈ minElems M, β ≤ α := by
  let S : Set (Fin n →₀ ℕ) := {γ | γ ∈ M ∧ γ ≤ α}
  have hβ : wellFounded_lt.min S ⟨α, hα, le_rfl⟩ ∈ S := wellFounded_lt.min_mem S ⟨α, hα, le_rfl⟩
  exact ⟨_, ⟨hβ.left, fun γ hγM hγβ =>
    eq_of_le_of_not_lt hγβ (wellFounded_lt.not_lt_min S ⟨hγM, hγβ.trans hβ.right⟩)⟩, hβ.right⟩

/-- Dickson's unique finite minimal monomial basis theorem (`∃!`): every subset
`M : Set (Fin n →₀ ℕ)` admits a unique finite antichain `B : Finset (Fin n →₀ ℕ)` contained in
`M` whose upward closure equals `upperClosure M`. -/
theorem dickson_existsUnique_minimal_basis {n : ℕ} (M : Set (Fin n →₀ ℕ)) :
    ∃! B : Finset (Fin n →₀ ℕ),
      (B : Set (Fin n →₀ ℕ)) ⊆ M ∧
        (∀ α ∈ B, ∀ β ∈ B, α ≤ β → α = β) ∧
        upperClosure (B : Set (Fin n →₀ ℕ)) = upperClosure M := by
  have hfin : (minElems M).Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain fun _ hα _ hβ hne hle => hne (hβ.right _ hα.left hle)
  refine ⟨hfin.toFinset, ⟨fun _ hα => (hfin.mem_toFinset.mp hα).left,
      fun α hα _ hβ hle => (hfin.mem_toFinset.mp hβ).right α (hfin.mem_toFinset.mp hα).left hle,
      SetLike.ext fun γ => ?_⟩, ?_⟩
  · simp only [mem_upperClosure, Finset.mem_coe, hfin.mem_toFinset]
    refine ⟨fun ⟨α, hα, hαγ⟩ => ⟨α, hα.left, hαγ⟩, fun ⟨α, hα, hαγ⟩ => ?_⟩
    obtain ⟨β, hβmin, hβα⟩ := exists_minElem_le M hα
    exact ⟨β, hβmin, hβα.trans hαγ⟩
  · rintro B' ⟨hB'M, hanti, hgen⟩
    apply Finset.coe_injective
    rw [hfin.coe_toFinset]
    refine Set.Subset.antisymm (fun α hα => ⟨hB'M hα, fun β hβM hβα => ?_⟩) (fun α hα => ?_)
    · obtain ⟨γ, hγB', hγβ⟩ : β ∈ upperClosure (B' : Set (Fin n →₀ ℕ)) :=
        hgen ▸ ⟨β, hβM, le_rfl⟩
      exact le_antisymm hβα (hanti γ hγB' α hα (hγβ.trans hβα) ▸ hγβ)
    · obtain ⟨β, hβB', hβα⟩ : α ∈ upperClosure (B' : Set (Fin n →₀ ℕ)) :=
        hgen ▸ ⟨α, hα.left, le_rfl⟩
      exact hα.right β (hB'M hβB') hβα ▸ hβB'

/-- Ascending chain condition on monomial upper sets: every weakly ascending sequence of
upward-closed subsets of `Fin n →₀ ℕ` stabilizes at a finite threshold `N`. -/
theorem dickson_monoideal_acc {n : ℕ} (M : ℕ → Set (Fin n →₀ ℕ))
    (hmono : ∀ k : ℕ, IsUpperSet (M k)) (hchain : ∀ k : ℕ, M k ⊆ M (k + 1)) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → M k = M N := by
  have hle_sub : Monotone M := monotone_nat_of_le_succ hchain
  obtain ⟨B, ⟨hBU, _, hgen⟩, _⟩ := dickson_existsUnique_minimal_basis (⋃ k : ℕ, M k)
  let idx : (Fin n →₀ ℕ) → ℕ := fun α =>
    letI := Classical.dec (∃ k : ℕ, α ∈ M k)
    if h : ∃ k : ℕ, α ∈ M k then Classical.choose h else 0
  have hidx : ∀ α ∈ B, α ∈ M (idx α) := fun α hα => by
    have hex : ∃ k : ℕ, α ∈ M k := Set.mem_iUnion.mp (hBU hα)
    simpa only [idx, hex, ↓reduceDIte] using Classical.choose_spec hex
  refine ⟨B.sup idx, fun k hk => Set.Subset.antisymm (fun β hβk => ?_) (hle_sub hk)⟩
  obtain ⟨α, hαB, hαβ⟩ : β ∈ upperClosure (B : Set (Fin n →₀ ℕ)) :=
    hgen ▸ ⟨β, Set.mem_iUnion.mpr ⟨k, hβk⟩, le_rfl⟩
  exact hmono _ hαβ (hle_sub (Finset.le_sup hαB) (hidx α hαB))

/-! ### 2. Graded reverse lexicographic order (`grevlex`) and `n = 3` separation from `degLex` -/

private def GrevLex (n : ℕ) : Type := Fin n →₀ ℕ
private def toGrevLex {n : ℕ} : (Fin n →₀ ℕ) ≃ GrevLex n := Equiv.refl _
private def ofGrevLex {n : ℕ} : GrevLex n ≃ (Fin n →₀ ℕ) := Equiv.refl _

private noncomputable instance {n : ℕ} : AddCommMonoid (GrevLex n) := ofGrevLex.addCommMonoid

private def grevLexKey {n : ℕ} (x : GrevLex n) : Lex (ℕ × (Colex (Fin n →₀ ℕ))ᵒᵈ) :=
  toLex ((ofGrevLex x).degree, OrderDual.toDual (toColex (ofGrevLex x)))

private noncomputable instance {n : ℕ} : LinearOrder (GrevLex n) :=
  LinearOrder.lift' grevLexKey fun _ _ h =>
    ofGrevLex.injective (congrArg (fun p => ofColex (OrderDual.ofDual (ofLex p).snd)) h)

private lemma grevLex_lt_iff_aux {n : ℕ} {x y : GrevLex n} :
    x < y ↔
      (ofGrevLex x).degree < (ofGrevLex y).degree ∨
        ((ofGrevLex x).degree = (ofGrevLex y).degree ∧
          ∃ i : Fin n, (∀ j : Fin n, i < j → ofGrevLex x j = ofGrevLex y j) ∧
            ofGrevLex y i < ofGrevLex x i) := by
  change grevLexKey x < grevLexKey y ↔ _
  dsimp only [grevLexKey]
  rw [Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual, Finsupp.Colex.lt_iff]
  refine or_congr_right (and_congr_right fun _ => exists_congr fun _ => ?_)
  exact and_congr_left fun _ => forall_congr' fun _ => imp_congr_right fun _ => eq_comm

private instance {n : ℕ} : IsOrderedAddMonoid (GrevLex n) where
  add_le_add_left a b h c := by
    rcases h.eq_or_lt with rfl | hlt
    · exact le_rfl
    · apply le_of_lt
      rw [grevLex_lt_iff_aux] at hlt ⊢
      have had : ∀ u v : GrevLex n, ofGrevLex (u + v) = ofGrevLex u + ofGrevLex v := fun _ _ => rfl
      rw [had, had, map_add, map_add]
      rcases hlt with hdeg | ⟨hdeg, i, hafter, hi⟩
      · exact Or.inl (Nat.add_lt_add_right hdeg _)
      · exact Or.inr ⟨congrArg (· + (ofGrevLex c).degree) hdeg, i,
          fun j hj => by simp only [FunLike.coe_add, Pi.add_apply, hafter j hj],
          by simpa only [FunLike.coe_add, Pi.add_apply] using Nat.add_lt_add_right hi _⟩

private lemma toGrevLex_monotone {n : ℕ} : Monotone (toGrevLex (n := n)) := fun _ _ h =>
  h.eq_or_lt.elim (fun heq => heq ▸ le_rfl) fun hlt =>
    le_of_lt (grevLex_lt_iff_aux.mpr (Or.inl (Finsupp.degree_strictMono hlt)))

private instance {n : ℕ} : WellFoundedLT (GrevLex n) := by
  rw [WellFoundedLT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  obtain ⟨_, _, hab, hle⟩ := wellQuasiOrdered_le (fun k => ofGrevLex (f k))
  exact (f.map_rel_iff.mpr hab).not_ge (toGrevLex_monotone hle)

/-- Graded reverse lexicographic monomial order on `Fin n →₀ ℕ` (total degree first, ties broken
by smaller exponent in the last differing coordinate, so `X 0 > X 1 > … > X (n - 1)`). -/
noncomputable def grevlex (n : ℕ) : MonomialOrder (Fin n) where
  syn := GrevLex n
  toSyn := { toEquiv := toGrevLex, map_add' := fun _ _ => rfl }
  toSyn_monotone := toGrevLex_monotone

/-- Strict comparison characterization for `grevlex n`. -/
@[simp] theorem grevlex_lt_iff {n : ℕ} {α β : Fin n →₀ ℕ} :
    α ≺[grevlex n] β ↔
      α.degree < β.degree ∨
        (α.degree = β.degree ∧
          ∃ i : Fin n, (∀ j : Fin n, i < j → α j = β j) ∧ β i < α i) :=
  grevLex_lt_iff_aux

/-- Non-strict comparison characterization for `grevlex n`. -/
@[simp] theorem grevlex_le_iff {n : ℕ} {α β : Fin n →₀ ℕ} :
    α ≼[grevlex n] β ↔
      α = β ∨ α.degree < β.degree ∨
        (α.degree = β.degree ∧
          ∃ i : Fin n, (∀ j : Fin n, i < j → α j = β j) ∧ β i < α i) := by
  rw [le_iff_eq_or_lt, (grevlex n).toSyn.injective.eq_iff, grevlex_lt_iff]

/-- Separation between `MonomialOrder.degLex` and `grevlex 3` in three variables:
`X Y² ≺[degLex] X² Z`, whereas `X² Z ≺[grevlex 3] X Y²`. -/
theorem degLex_separates_grevlex_fin3 :
    let α : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
    let β : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 1
    α ≺[MonomialOrder.degLex] β ∧ β ≺[grevlex 3] α := by
  intro α β
  have hdeg : α.degree = 3 ∧ β.degree = 3 := by
    simp only [α, β, map_add, Finsupp.degree_single, and_self]
  constructor
  · rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff, ofDegLex_toDegLex, ofDegLex_toDegLex,
      hdeg.left, hdeg.right]
    refine Or.inr ⟨rfl, Finsupp.Lex.lt_iff.mpr ⟨0, fun j hj =>
      False.elim (Nat.not_lt_zero j.val hj), ?_⟩⟩
    change α 0 < β 0
    simp only [α, β, FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
    decide
  · rw [grevlex_lt_iff]
    refine Or.inr ⟨hdeg.right.trans hdeg.left.symm, 2,
      fun j hj => False.elim (Nat.not_lt.mpr (Nat.le_of_lt_succ j.isLt) hj), ?_⟩
    simp only [α, β, FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
    decide

end Cslib.RingTheory.BuchbergerGroebner
