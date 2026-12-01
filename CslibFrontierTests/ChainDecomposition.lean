/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Algorithms.Lean.MaxFlow.GreeneKleitman
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Powerset

/-!
# Chain decomposition tests: Greene–Kleitman, comparability perfection, and infinite Dilworth

Kernel-checked witnesses (without `native_decide`) for
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Comparability` and
`CslibFrontier.Algorithms.Lean.MaxFlow.GreeneKleitman`:

1. **The 6-element Greene–Kleitman poset `GKPos`**: elements `{0, 1, 2, 3, 4, 5}` with
   `1 < 2 < 3 < 4`, `0 < 3 < 4`, and `1 < 2 < 5`.
   - `α₁ = 2` (antichain `{0, 2}`, chain partition `{{0, 3, 4}, {1, 2, 5}}`),
   - `α₂ = 4` (`2`-antichain family `{0, 2, 3, 5}`),
   - `α₃ = 5` (`3`-antichain family `{0, 1, 2, 3, 5}`, chain partition `{{1, 2, 3, 4}, {0}, {5}}`),
   - **No single chain partition is simultaneously `1`-optimal and `3`-optimal** (every `2`-chain
     partition splits into two `3`-chains with `3`-norm `6 > 5`).
   - Dual Greene's theorem (`ω₁ = 4`, `ω₂ = 6`) certified by explicit antichain partitions.
2. **Perfection of comparability and cocomparability graphs**:
   - Positive witnesses on `GKPos`: `χ = ω = 4` for `comparabilityGraph GKPos` and `χ = ω = 2` for
     `(comparabilityGraph GKPos)ᶜ`.
   - Negative witness: the `5`-cycle `SimpleGraph.cycleGraph 5` is NOT perfect (`ω = 2 < 3 = χ`).
3. **Infinite Dilworth's theorem**:
   - The infinite poset `ℕ × Fin 2` (product order) has width `2`: every finite antichain has size
     at most `2`, so `exists_chain_coloring_iff_forall_isAntichain_card_le` yields a `2`-chain
     covering, while no `1`-chain covering exists.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ChainDecomposition

open Cslib.Algorithms.Lean.MaxFlow
open SimpleGraph

/-! ### 1. The 6-element Greene–Kleitman poset -/

/-- The classic 6-element poset: `1 < 2 < 3 < 4`, `0 < 3 < 4`, `1 < 2 < 5`. -/
def GKPos : Type := Fin 6

instance : DecidableEq GKPos := inferInstanceAs (DecidableEq (Fin 6))
instance : Fintype GKPos := inferInstanceAs (Fintype (Fin 6))

/-- Order relation on `GKPos`. -/
def gkLe (a b : Fin 6) : Prop :=
  a = b ∨
  (a = 0 ∧ (b = 3 ∨ b = 4)) ∨
  (a = 1 ∧ (b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5)) ∨
  (a = 2 ∧ (b = 3 ∨ b = 4 ∨ b = 5)) ∨
  (a = 3 ∧ b = 4)

instance (a b : Fin 6) : Decidable (gkLe a b) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))

theorem gkLe_refl : ∀ a, gkLe a a := by decide
theorem gkLe_trans : ∀ a b c, gkLe a b → gkLe b c → gkLe a c := by decide
theorem gkLe_antisymm : ∀ a b, gkLe a b → gkLe b a → a = b := by decide

instance : PartialOrder GKPos where
  le := gkLe
  le_refl := gkLe_refl
  le_trans := gkLe_trans
  le_antisymm := gkLe_antisymm

instance : DecidableLE GKPos := fun (a b : Fin 6) => inferInstanceAs (Decidable (gkLe a b))
instance : DecidableLT GKPos := fun (a b : Fin 6) =>
  inferInstanceAs (Decidable (gkLe a b ∧ ¬ gkLe b a))

private def p (i : Fin 6) : GKPos := i

private def chainPart1 : Finset (Finset GKPos) :=
  {{p 0, p 3, p 4}, {p 1, p 2, p 5}}

private def chainPart3 : Finset (Finset GKPos) :=
  {{p 1, p 2, p 3, p 4}, {p 0}, {p 5}}

private def antiPart : Finset (Finset GKPos) :=
  {{p 0, p 1}, {p 2}, {p 3, p 5}, {p 4}}

private theorem isChain_of_forall {α : Type*} [LE α] {s : Finset α}
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a ≤ b ∨ b ≤ a) : IsChain (· ≤ ·) (s : Set α) := h

private theorem isAntichain_of_forall {α : Type*} [LE α] {s : Finset α}
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ a ≤ b) : IsAntichain (· ≤ ·) (s : Set α) := h

theorem chainPart1_isChainPartition : IsChainPartition chainPart1 where
  isChain C hC := isChain_of_forall (by
    have h : ∀ C ∈ chainPart1, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → a ≤ b ∨ b ≤ a := by decide
    exact h C hC)
  nonempty := by decide
  pairwiseDisjoint := by
    intro C₁ h₁ C₂ h₂ hne
    have h : ∀ C₁ ∈ chainPart1, ∀ C₂ ∈ chainPart1, C₁ ≠ C₂ → Disjoint C₁ C₂ := by decide
    exact h C₁ h₁ C₂ h₂ hne
  cover := by decide

theorem chainPart3_isChainPartition : IsChainPartition chainPart3 where
  isChain C hC := isChain_of_forall (by
    have h : ∀ C ∈ chainPart3, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → a ≤ b ∨ b ≤ a := by decide
    exact h C hC)
  nonempty := by decide
  pairwiseDisjoint := by
    intro C₁ h₁ C₂ h₂ hne
    have h : ∀ C₁ ∈ chainPart3, ∀ C₂ ∈ chainPart3, C₁ ≠ C₂ → Disjoint C₁ C₂ := by decide
    exact h C₁ h₁ C₂ h₂ hne
  cover := by decide

theorem antiPart_isAntichainPartition : IsAntichainPartition antiPart where
  isAntichain A hA := isAntichain_of_forall (by
    have h : ∀ A ∈ antiPart, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ≤ b := by decide
    exact h A hA)
  nonempty := by decide
  pairwiseDisjoint := by
    intro A₁ h₁ A₂ h₂ hne
    have h : ∀ A₁ ∈ antiPart, ∀ A₂ ∈ antiPart, A₁ ≠ A₂ → Disjoint A₁ A₂ := by decide
    exact h A₁ h₁ A₂ h₂ hne
  cover := by decide

private theorem isKAntichainFamily_of_forall {k : ℕ} {S : Finset GKPos}
    (h : ∀ C ∈ S.powerset, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → a ≤ b ∨ b ≤ a) → C.card ≤ k) :
    IsKAntichainFamily k S :=
  isKAntichainFamily_iff.mpr fun C hCS hC =>
    h C (Finset.mem_powerset.mpr hCS) fun _ ha _ hb hab => hC ha hb hab

private theorem isKChainFamily_of_forall {k : ℕ} {S : Finset GKPos}
    (h : ∀ A ∈ S.powerset, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ≤ b) → A.card ≤ k) :
    IsKChainFamily k S :=
  isKChainFamily_iff.mpr fun A hAS hA =>
    h A (Finset.mem_powerset.mpr hAS) fun _ ha _ hb hab => hA ha hb hab

/-- `α₁(GKPos) = 2`: certified by antichain `{0, 2}` and `chainPart1`. -/
theorem gkPos_alpha1 :
    (∀ S : Finset GKPos, IsKAntichainFamily 1 S → S.card ≤ 2) ∧
      IsKAntichainFamily 1 ({p 0, p 2} : Finset GKPos) :=
  ⟨exists_chainPartition_sum_min_le_iff.mp
      ⟨chainPart1, chainPart1_isChainPartition, by decide⟩,
    isKAntichainFamily_of_forall (by decide)⟩

/-- `α₂(GKPos) = 4`: certified by `2`-antichain family `{0, 2, 3, 5}` and `chainPart1`. -/
theorem gkPos_alpha2 :
    (∀ S : Finset GKPos, IsKAntichainFamily 2 S → S.card ≤ 4) ∧
      IsKAntichainFamily 2 ({p 0, p 2, p 3, p 5} : Finset GKPos) :=
  ⟨exists_chainPartition_sum_min_le_iff.mp
      ⟨chainPart1, chainPart1_isChainPartition, by decide⟩,
    isKAntichainFamily_of_forall (by decide)⟩

/-- `α₃(GKPos) = 5`: certified by `3`-antichain family `{0, 1, 2, 3, 5}` and `chainPart3`. -/
theorem gkPos_alpha3 :
    (∀ S : Finset GKPos, IsKAntichainFamily 3 S → S.card ≤ 5) ∧
      IsKAntichainFamily 3 ({p 0, p 1, p 2, p 3, p 5} : Finset GKPos) :=
  ⟨exists_chainPartition_sum_min_le_iff.mp
      ⟨chainPart3, chainPart3_isChainPartition, by decide⟩,
    isKAntichainFamily_of_forall (by decide)⟩

/-- **No single chain partition of `GKPos` is simultaneously `1`-optimal and `3`-optimal**:
any `1`-optimal chain partition has `2` chains, and no chain of size `≥ 4` has a chain
complement (`{0, 5}` is an antichain), so its `3`-norm is `6 > 5 = α₃(GKPos)`. -/
theorem gkPos_no_simultaneous_1_3_optimal :
    ¬ ∃ 𝒞 : Finset (Finset GKPos), IsChainPartition 𝒞 ∧
        ∑ C ∈ 𝒞, min C.card 1 = 2 ∧ ∑ C ∈ 𝒞, min C.card 3 = 5 := by
  rintro ⟨𝒞, h𝒞, h1, h3⟩
  rw [h𝒞.sum_min_one] at h1
  have hsum_card : ∑ C ∈ 𝒞, C.card = 6 := by
    have hunion : 𝒞.biUnion id = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact h𝒞.cover x
    have hcard := Finset.card_biUnion (s := 𝒞) (t := id) h𝒞.pairwiseDisjoint
    rw [hunion, Finset.card_univ] at hcard
    exact hcard.symm.trans (Fintype.card_fin 6)
  -- Some chain in `𝒞` must have card ≥ 4, else `∑ min |C| 3 = ∑ |C| = 6 ≠ 5`.
  have hex4 : ∃ C ∈ 𝒞, 4 ≤ C.card := by
    by_contra hall
    push Not at hall
    have heq : ∑ C ∈ 𝒞, min C.card 3 = ∑ C ∈ 𝒞, C.card :=
      Finset.sum_congr rfl fun C hC => Nat.min_eq_left (Nat.lt_succ_iff.mp (hall C hC))
    omega
  obtain ⟨C, hC, hC4⟩ := hex4
  -- The unique chain of size ≥ 4 in `GKPos` is `{1, 2, 3, 4}`.
  have hCeq : C = {p 1, p 2, p 3, p 4} := by
    have huniq : ∀ S : Finset GKPos, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a ≤ b ∨ b ≤ a) →
        4 ≤ S.card → S = {p 1, p 2, p 3, p 4} := by decide
    exact huniq C (fun a ha b hb hab => h𝒞.isChain C hC ha hb hab) hC4
  -- Since `𝒞.card = 2`, the other chain must cover both `0` and `5`.
  obtain ⟨C₀, hC₀, h0⟩ := h𝒞.cover (p 0)
  obtain ⟨C₅, hC₅, h5⟩ := h𝒞.cover (p 5)
  have hC₀_ne : C₀ ≠ C := fun h => by subst h; rw [hCeq] at h0; revert h0; decide
  have hC₅_ne : C₅ ≠ C := fun h => by subst h; rw [hCeq] at h5; revert h5; decide
  have hC₀_eq_C₅ : C₀ = C₅ := by
    have hcard_erase : (𝒞.erase C).card = 1 := by
      rw [Finset.card_erase_of_mem hC, h1]
    exact Finset.card_le_one.mp hcard_erase.le
      C₀ (Finset.mem_erase.mpr ⟨hC₀_ne, hC₀⟩) C₅ (Finset.mem_erase.mpr ⟨hC₅_ne, hC₅⟩)
  subst hC₀_eq_C₅
  have hcomp := h𝒞.isChain C₀ hC₀ h0 h5 (by decide)
  revert hcomp
  decide

/-- Strong duality on `GKPos`: every optimal pair `(S, 𝒞)` from Greene–Kleitman at `k = 3` has
`|S| = 5`, and `S` decomposes into `3` antichains. -/
theorem gkPos_strong_duality_k3 :
    ∃ (S : Finset GKPos) (𝒞 : Finset (Finset GKPos)),
      IsKAntichainFamily 3 S ∧ IsChainPartition 𝒞 ∧ S.card = 5 ∧
        (∃ f : S → Fin 3, ∀ i, IsAntichain (· ≤ ·) (f ⁻¹' {i})) := by
  obtain ⟨S, 𝒞, hS, h𝒞, heq⟩ := exists_isKAntichainFamily_and_chainPartition (α := GKPos) 3
  have hle : S.card ≤ 5 := gkPos_alpha3.1 S hS
  have hge : 5 ≤ S.card := by
    rw [heq]
    have h := gkPos_alpha3.2.card_le_sum_min h𝒞.isChain fun x _ => h𝒞.cover x
    rwa [show ({p 0, p 1, p 2, p 3, p 5} : Finset GKPos).card = 5 by decide] at h
  exact ⟨S, 𝒞, hS, h𝒞, le_antisymm hle hge,
    isKAntichainFamily_iff_exists_antichain_coloring.mp hS⟩

/-- Dual Greene's theorem on `GKPos`: `ω₁ = 4` and `ω₂ = 6` certified by `antiPart`. -/
theorem gkPos_omega1_and_omega2 :
    (∀ S : Finset GKPos, IsKChainFamily 1 S → S.card ≤ 4) ∧
    IsKChainFamily 1 ({p 1, p 2, p 3, p 4} : Finset GKPos) ∧
    (∀ S : Finset GKPos, IsKChainFamily 2 S → S.card ≤ 6) ∧
    IsKChainFamily 2 (Finset.univ : Finset GKPos) :=
  ⟨exists_antichainPartition_sum_min_le_iff.mp
      ⟨antiPart, antiPart_isAntichainPartition, by decide⟩,
    isKChainFamily_of_forall (by decide),
    exists_antichainPartition_sum_min_le_iff.mp
      ⟨antiPart, antiPart_isAntichainPartition, by decide⟩,
    isKChainFamily_of_forall (by decide)⟩

/-! ### 2. Comparability and cocomparability graph perfection witnesses -/

/-- `comparabilityGraph GKPos` is perfect with `χ = ω = 4`, and `(comparabilityGraph GKPos)ᶜ`
is perfect with `χ = ω = 2`. -/
theorem gkPos_comparability_perfection :
    (comparabilityGraph GKPos).chromaticNumber = 4 ∧
    (comparabilityGraph GKPos).cliqueNum = 4 ∧
    (comparabilityGraph GKPos)ᶜ.chromaticNumber = 2 ∧
    (comparabilityGraph GKPos)ᶜ.cliqueNum = 2 := by
  have hω : (comparabilityGraph GKPos).cliqueNum = 4 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨s, hs⟩ := (comparabilityGraph GKPos).exists_isNClique_cliqueNum
      have hch : IsChain (· ≤ ·) (s : Set GKPos) :=
        isClique_comparabilityGraph_iff.mp hs.isClique
      exact hs.card_eq ▸ gkPos_omega1_and_omega2.1 s (isKChainFamily_one_iff.mpr hch)
    · have hcl : (comparabilityGraph GKPos).IsClique
          (({p 1, p 2, p 3, p 4} : Finset GKPos) : Set GKPos) :=
        isClique_comparabilityGraph_iff.mpr (isKChainFamily_one_iff.mp gkPos_omega1_and_omega2.2.1)
      have hcard4 : ({p 1, p 2, p 3, p 4} : Finset GKPos).card = 4 := by decide
      exact hcard4 ▸ hcl.card_le_cliqueNum
  have hωc : (comparabilityGraph GKPos)ᶜ.cliqueNum = 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨s, hs⟩ := (comparabilityGraph GKPos)ᶜ.exists_isNClique_cliqueNum
      have hanti : IsAntichain (· ≤ ·) (s : Set GKPos) :=
        isIndepSet_comparabilityGraph_iff.mp
          ((SimpleGraph.isClique_compl (G := comparabilityGraph GKPos)).mp hs.isClique)
      exact hs.card_eq ▸ gkPos_alpha1.1 s (isKAntichainFamily_one_iff.mpr hanti)
    · have hcl : (comparabilityGraph GKPos)ᶜ.IsClique
          (({p 0, p 2} : Finset GKPos) : Set GKPos) :=
        (SimpleGraph.isClique_compl (G := comparabilityGraph GKPos)).mpr
          (isIndepSet_comparabilityGraph_iff.mpr
            (isKAntichainFamily_one_iff.mp gkPos_alpha1.2))
      have hcard2 : ({p 0, p 2} : Finset GKPos).card = 2 := by decide
      exact hcard2 ▸ hcl.card_le_cliqueNum
  have hχ := (isPerfect_comparabilityGraph (α := GKPos)).chromaticNumber_eq_cliqueNum
  have hχc := (isPerfect_compl_comparabilityGraph (α := GKPos)).chromaticNumber_eq_cliqueNum
  exact ⟨by rw [hχ, hω]; rfl, hω, by rw [hχc, hωc]; rfl, hωc⟩

/-- Negative perfection witness: the `5`-cycle `cycleGraph 5` is not perfect (`ω = 2 < 3 = χ`). -/
theorem not_isPerfect_cycleGraph_five : ¬ (cycleGraph 5).IsPerfect := by
  intro hperf
  have hχ : (cycleGraph 5).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 5 (by decide) ⟨2, rfl⟩
  have hω_le : (cycleGraph 5).cliqueNum ≤ 2 := by
    obtain ⟨s, hs⟩ := (cycleGraph 5).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    have hcheck : ∀ s : Finset (Fin 5),
        (∀ a ∈ s, ∀ b ∈ s, a ≠ b → (cycleGraph 5).Adj a b) → s.card ≤ 2 := by decide
    exact hcheck s hs.isClique
  have heq := hperf.chromaticNumber_eq_cliqueNum
  rw [hχ] at heq
  have h3 : (3 : ℕ) = (cycleGraph 5).cliqueNum := Nat.cast_injective heq
  omega

/-! ### 3. Infinite Dilworth witness: `ℕ × Fin 2` under the product order -/

/-- Every finite antichain in the infinite poset `ℕ × Fin 2` has size at most `2`, so infinite
Dilworth (`exists_chain_coloring_iff_forall_isAntichain_card_le`) yields a `2`-chain covering,
while no `1`-chain covering exists. -/
theorem nat_prod_fin2_infinite_dilworth :
    (∃ f : ℕ × Fin 2 → Fin 2, ∀ i, IsChain (· ≤ ·) (f ⁻¹' {i})) ∧
      ¬ ∃ f : ℕ × Fin 2 → Fin 1, ∀ i, IsChain (· ≤ ·) (f ⁻¹' {i}) := by
  constructor
  · rw [exists_chain_coloring_iff_forall_isAntichain_card_le]
    intro A hA
    have hinj : Set.InjOn Prod.snd (A : Set (ℕ × Fin 2)) := fun x hx y hy hxy => by
      by_contra hne
      rcases le_total x.1 y.1 with hle | hle
      · exact hA hx hy hne ⟨hle, le_of_eq hxy⟩
      · exact hA hy hx (Ne.symm hne) ⟨hle, le_of_eq hxy.symm⟩
    have hcard := Finset.card_le_card_of_injOn Prod.snd
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    simpa using hcard
  · rintro ⟨f, hf⟩
    have h01 : f (0, 1) = f (1, 0) := Subsingleton.elim _ _
    have hcomp := hf (f (1, 0)) h01 rfl (by decide)
    rcases hcomp with ⟨_, h⟩ | ⟨h, _⟩ <;> revert h <;> decide

end CslibFrontierTests.ChainDecomposition
