/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IndexedAction
public import Mathlib.Data.Nat.Factorial.Basic
import CslibFrontier.Foundations.Data.BitString.ThreeProbeCover
import Cslib.Computability.Circuit.Boolean.Counting

/-!
# Approximating a three-probe map by indexed actions

A generator with three nonadaptive exclusive-or inputs per bit challenges any small
set of allowed output words. If a continuation only produces allowed words for cheap
actions, the action cost and the number of mistaken output positions must pay for
the available gate budget, up to an explicit repair term. For a fixed allowed set,
a continuation may depend on the seed if its cheap outputs belong to the set. For
the family bound, only the choice of a member of the fixed family can depend on
the seed. The gate basis is the Boolean interpretation of CSLib.

## Main results

* `Cslib.Circuits.Boolean.exists_threeProbe_action_bound` gives a finite, original
  tradeoff. It uses an output count and the cheaper of direct and shared address tests.
* `Cslib.Circuits.Boolean.exists_threeProbe_family_bound` counts the available actions
  directly for any finite family of continuations and address encodings.
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

/-- A single three-probe generator works against every output family below the count
threshold. For each family, the same seed witnesses the bound for all continuations
whose actions of size at most `s` stay in that family, and all candidate circuits.
The error is counted in output positions. -/
theorem exists_threeProbe_action_bound {α ι : Type*} [Fintype α] [Fintype ι]
    (b t : ℕ) (hseed : t * (3 * (2 ^ b - (b + 1))) ≤ Fintype.card α)
    (hspace : Fintype.card α + t * b ≤ Fintype.card ι) :
    ∃ F : (α → Bool) → ι → Bool,
      (∀ i, ∃ p q r : Option α, ∀ x, F x i =
        (p.elim false x ^^ q.elim false x ^^ r.elim false x)) ∧
      ∀ B : Finset (ι → Bool), #B < 2 ^ (Fintype.card α + t * b) →
        ∃ x, ∀ {w m : ℕ} (code : ι ↪ BitString w) (halt value : BitString m)
          (resume : ι → BooleanFunction m → Bool) (s : ℕ), halt ≠ value →
          (∀ g : BooleanFunction (w + m), complexity interpretation (single g) ≤ s →
            runIndexedAction code halt value resume g ∈ B) →
          ∀ f : BooleanFunction (w + m), s < complexity interpretation (single f) +
            indexedRepairCost w
              (hammingDist (runIndexedAction code halt value resume f) (F x) + t) := by
  obtain ⟨F, reads, cover⟩ :=
    BitString.exists_threeProbe_near_missing b t hseed hspace
  refine ⟨F, reads, fun B hB => ?_⟩
  obtain ⟨x, y, hy, hxy⟩ := cover B hB
  refine ⟨x, fun {w m} code halt value resume s hne hB' f => ?_⟩
  obtain ⟨g, hg, hc⟩ := exists_runIndexedAction_eq code halt value resume hne f y
  have hlt : s < complexity interpretation (single g) :=
    lt_of_not_ge fun h => hy (hg ▸ hB' g h)
  have hd := (hammingDist_triangle (runIndexedAction code halt value resume f) (F x) y).trans
    (Nat.add_le_add_left hxy _)
  exact (hlt.trans_le hc).trans_le (Nat.add_le_add_left (indexedRepairCost_mono w hd) _)

/-- One seed defeats all the indexed choices of address encoding, query pair and
continuation at once, up to the stated error cost. The sole counting condition uses
the De Morgan circuit count with the factorial saving for gate relabelings. The family
is chosen after the generator but before the seed. -/
theorem exists_threeProbe_family_bound {α ι : Type*} [Fintype α] [Fintype ι]
    (b t : ℕ) (hseed : t * (3 * (2 ^ b - (b + 1))) ≤ Fintype.card α)
    (hspace : Fintype.card α + t * b ≤ Fintype.card ι) :
    ∃ F : (α → Bool) → ι → Bool,
      (∀ i, ∃ p q r : Option α, ∀ x, F x i =
        (p.elim false x ^^ q.elim false x ^^ r.elim false x)) ∧
      ∀ {δ : Type*} [Fintype δ] {w m : ℕ} (code : δ → ι ↪ BitString w)
        (halt value : δ → BitString m) (resume : δ → ι → BooleanFunction m → Bool) (s : ℕ),
        (∀ j, halt j ≠ value j) →
        Fintype.card δ * ((s + 1) * (5 * (w + m + s + 1) ^ 2) ^ s * (w + m + s)) <
          2 ^ (Fintype.card α + t * b) * s.factorial →
        ∃ x, ∀ (j : δ) (f : BooleanFunction (w + m)),
          s < complexity interpretation (single f) + indexedRepairCost w
            (hammingDist (runIndexedAction (code j) (halt j) (value j) (resume j) f) (F x) +
              t) := by
  classical
  obtain ⟨F, reads, bound⟩ := exists_threeProbe_action_bound b t hseed hspace
  refine ⟨F, reads, ?_⟩
  intro δ _ w m code halt value resume s hne hcount
  let small := (computableFunctions (w + m) s).toFinite.toFinset
  let outputs := ((univ : Finset δ) ×ˢ small).image fun z =>
    runIndexedAction (code z.1) (halt z.1) (value z.1) (resume z.1) z.2
  have hcard : #outputs < 2 ^ (Fintype.card α + t * b) := by
    refine card_image_le.trans_lt ?_
    have hs : #small = (computableFunctions (w + m) s).ncard :=
      (Set.ncard_eq_toFinset_card (computableFunctions (w + m) s)).symm
    rw [card_product, card_univ, hs]
    apply Nat.lt_of_mul_lt_mul_right (a := s.factorial)
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (card_computableFunctions_mul_factorial_le (w + m) s)).trans_lt
      hcount
  obtain ⟨x, hx⟩ := bound outputs hcard
  refine ⟨x, fun j => hx (code j) (halt j) (value j) (resume j) s (hne j) ?_⟩
  intro g hg
  have hg' : g ∈ computableFunctions (w + m) s := mem_computableFunctions.mpr
    (complexity_le_iff.mp hg)
  exact mem_image.mpr ⟨(j, g), mem_product.mpr
    ⟨mem_univ _, (Set.Finite.mem_toFinset _).mpr hg'⟩, rfl⟩

-- Direct repair of 50000 positions would cost 2500008 gates, more than the entire
-- budget of 390000. The shared tables cost 32762, leaving a positive lower bound
-- even for a family of 2^780000 different ways to use the same action interface.
private example :
    ∃ F : BitString 16477216 → BitString 24 → Bool,
      (∀ i, ∃ p q r : Option (Fin 16477216), ∀ x, F x i =
        (p.elim false x ^^ q.elim false x ^^ r.elim false x)) ∧
      ∀ {δ : Type*} [Fintype δ], Fintype.card δ ≤ 2 ^ 780000 →
        ∀ (code : δ → BitString 24 ↪ BitString 24) (halt value : δ → BitString 1)
          (resume : δ → BitString 24 → BooleanFunction 1 → Bool),
          (∀ j, halt j ≠ value j) → ∃ x, ∀ j (f : BooleanFunction (24 + 1)),
            runIndexedAction (code j) (halt j) (value j) (resume j) f = F x →
            257231 ≤ complexity interpretation (single f) := by
  have ha := Fintype.card_fin 16477216
  have hi : Fintype.card (BitString 24) = 2 ^ 24 := by simp [BitString]
  obtain ⟨F, reads, H⟩ := exists_threeProbe_family_bound (α := Fin 16477216) (ι := BitString 24)
    6 50000 (by rw [ha]; decide) (by rw [ha, hi]; decide)
  refine ⟨F, reads, ?_⟩
  intro δ _ hd code halt value resume hne
  have hcount : Fintype.card δ *
      ((390000 + 1) * (5 * (24 + 1 + 390000 + 1) ^ 2) ^ 390000 * (24 + 1 + 390000)) <
      2 ^ (16477216 + 50000 * 6) * Nat.factorial 390000 := by
    refine lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_right _ (Nat.factorial_pos 390000))
    have estimate (s : ℕ) (h₁ : s + 1 ≤ 2 ^ 19)
        (h₂ : 5 * (24 + 1 + s + 1) ^ 2 ≤ 2 ^ 41) (h₃ : 24 + 1 + s ≤ 2 ^ 19) :
        (s + 1) * (5 * (24 + 1 + s + 1) ^ 2) ^ s * (24 + 1 + s) ≤ 2 ^ (19 + 41 * s + 19) := by
      rw [pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₂ s)) h₃
    have hs := estimate 390000 (by decide) (by decide) (by decide)
    refine lt_of_le_of_lt (Nat.mul_le_mul hd hs) ?_
    rw [← pow_add]
    have powers {u v : ℕ} (h : u < v) : (2 : ℕ) ^ u < 2 ^ v :=
      Nat.pow_lt_pow_right (by decide) h
    exact powers (by decide)
  obtain ⟨x, hx⟩ := H code halt value resume 390000 hne (by rw [ha]; exact hcount)
  refine ⟨x, fun j f heq => ?_⟩
  have h := hx j f
  rw [heq, hammingDist_self, zero_add,
    show indexedRepairCost 24 50000 = 132770 from by decide] at h
  exact Nat.le_of_add_le_add_right (b := 132770) h

end Cslib.Circuits.Boolean
