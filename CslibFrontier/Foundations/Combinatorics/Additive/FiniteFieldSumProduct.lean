/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Data.Finset.SumSubadd
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Action.Pointwise.Finset
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Finite-field sum–product, Relative Petridis, and Garaev–Sárközy inequalities

Strictly zero-`Real` (`assert_not_exists Real`), purely combinatorial and algebraic formalization
of three pillars of finite-field additive combinatorics (reusing Mathlib's zero-`Real`
`Mathlib.Combinatorics.Additive.PluenneckeRuzsa` for Ruzsa triangle inequalities and
`Mathlib.Algebra.Order.BigOperators.Ring.Finset` for Cauchy–Schwarz):

1. **Part A — Relative-Petridis / Katz–Shen large-subset two-summand Plünnecke lemma:**
   Proves the division-free `ℕ` large-subset two-summand Plünnecke–Petridis inequality
   `petridis_katz_shen_subset_mul` (with `@[to_additive]` pair `petridis_katz_shen_subset_add`).
2. **Part B — Character-free, pure-`ℤ` Sárközy (2005) and Garaev (2008) large-set pincer:**
   Proves the exact pure-`ℤ` discrepancy inequality for `a + b = c * d`
   (`sarkozy_card_add_eq_mul_sq_le`), sharpened solvability down to non-strict equality
   `q ^ 3 ≤ #A * #B * #C * #D` (`sarkozy_exists_add_eq_mul`, matched by
   `sarkozy_exists_no_add_eq_mul` at `(q - 1) ^ 2 * (q + 1) / 8`), expansion past `q / 2` and
   two-fold full-field covering from `q ^ 2 ≤ #A * #B * #C`
   (`card_add_mul_gt_half_and_two_eq_univ`, paired with the `q ≡ 3 (mod 4)` quadratic-residue
   obstruction `exists_card_eq_half_not_zero_mem_add_mul`), Garaev's exact large-set sum–product
   inequality (`garaev_sum_product_exact`, `garaev_sum_product_all`), and Garaev's matching
   `< 4 * p * N` extremal construction in `ZMod p` for every `1 ≤ N ≤ p`
   (`garaev_exists_extremal_sum_product`).
3. **Part C — Log-free Katz–Shen (2008) `ZMod p` and Bourgain–Katz–Tao (2004) sum–product:**
   Eliminates the logarithmic loss via a `4 / 5` reverse-dyadic geometric pigeonhole, proving
   `katz_shen_sum_product`, `katz_shen_diff_product`, `katz_shen_pow_fourteen_le`, and the seamless
   all-scale `15 / 14` bound `sum_product_pow_fifteen_le` (`#A ^ 8 ≤ p ^ 7`); establishes the exact
   all-field subfield-coset rigidity characterization `max_card_add_card_mul_eq_iff` (and
   prime-field specialization `max_card_add_card_mul_eq_iff_zmod`); and proves the log-free
   `25 / 24` subfield-avoiding dichotomy over any field `F` with finite exceptional subfield `K`
   (specializing to every finite field; `bourgain_katz_tao_finiteField_sum_product`).

## Main results

* `Cslib.Combinatorics.Additive.petridis_katz_shen_subset_mul` (and its `@[to_additive]` pair
  `Cslib.Combinatorics.Additive.petridis_katz_shen_subset_add`).
* `Cslib.Combinatorics.Additive.sum_erase_zero_sq_sum_sub_mul_eq`,
  `Cslib.Combinatorics.Additive.sarkozy_card_add_eq_mul_sq_le`,
  `Cslib.Combinatorics.Additive.sarkozy_exists_add_eq_mul`,
  `Cslib.Combinatorics.Additive.sarkozy_exists_no_add_eq_mul`,
  `Cslib.Combinatorics.Additive.card_add_mul_gt_half_and_two_eq_univ`,
  `Cslib.Combinatorics.Additive.exists_card_eq_half_not_zero_mem_add_mul`,
  `Cslib.Combinatorics.Additive.garaev_sum_product_exact`,
  `Cslib.Combinatorics.Additive.garaev_sum_product_all`,
  `Cslib.Combinatorics.Additive.garaev_exists_extremal_sum_product`.
* `Cslib.Combinatorics.Additive.katz_shen_sum_product`,
  `Cslib.Combinatorics.Additive.katz_shen_diff_product`,
  `Cslib.Combinatorics.Additive.katz_shen_pow_fourteen_le`,
  `Cslib.Combinatorics.Additive.sum_product_pow_fifteen_le`,
  `Cslib.Combinatorics.Additive.max_card_add_card_mul_eq_iff`,
  `Cslib.Combinatorics.Additive.max_card_add_card_mul_eq_iff_zmod`,
  `Cslib.Combinatorics.Additive.bourgain_katz_tao_finiteField_sum_product`.

## References

* J. Bourgain, N. H. Katz, and T. Tao, *A sum-product estimate in finite fields, and applications*,
  Geom. Funct. Anal. (2004).
* M. Z. Garaev, *An explicit sum-product estimate in `𝔽_p`*, Int. Math. Res. Not. (2007).
* M. Z. Garaev, *The sum-product estimate for large subsets of prime fields*, Proc. Amer. Math.
  Soc. (2008).
* N. H. Katz and C.-Y. Shen, *A slight improvement to Garaev's sum product estimate*, Proc. Amer.
  Math. Soc. (2008).
* G. Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*, Combinatorica
  (2012).
* I. Z. Ruzsa, *An application of graph theory to additive number theory* (1989); *An analog of
  Freiman's theorem in groups*, Astérisque (1999).
* A. Sárközy, *On sums and products of residues modulo `p`*, Acta Arith. (2005).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped BigOperators Pointwise

universe u

/-! ### Part A. Relative Petridis / Katz–Shen Large-Subset Plünnecke Lemma -/

private lemma pow_rescale_le {a a₀ b c c₀ d d₀ k L : ℕ} (hd : 0 < d)
    (ha : d * a ≤ d₀ * a₀) (hb : L * a₀ ^ k ≤ c₀ * b) (hc : d₀ ^ k * c₀ ≤ c * d ^ k) :
    L * a ^ k ≤ c * b := by
  have hmul : (L * a ^ k) * d ^ k ≤ (c * b) * d ^ k :=
    calc (L * a ^ k) * d ^ k = L * (d * a) ^ k := by rw [mul_pow]; ring
      _ ≤ L * (d₀ * a₀) ^ k := Nat.mul_le_mul_left L (Nat.pow_le_pow_left ha k)
      _ = d₀ ^ k * (L * a₀ ^ k) := by rw [mul_pow]; ring
      _ ≤ d₀ ^ k * (c₀ * b) := Nat.mul_le_mul_left _ hb
      _ = (d₀ ^ k * c₀) * b := by ring
      _ ≤ (c * d ^ k) * b := Nat.mul_le_mul_right b hc
      _ = (c * b) * d ^ k := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hd k)

private lemma exists_min_ratio {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f g : α → ℕ) (hg : ∀ x ∈ S, 0 < g x) :
    ∃ x ∈ S, ∀ y ∈ S, f x * g y ≤ f y * g x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x, hx, hxmin⟩ := ih hs fun z hz => hg z (Finset.mem_insert_of_mem hz)
      by_cases hcmp : f a * g x ≤ f x * g a
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hys
        · exact le_rfl
        · have hgx : 0 < g x := hg x (Finset.mem_insert_of_mem hx)
          have hxy := hxmin y hys
          have hmul : f a * g y * g x ≤ f y * g a * g x := by
            calc f a * g y * g x = (f a * g x) * g y := by ring
              _ ≤ (f x * g a) * g y := Nat.mul_le_mul_right (g y) hcmp
              _ = (f x * g y) * g a := by ring
              _ ≤ (f y * g x) * g a := Nat.mul_le_mul_right (g a) hxy
              _ = f y * g a * g x := by ring
          exact Nat.le_of_mul_le_mul_right hmul hgx
      · refine ⟨x, Finset.mem_insert_of_mem hx, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hys
        · omega
        · exact hxmin y hys
    · rw [Finset.not_nonempty_iff_eq_empty.1 hs]
      exact ⟨a, Finset.mem_singleton_self a, fun y hy => by
        rw [Finset.mem_singleton.1 hy]⟩

@[to_additive]
private lemma petridis_relative_mul {G : Type u} [CommMonoid G] [IsCancelMul G] [DecidableEq G]
    {X B M N : Finset G} (hmin : ∀ U, U ⊆ X → U.Nonempty → #(X * B) * #U ≤ #(U * B) * #X)
    (hMN : M * B ⊆ N) (C : Finset G) :
    #((X * B * C) \ N) * #X ≤ #(X * B) * #((X * C) \ M) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert c C hc ih =>
    let U : Finset G := X.filter fun x => x * c ∈ X * C ∨ x * c ∈ M
    have hUX : U ⊆ X := Finset.filter_subset _ X
    have hUB : U * B ⊆ X * B := Finset.mul_subset_mul_right hUX
    have hcard_rhs :
        #((X * insert c C) \ M) = #((X * C) \ M) + (#X - #U) := by
      have hunion :
          (X * insert c C) \ M = ((X * C) \ M) ∪ (X \ U).image (· * c) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_mul,
          Finset.mem_insert, U, Finset.mem_filter]
        constructor
        · rintro ⟨⟨x, hx, d, hdc | hd, rfl⟩, hyM⟩
          · rw [hdc] at hyM ⊢
            by_cases hxc : x * c ∈ X * C
            · exact Or.inl ⟨Finset.mem_mul.1 hxc, hyM⟩
            · refine Or.inr ⟨x, ⟨hx, fun h => ?_⟩, rfl⟩
              rcases h.right with h1 | h2
              · exact hxc (Finset.mem_mul.2 h1)
              · exact hyM h2
          · exact Or.inl ⟨⟨x, hx, d, hd, rfl⟩, hyM⟩
        · rintro (⟨⟨x, hx, d, hd, rfl⟩, hyM⟩ | ⟨x, ⟨hx, hnot⟩, rfl⟩)
          · exact ⟨⟨x, hx, d, Or.inr hd, rfl⟩, hyM⟩
          · refine ⟨⟨x, hx, c, Or.inl rfl, rfl⟩, fun hM => hnot ⟨hx, Or.inr hM⟩⟩
      have hdisj : Disjoint ((X * C) \ M) ((X \ U).image (· * c)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy2
        have hxX : x ∈ X := (Finset.mem_sdiff.1 hx).left
        have hxU : x ∉ U := (Finset.mem_sdiff.1 hx).right
        exact hxU (Finset.mem_filter.2 ⟨hxX, Or.inl (Finset.mem_sdiff.1 hy1).left⟩)
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (mul_left_injective c), Finset.card_sdiff_of_subset hUX]
    have hcard_lhs :
        #((X * B * insert c C) \ N) ≤ #((X * B * C) \ N) + (#(X * B) - #(U * B)) := by
      have hsub :
          (X * B * insert c C) \ N ⊆ ((X * B * C) \ N) ∪ ((X * B) \ (U * B)).image (· * c) := by
        intro z hz
        obtain ⟨hz1, hzN⟩ := Finset.mem_sdiff.1 hz
        obtain ⟨w, hw, d, hd, rfl⟩ := Finset.mem_mul.1 hz1
        rcases Finset.mem_insert.1 hd with hdc | hdC
        · rw [hdc] at hzN ⊢
          by_cases hwUB : w ∈ U * B
          · obtain ⟨u, hu, b, hb, rfl⟩ := Finset.mem_mul.1 hwUB
            rcases (Finset.mem_filter.1 hu).right with hucC | hucM
            · obtain ⟨x', hx', c', hc', hEq⟩ := Finset.mem_mul.1 hucC
              have hmem : u * b * c ∈ X * B * C := by
                have hrew : u * b * c = (x' * b) * c' := by
                  calc u * b * c = (u * c) * b := by ac_rfl
                    _ = (x' * c') * b := by rw [hEq]
                    _ = (x' * b) * c' := by ac_rfl
                rw [hrew]
                exact Finset.mul_mem_mul (Finset.mul_mem_mul hx' hb) hc'
              exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hmem, hzN⟩)
            · exfalso
              have hmemN : u * b * c ∈ N := by
                have hrew : u * b * c = (u * c) * b := by ac_rfl
                rw [hrew]
                exact hMN (Finset.mul_mem_mul hucM hb)
              exact hzN hmemN
          · exact Finset.mem_union_right _
              (Finset.mem_image.2 ⟨w, Finset.mem_sdiff.2 ⟨hw, hwUB⟩, rfl⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_sdiff.2 ⟨Finset.mul_mem_mul hw hdC, hzN⟩)
      calc #((X * B * insert c C) \ N)
          ≤ #(((X * B * C) \ N) ∪ ((X * B) \ (U * B)).image (· * c)) :=
            Finset.card_le_card hsub
        _ ≤ #((X * B * C) \ N) + #(((X * B) \ (U * B)).image (· * c)) :=
            Finset.card_union_le _ _
        _ = #((X * B * C) \ N) + (#(X * B) - #(U * B)) := by
            rw [Finset.card_image_of_injective _ (mul_left_injective c),
              Finset.card_sdiff_of_subset hUB]
    have hstep : (#(X * B) - #(U * B)) * #X ≤ #(X * B) * (#X - #U) := by
      have hratio : #(X * B) * #U ≤ #(U * B) * #X := by
        rcases U.eq_empty_or_nonempty with hU0 | hUne
        · simp [hU0]
        · exact hmin U hUX hUne
      rw [Nat.sub_mul, Nat.mul_sub]
      exact Nat.sub_le_sub_left hratio (#(X * B) * #X)
    rw [hcard_rhs, Nat.mul_add]
    calc #((X * B * insert c C) \ N) * #X
        ≤ (#((X * B * C) \ N) + (#(X * B) - #(U * B))) * #X :=
          Nat.mul_le_mul_right #X hcard_lhs
      _ = #((X * B * C) \ N) * #X + (#(X * B) - #(U * B)) * #X := Nat.add_mul _ _ _
      _ ≤ #(X * B) * #((X * C) \ M) + #(X * B) * (#X - #U) := Nat.add_le_add ih hstep

/-- **Relative Petridis / Katz–Shen large-subset two-summand Plünnecke lemma** in exact `ℕ`. -/
@[to_additive
/-- **Relative Petridis / Katz–Shen large-subset two-summand Plünnecke lemma** in exact `ℕ`. -/]
theorem petridis_katz_shen_subset_mul {G : Type u} [CommMonoid G] [IsCancelMul G] [DecidableEq G]
    (X B₁ B₂ : Finset G) (r s : ℕ) :
    ∃ X' : Finset G, X' ⊆ X ∧ (s - r) * #X ≤ s * #X' ∧
      r * #X * #(X' * B₁ * B₂) ≤ s * #(X * B₁) * #(X' * B₂) := by
  classical
  suffices hstrong : ∀ m : ℕ, ∀ S : Finset G, S ⊆ X → #(X \ S) = m →
      r * #X * #(S * B₁ * B₂) ≤ s * #(X * B₁) * #(S * B₂) →
      ∃ X' : Finset G, X' ⊆ X ∧ (s - r) * #X ≤ s * #X' ∧
        r * #X * #(X' * B₁ * B₂) ≤ s * #(X * B₁) * #(X' * B₂) from
    hstrong #X ∅ (Finset.empty_subset X) (by simp) (by simp)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSX hm hinv
    by_cases hdone : s * #(X \ S) ≤ r * #X
    · refine ⟨S, hSX, ?_, hinv⟩
      have hmul : s * #(X \ S) + s * #S = s * #X := by
        rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card hSX]
      rw [Nat.sub_mul]
      omega
    · have hgt : r * #X < s * #(X \ S) := Nat.lt_of_not_ge hdone
      have hXS_pos : 0 < #(X \ S) :=
        Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hgt)
      let 𝒮 : Finset (Finset G) := (X \ S).powerset.filter Finset.Nonempty
      have hXS_mem : X \ S ∈ 𝒮 :=
        Finset.mem_filter.2 ⟨Finset.mem_powerset_self (X \ S), Finset.card_pos.1 hXS_pos⟩
      obtain ⟨Z, hZ𝒮, hZmin⟩ := exists_min_ratio 𝒮 ⟨X \ S, hXS_mem⟩
        (fun U => #(U * B₁)) Finset.card
        fun U hU => (Finset.mem_filter.1 hU).right.card_pos
      have hZXS : Z ⊆ X \ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hZ𝒮).left
      have hZne : Z.Nonempty := (Finset.mem_filter.1 hZ𝒮).right
      have hZmin' : ∀ U, U ⊆ Z → U.Nonempty → #(Z * B₁) * #U ≤ #(U * B₁) * #Z :=
        fun U hUZ hUne => hZmin U
          (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hUZ.trans hZXS), hUne⟩)
      have hZratio : r * #X * #(Z * B₁) ≤ s * #(X * B₁) * #Z := by
        have h3 : #(Z * B₁) * #(X \ S) ≤ #(X * B₁) * #Z :=
          (hZmin (X \ S) hXS_mem).trans (Nat.mul_le_mul_right #Z
            (Finset.card_le_card (Finset.mul_subset_mul_right Finset.sdiff_subset)))
        have h4 : (r * #X * #(Z * B₁)) * #(X \ S) ≤ (s * #(X * B₁) * #Z) * #(X \ S) :=
          calc (r * #X * #(Z * B₁)) * #(X \ S)
              = r * #X * (#(Z * B₁) * #(X \ S)) := by ring
            _ ≤ (s * #(X \ S)) * (#(X * B₁) * #Z) := Nat.mul_le_mul hgt.le h3
            _ = (s * #(X * B₁) * #Z) * #(X \ S) := by ring
        exact Nat.le_of_mul_le_mul_right h4 hXS_pos
      have hMN : (S * B₂) * B₁ ⊆ S * B₁ * B₂ := by
        rw [mul_assoc, mul_comm B₂ B₁, ← mul_assoc]
      have hrel := petridis_relative_mul hZmin' hMN B₂
      have hstep :
          r * #X * #((Z * B₁ * B₂) \ (S * B₁ * B₂)) ≤
            s * #(X * B₁) * #((Z * B₂) \ (S * B₂)) := by
        have hmul : (r * #X * #((Z * B₁ * B₂) \ (S * B₁ * B₂))) * #Z ≤
            (s * #(X * B₁) * #((Z * B₂) \ (S * B₂))) * #Z :=
          calc (r * #X * #((Z * B₁ * B₂) \ (S * B₁ * B₂))) * #Z
              = r * #X * (#((Z * B₁ * B₂) \ (S * B₁ * B₂)) * #Z) := by ring
            _ ≤ r * #X * (#(Z * B₁) * #((Z * B₂) \ (S * B₂))) :=
                Nat.mul_le_mul_left _ hrel
            _ = (r * #X * #(Z * B₁)) * #((Z * B₂) \ (S * B₂)) := by ring
            _ ≤ (s * #(X * B₁) * #Z) * #((Z * B₂) \ (S * B₂)) :=
                Nat.mul_le_mul_right _ hZratio
            _ = (s * #(X * B₁) * #((Z * B₂) \ (S * B₂))) * #Z := by ring
        exact Nat.le_of_mul_le_mul_right hmul hZne.card_pos
      have hSZ_sub : S ∪ Z ⊆ X :=
        Finset.union_subset hSX (hZXS.trans Finset.sdiff_subset)
      have hcard_lt : #(X \ (S ∪ Z)) < m := hm ▸ Finset.card_lt_card
        ⟨Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left, fun hsub => by
          obtain ⟨z, hz⟩ := hZne
          exact (Finset.mem_sdiff.1 (hsub (hZXS hz))).right (Finset.mem_union_right S hz)⟩
      have hinv' :
          r * #X * #((S ∪ Z) * B₁ * B₂) ≤ s * #(X * B₁) * #((S ∪ Z) * B₂) := by
        rw [Finset.union_mul, Finset.union_mul, Finset.union_mul,
          Finset.union_comm (S * B₁ * B₂), ← Finset.card_sdiff_add_card,
          Finset.union_comm (S * B₂), ← Finset.card_sdiff_add_card, Nat.mul_add, Nat.mul_add]
        exact Nat.add_le_add hstep hinv
      exact ih #(X \ (S ∪ Z)) hcard_lt (S ∪ Z) hSZ_sub rfl hinv'

/-! ### Part B. Pure-`ℤ` Sárközy (2005) & Garaev (2008) All-Field Large-Set Pincer -/

/-- **Pure-`ℤ` multiplicative shift-orthogonality identity** over every finite field `F`: for any
zero-sum function `u : F → ℤ` and any `D : Finset F`, summing the squared shift sum
`(∑ d ∈ D, u (x - c * d)) ^ 2` over all nonzero dilates `c ∈ F \ {0}` and `x ∈ F` equals
`#D * (|F| - #D) * ∑ y, u y ^ 2`. -/
theorem sum_erase_zero_sq_sum_sub_mul_eq (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) (u : F → ℤ) (hu : ∑ x : F, u x = 0) :
    ∑ c ∈ Finset.univ.erase (0 : F), ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 =
      (#D : ℤ) * ((Fintype.card F - #D : ℕ) : ℤ) * ∑ y : F, u y ^ 2 := by
  let q : ℤ := Fintype.card F
  have hexp (c : F) (x : F) :
      (∑ d ∈ D, u (x - c * d)) ^ 2 = ∑ d₁ ∈ D, ∑ d₂ ∈ D, u (x - c * d₁) * u (x - c * d₂) := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d₁ _ => Finset.mul_sum _ _ _
  simp_rw [hexp]
  have hswap :
      ∑ c ∈ Finset.univ.erase (0 : F), ∑ x : F, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          u (x - c * d₁) * u (x - c * d₂) =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ y : F, u y * ∑ c ∈ Finset.univ.erase (0 : F),
          u (y + c * (d₁ - d₂)) := by
    calc ∑ c ∈ Finset.univ.erase (0 : F), ∑ x : F, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            u (x - c * d₁) * u (x - c * d₂)
        = ∑ c ∈ Finset.univ.erase (0 : F), ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ x : F,
            u (x - c * d₁) * u (x - c * d₂) :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ c ∈ Finset.univ.erase (0 : F), ∑ x : F,
            u (x - c * d₁) * u (x - c * d₂) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ c ∈ Finset.univ.erase (0 : F), ∑ y : F,
            u y * u (y + c * (d₁ - d₂)) :=
          Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ =>
            Finset.sum_congr rfl fun c _ => by
              rw [← Equiv.sum_comp (Equiv.addRight (c * d₁))
                (fun x : F => u (x - c * d₁) * u (x - c * d₂))]
              refine Finset.sum_congr rfl fun y _ => ?_
              change u ((y + c * d₁) - c * d₁) * u ((y + c * d₁) - c * d₂) = _
              rw [add_sub_cancel_right, show y + c * d₁ - c * d₂ = y + c * (d₁ - d₂) by ring]
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ y : F, u y * ∑ c ∈ Finset.univ.erase (0 : F),
            u (y + c * (d₁ - d₂)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  have hinner (d₁ d₂ : F) :
      ∑ y : F, u y * ∑ c ∈ Finset.univ.erase (0 : F), u (y + c * (d₁ - d₂)) =
        (if d₁ = d₂ then q - 1 else -1) * ∑ y : F, u y ^ 2 := by
    by_cases hd : d₁ = d₂
    · subst hd
      simp only [sub_self, mul_zero, add_zero, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      dsimp only [q]
      ring
    · simp only [hd, ↓reduceIte, neg_one_mul, ← Finset.sum_neg_distrib]
      have hdiff : d₁ - d₂ ≠ 0 := sub_ne_zero.2 hd
      refine Finset.sum_congr rfl fun y _ => ?_
      let e : F ≃ F := (Equiv.mulRight₀ (d₁ - d₂) hdiff).trans (Equiv.addLeft y)
      have hsum_c : ∑ c ∈ Finset.univ.erase (0 : F), u (y + c * (d₁ - d₂)) = -u y := by
        have htot : ∑ c : F, u (e c) = 0 := (Equiv.sum_comp e u).trans hu
        have hadd :=
          Finset.add_sum_erase Finset.univ (fun c : F => u (e c)) (Finset.mem_univ (0 : F))
        have he0 : e 0 = y := by simp [e]
        rw [htot, he0] at hadd
        change u y + ∑ c ∈ Finset.univ.erase (0 : F), u (y + c * (d₁ - d₂)) = 0 at hadd
        linarith
      rw [hsum_c]
      ring
  simp_rw [hinner, ← Finset.sum_mul]
  congr 1
  have hrow (d₁ : F) (hd₁ : d₁ ∈ D) :
      ∑ d₂ ∈ D, (if d₁ = d₂ then q - 1 else (-1 : ℤ)) = q - (#D : ℤ) := by
    have hpt (d₂ : F) : (if d₁ = d₂ then q - 1 else (-1 : ℤ)) =
        (if d₁ = d₂ then q else 0) - 1 := by
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq D d₁ (fun _ => q),
      ite_eq_left hd₁, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_sub (Finset.card_le_univ D)]

private lemma sum_balanced_indicator {F : Type u} [Fintype F] [DecidableEq F] (S : Finset F) :
    (∑ x : F, (if x ∈ S then (Fintype.card F : ℤ) - #S else -(#S : ℤ))) = 0 ∧
      (∑ x : F, (if x ∈ S then (Fintype.card F : ℤ) - #S else -(#S : ℤ)) ^ 2) =
        (Fintype.card F : ℤ) * (#S : ℤ) * ((Fintype.card F - #S : ℕ) : ℤ) := by
  have hc1 : #(Finset.univ.filter fun x : F => x ∈ S) = #S := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hc2 : #(Finset.univ.filter fun x : F => x ∉ S) = Fintype.card F - #S := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
      (p := fun x => x ∈ S)
    rw [hc1, Finset.card_univ] at hpart
    omega
  constructor
  · have hsplit (x : F) : (if x ∈ S then (Fintype.card F : ℤ) - (#S : ℤ) else -(#S : ℤ)) =
        (if x ∈ S then (Fintype.card F : ℤ) else 0) - (#S : ℤ) := by
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · have hsplit (x : F) : (if x ∈ S then (Fintype.card F : ℤ) - (#S : ℤ) else -(#S : ℤ)) ^ 2 =
        if x ∈ S then ((Fintype.card F : ℤ) - (#S : ℤ)) ^ 2 else (#S : ℤ) ^ 2 := by
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    rw [hc1, hc2, Nat.cast_sub (Finset.card_le_univ S)]
    ring

private lemma sarkozy_zero_sum_operator_sq_le (F : Type u) [Field F] [Fintype F]
    (A C D : Finset F) (hC0 : (0 : F) ∉ C) (u : F → ℤ) (hu : ∑ x : F, u x = 0) :
    ((Fintype.card F : ℤ) * ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, u (a - c * d)) ^ 2 ≤
      ((Fintype.card F : ℤ) * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ)) *
        ((#C : ℤ) * (#D : ℤ) * ((Fintype.card F - #D : ℕ) : ℤ) * ∑ x : F, u x ^ 2) := by
  classical
  let q : ℤ := Fintype.card F
  let φ : F → ℤ := fun x => if x ∈ A then q - (#A : ℤ) else -(#A : ℤ)
  let ψ : F → ℤ := fun x => ∑ c ∈ C, ∑ d ∈ D, u (x - c * d)
  have hL : ∑ x : F, φ x * ψ x = q * ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, u (a - c * d) := by
    have hsplit : ∀ x : F, φ x * ψ x =
        (if x ∈ A then q * ψ x else 0) - (#A : ℤ) * ψ x := fun x => by
      dsimp only [φ]
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum]
    have hzero : ∑ x : F, ψ x = 0 := by
      simp only [ψ]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d _ => (Equiv.sum_comp (Equiv.subRight (c * d)) u).trans hu
    rw [hzero, mul_zero, sub_zero]
  have hφ_sq : ∑ x : F, φ x ^ 2 = q * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ) :=
    (sum_balanced_indicator A).right
  have hψ_cs :
      ∑ x : F, ψ x ^ 2 ≤
        (#C : ℤ) * ∑ c ∈ Finset.univ.erase (0 : F), ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 := by
    have hx_cs (x : F) :
        ψ x ^ 2 ≤ (#C : ℤ) * ∑ c ∈ C, (∑ d ∈ D, u (x - c * d)) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℤ))
        (fun c => ∑ d ∈ D, u (x - c * d))
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ψ] using h
    calc ∑ x : F, ψ x ^ 2
        ≤ ∑ x : F, (#C : ℤ) * ∑ c ∈ C, (∑ d ∈ D, u (x - c * d)) ^ 2 :=
          Finset.sum_le_sum fun x _ => hx_cs x
      _ = (#C : ℤ) * ∑ c ∈ C, ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (#C : ℤ) * ∑ c ∈ Finset.univ.erase (0 : F), ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun c hc => Finset.mem_erase.2 ⟨fun h0 => hC0 (h0 ▸ hc), Finset.mem_univ c⟩)
            fun c _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE_eq := sum_erase_zero_sq_sum_sub_mul_eq F D u hu
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ φ ψ
  rw [hL, hφ_sq] at hcs
  have hφ_nn : 0 ≤ q * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ) := by positivity
  calc (q * ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, u (a - c * d)) ^ 2
      ≤ (q * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ)) * ∑ x : F, ψ x ^ 2 := hcs
    _ ≤ (q * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ)) *
          ((#C : ℤ) * (#D : ℤ) * ((Fintype.card F - #D : ℕ) : ℤ) * ∑ y : F, u y ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hφ_nn
        rw [hE_eq] at hψ_cs
        simpa only [mul_assoc] using hψ_cs

/-- **Pure-`ℤ` Sárközy `a + b = c * d` discrepancy inequality** over every finite field `F`. -/
theorem sarkozy_card_add_eq_mul_sq_le (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A B C D : Finset F) (hC0 : (0 : F) ∉ C) :
    (((Fintype.card F *
        ∑ ab ∈ A ×ˢ B, #{cd ∈ C ×ˢ D | ab.fst + ab.snd = cd.fst * cd.snd} : ℕ) : ℤ) -
      (#A * #B * #C * #D : ℤ)) ^ 2 ≤
      ((#A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) *
        #C * #D * (Fintype.card F - #D) : ℕ) : ℤ) := by
  let q : ℤ := Fintype.card F
  let u : F → ℤ := fun y => if y ∈ -B then q - (#(-B) : ℤ) else -(#(-B) : ℤ)
  have hu_sum : ∑ y : F, u y = 0 := (sum_balanced_indicator (-B)).left
  have hu_sq : ∑ y : F, u y ^ 2 = q * (#B : ℤ) * ((Fintype.card F - #B : ℕ) : ℤ) :=
    ((sum_balanced_indicator (-B)).right).trans (by rw [Finset.card_neg])
  let N : ℕ := ∑ ab ∈ A ×ˢ B, #{cd ∈ C ×ˢ D | ab.fst + ab.snd = cd.fst * cd.snd}
  have hN_eq :
      ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, (if a - c * d ∈ -B then (1 : ℤ) else 0) = (N : ℤ) := by
    have h1 (a c d : F) :
        (if a - c * d ∈ -B then (1 : ℤ) else 0) =
          ∑ b ∈ B, if a + b = c * d then (1 : ℤ) else 0 := by
      have hiff (b : F) : (a + b = c * d) ↔ (b = -(a - c * d)) :=
        ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
      simp_rw [hiff, Finset.sum_ite_eq' B (-(a - c * d)) (fun _ => (1 : ℤ))]
      simp
    calc ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, (if a - c * d ∈ -B then (1 : ℤ) else 0)
        = ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, ∑ b ∈ B, if a + b = c * d then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun d _ => h1 a c d
      _ = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, if a + b = c * d then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun a _ => by
            rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
      _ = ∑ ab ∈ A ×ˢ B, ∑ cd ∈ C ×ˢ D,
            if ab.fst + ab.snd = cd.fst * cd.snd then (1 : ℤ) else 0 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          exact (Finset.sum_product (s := C) (t := D)
            (f := fun cd : F × F => if a + b = cd.fst * cd.snd then (1 : ℤ) else 0)).symm
      _ = (N : ℤ) := by simp only [N, Nat.cast_sum, Finset.sum_boole]
  have hsum_u :
      ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, u (a - c * d) = q * (N : ℤ) - (#A * #B * #C * #D : ℤ) := by
    have hpt (a c d : F) :
        u (a - c * d) = q * (if a - c * d ∈ -B then (1 : ℤ) else 0) - (#B : ℤ) := by
      dsimp only [u]
      rw [Finset.card_neg]
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hN_eq]
    ring
  have hop := sarkozy_zero_sum_operator_sq_le F A C D hC0 u hu_sum
  rw [hsum_u, hu_sq] at hop
  have hq2_pos : (0 : ℤ) < q ^ 2 := pow_pos (Int.natCast_pos.2 Fintype.card_pos) 2
  have hmul :
      q ^ 2 * (((Fintype.card F * N : ℕ) : ℤ) - (#A * #B * #C * #D : ℤ)) ^ 2 ≤
        q ^ 2 * ((#A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) *
          #C * #D * (Fintype.card F - #D) : ℕ) : ℤ) :=
    calc q ^ 2 * (((Fintype.card F * N : ℕ) : ℤ) - (#A * #B * #C * #D : ℤ)) ^ 2
        = (q * (q * (N : ℤ) - (#A * #B * #C * #D : ℤ))) ^ 2 := by
          simp only [q, Nat.cast_mul]
          ring
      _ ≤ (q * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ)) *
            ((#C : ℤ) * (#D : ℤ) * ((Fintype.card F - #D : ℕ) : ℤ) *
              (q * (#B : ℤ) * ((Fintype.card F - #B : ℕ) : ℤ))) := hop
      _ = q ^ 2 * ((#A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) *
            #C * #D * (Fintype.card F - #D) : ℕ) : ℤ) := by
          simp only [Nat.cast_mul]
          ring
  exact le_of_mul_le_mul_left hmul hq2_pos

private lemma sarkozy_zero_free_bound (F : Type u) [Field F] [Fintype F]
    {A B C D : Finset F} (hC0 : (0 : F) ∉ C)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, a + b ≠ c * d) :
    #A * #B * #C * #D ≤ (Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D) := by
  classical
  rcases Nat.eq_zero_or_pos (#A * #B * #C * #D) with hzero | hpos
  · exact hzero.symm ▸ Nat.zero_le _
  have hN0 : ∑ ab ∈ A ×ˢ B, #{cd ∈ C ×ˢ D | ab.fst + ab.snd = cd.fst * cd.snd} = 0 := by
    refine Finset.sum_eq_zero fun ab hab => Finset.card_eq_zero.2 ?_
    ext cd
    simp only [Finset.mem_filter, Finset.mem_product, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨hc, hd⟩ heq
    exact hno ab.fst (Finset.mem_product.1 hab).left ab.snd (Finset.mem_product.1 hab).right
      cd.fst hc cd.snd hd heq
  have hsq := sarkozy_card_add_eq_mul_sq_le F A B C D hC0
  rw [hN0, mul_zero, Nat.cast_zero, zero_sub, neg_sq] at hsq
  have hnat :
      (#A * #B * #C * #D) ^ 2 ≤
        #A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) * #C * #D *
          (Fintype.card F - #D) := by
    exact_mod_cast hsq
  have hmul :
      (#A * #B * #C * #D) * (#A * #B * #C * #D) ≤
        ((Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D)) *
          (#A * #B * #C * #D) :=
    calc (#A * #B * #C * #D) * (#A * #B * #C * #D)
        = (#A * #B * #C * #D) ^ 2 := (sq _).symm
      _ ≤ #A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) * #C * #D *
            (Fintype.card F - #D) := hnat
      _ = ((Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D)) *
            (#A * #B * #C * #D) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- **Sharpened all-field Sárközy solvability of `a + b = c * d`** down to `q ^ 3 ≤ ∏ #`. -/
theorem sarkozy_exists_add_eq_mul (F : Type u) [Field F] [Fintype F]
    {A B C D : Finset F} (hcard : Fintype.card F ^ 3 ≤ #A * #B * #C * #D) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, a + b = c * d := by
  classical
  by_contra hno
  push Not at hno
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq3_pos : 0 < Fintype.card F ^ 3 := pow_pos Fintype.card_pos 3
  have hprod_pos : 0 < #A * #B * #C * #D := hq3_pos.trans_le hcard
  have hABC_pos : 0 < #A * #B * #C := Nat.pos_of_mul_pos_right hprod_pos
  have hAB_pos : 0 < #A * #B := Nat.pos_of_mul_pos_right hABC_pos
  have hA_pos : 0 < #A := Nat.pos_of_mul_pos_right hAB_pos
  have hB_pos : 0 < #B := Nat.pos_of_mul_pos_left hAB_pos
  have hC_pos : 0 < #C := Nat.pos_of_mul_pos_left hABC_pos
  have hD_pos : 0 < #D := Nat.pos_of_mul_pos_left hprod_pos
  have hA_le : #A ≤ Fintype.card F := Finset.card_le_univ A
  have hB_le : #B ≤ Fintype.card F := Finset.card_le_univ B
  have hD_le : #D ≤ Fintype.card F := Finset.card_le_univ D
  have hzero_free : ∀ {C₁ D₁ : Finset F}, (0 : F) ∉ C₁ →
      (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C₁, ∀ d ∈ D₁, a + b ≠ c * d) →
      Fintype.card F ^ 3 ≤ #A * #B * #C₁ * #D₁ → False := by
    intro C₁ D₁ hC₁0 hno₁ hcard₁
    have hle := sarkozy_zero_free_bound F hC₁0 hno₁
    have h1 : Fintype.card F - #A < Fintype.card F := by omega
    have h2 : Fintype.card F - #B ≤ Fintype.card F := Nat.sub_le _ _
    have h3 : Fintype.card F - #D₁ ≤ Fintype.card F := Nat.sub_le _ _
    have hlt : (Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D₁) <
        Fintype.card F ^ 3 :=
      calc (Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D₁)
          ≤ (Fintype.card F - #A) * Fintype.card F * Fintype.card F := by gcongr
        _ < Fintype.card F * Fintype.card F * Fintype.card F :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 Fintype.card_pos)
              Fintype.card_pos
        _ = Fintype.card F ^ 3 := by ring
    omega
  by_cases hC0 : (0 : F) ∉ C
  · exact hzero_free hC0 hno hcard
  · push Not at hC0
    by_cases hD0 : (0 : F) ∉ D
    · exact hzero_free hD0
        (fun a ha b hb d hd c hc => by
          rw [mul_comm]
          exact hno a ha b hb c hc d hd)
        (by simpa [mul_assoc, mul_comm, mul_left_comm] using hcard)
    · push Not at hD0
      have hdisj : Disjoint A (-B) := Finset.disjoint_left.2 fun a ha hneg => by
        obtain ⟨b, hb, hba⟩ := Finset.mem_neg.1 hneg
        exact hno a ha b hb 0 hC0 0 hD0 (by rw [← hba, neg_add_cancel, mul_zero])
      have hAB_le : #A + #B ≤ Fintype.card F := by
        have h := Finset.card_le_univ (A ∪ -B)
        rwa [Finset.card_union_of_disjoint hdisj, Finset.card_neg] at h
      let C' := C.erase 0
      have hC'_card : #C' = #C - 1 := Finset.card_erase_of_mem hC0
      rcases C'.eq_empty_or_nonempty with hC'0 | hC'ne
      · have hC1 : #C = 1 := by
          have : #C' = 0 := Finset.card_eq_zero.2 hC'0
          omega
        rw [hC1, mul_one] at hcard
        have h4 : 4 * (#A * #B) ≤ (#A + #B) ^ 2 := by
          zify
          nlinarith only [sq_nonneg ((#A : ℤ) - #B)]
        have h4q3 : 4 * (#A * #B * #D) ≤ Fintype.card F ^ 3 :=
          calc 4 * (#A * #B * #D) = (4 * (#A * #B)) * #D := by ring
            _ ≤ Fintype.card F ^ 2 * Fintype.card F :=
                Nat.mul_le_mul (h4.trans (Nat.pow_le_pow_left hAB_le 2)) hD_le
            _ = Fintype.card F ^ 3 := by ring
        omega
      · have hle := sarkozy_zero_free_bound F (Finset.notMem_erase 0 C)
          (fun a ha b hb c hc d hd => hno a ha b hb c (Finset.mem_of_mem_erase hc) d hd)
        rw [hC'_card] at hle
        have hident :
            ((Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D) +
              #A * #B * #D : ℕ) < Fintype.card F ^ 3 := by
          zify [hA_le, hB_le, hD_le]
          have hqZ : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq2
          have hAZ : (1 : ℤ) ≤ #A := by exact_mod_cast hA_pos
          have hBZ : (1 : ℤ) ≤ #B := by exact_mod_cast hB_pos
          have hDZ : (1 : ℤ) ≤ #D := by exact_mod_cast hD_pos
          have hABZ : (#A : ℤ) + #B ≤ Fintype.card F := by exact_mod_cast hAB_le
          have h1 : (0 : ℤ) ≤ (Fintype.card F : ℤ) * (#D : ℤ) *
              ((Fintype.card F : ℤ) - #A - #B) :=
            mul_nonneg (mul_nonneg (by linarith only [hqZ]) (by linarith only [hDZ]))
              (by linarith only [hABZ])
          have h2 : (0 : ℤ) < (Fintype.card F : ℤ) *
              ((Fintype.card F : ℤ) * #A + #B * ((Fintype.card F : ℤ) - #A)) :=
            mul_pos (by linarith only [hqZ]) (by nlinarith only [hqZ, hAZ, hBZ, hABZ])
          have hring : ((Fintype.card F : ℤ) - #A) * ((Fintype.card F : ℤ) - #B) *
              ((Fintype.card F : ℤ) - #D) + (#A : ℤ) * #B * #D =
              (Fintype.card F : ℤ) ^ 3 -
                (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) * #A +
                  #B * ((Fintype.card F : ℤ) - #A)) -
                (Fintype.card F : ℤ) * #D * ((Fintype.card F : ℤ) - #A - #B) := by ring
          linarith only [hring, h1, h2]
        have hsplit : #A * #B * #C * #D = #A * #B * (#C - 1) * #D + #A * #B * #D := by
          calc #A * #B * #C * #D = #A * #B * ((#C - 1) + 1) * #D := by
                rw [Nat.sub_add_cancel hC_pos]
            _ = #A * #B * (#C - 1) * #D + #A * #B * #D := by ring
        omega

private lemma card_nonzero_squares (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) :
    let H : Finset F := Finset.univ.filter fun x : F => x ≠ 0 ∧ IsSquare x
    2 * #H = Fintype.card F - 1 := by
  classical
  intro H
  have hsum := quadraticChar_sum_zero (F := F) hchar
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), MulChar.map_zero, zero_add] at hsum
  have hpt (a : F) (ha : a ∈ Finset.univ.erase (0 : F)) :
      quadraticChar F a = (if a ∈ H then (2 : ℤ) else 0) - 1 := by
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    by_cases hsq : IsSquare a
    · simp [H, ha0, hsq, (quadraticChar_one_iff_isSquare ha0).2 hsq]
    · simp [H, ha0, hsq, quadraticChar_neg_one_iff_not_isSquare.2 hsq]
  have hinter : Finset.univ.erase (0 : F) ∩ H = H := Finset.inter_eq_right.2 fun x hx =>
    Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hx).right.left, Finset.mem_univ x⟩
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_ite_mem, hinter,
    Finset.sum_const, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
  omega

/-- **Sharpness of Sárközy's `q ^ 3` threshold** over every odd-characteristic finite field `F`. -/
theorem sarkozy_exists_no_add_eq_mul (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) :
    ∃ A B C D : Finset F,
      8 * (#A * #B * #C * #D) = (Fintype.card F - 1) ^ 2 * (Fintype.card F + 1) ∧
      ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, a + b ≠ c * d := by
  classical
  let H : Finset F := Finset.univ.filter fun x : F => x ≠ 0 ∧ IsSquare x
  have hH : 2 * #H = Fintype.card F - 1 := card_nonzero_squares F hchar
  let B : Finset F := Finset.univ \ H
  have hB : 2 * #B = Fintype.card F + 1 := by
    have hsub : H ⊆ Finset.univ := Finset.subset_univ H
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ] at hcard
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    change 2 * #(Finset.univ \ H) = Fintype.card F + 1
    omega
  refine ⟨{0}, B, H, H, ?_, ?_⟩
  · calc 8 * (#({0} : Finset F) * #B * #H * #H)
        = (2 * #H) ^ 2 * (2 * #B) := by rw [Finset.card_singleton]; ring
      _ = (Fintype.card F - 1) ^ 2 * (Fintype.card F + 1) := by rw [hH, hB]
  · intro a ha b hb c hc d hd heq
    rw [Finset.mem_singleton.1 ha, zero_add] at heq
    have hc' := (Finset.mem_filter.1 hc).right
    have hd' := (Finset.mem_filter.1 hd).right
    have hbH : b ∈ H := Finset.mem_filter.2
      ⟨Finset.mem_univ b, heq ▸ mul_ne_zero hc'.left hd'.left, heq ▸ hc'.right.mul hd'.right⟩
    exact (Finset.mem_sdiff.1 hb).right hbH

/-- **Sum-product expansion past `|F| / 2` and two-fold full-field covering** from
`|F| ^ 2 ≤ #A * #B * #C`. -/
theorem card_add_mul_gt_half_and_two_eq_univ (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {A B C : Finset F} (hcard : Fintype.card F ^ 2 ≤ #A * #B * #C) :
    Fintype.card F < 2 * #(A + B * C) ∧
      (A + B * C) + (A + B * C) = univ ∧ (A + B * C) - (A + B * C) = univ := by
  let S : Finset F := A + B * C
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hA_le : #A ≤ Fintype.card F := Finset.card_le_univ A
  have hC_le : #C ≤ Fintype.card F := Finset.card_le_univ C
  have hprod_pos : 0 < #A * #B * #C := (pow_pos hq_pos 2).trans_le hcard
  have hAB_pos : 0 < #A * #B := Nat.pos_of_mul_pos_right hprod_pos
  have hA_pos : 0 < #A := Nat.pos_of_mul_pos_right hAB_pos
  have hB_pos : 0 < #B := Nat.pos_of_mul_pos_left hAB_pos
  have hC_pos : 0 < #C := Nat.pos_of_mul_pos_left hprod_pos
  have hS_gt : Fintype.card F < 2 * #S := by
    rcases hA_le.eq_or_lt with hAq | hA_lt
    · have hAuniv : A = univ := Finset.eq_univ_of_card A hAq
      obtain ⟨b, hb⟩ := Finset.card_pos.1 hB_pos
      obtain ⟨c, hc⟩ := Finset.card_pos.1 hC_pos
      have hSuniv : S = univ := Finset.eq_univ_iff_forall.2 fun x => by
        simpa [S, hAuniv] using Finset.add_mem_add (Finset.mem_univ (x - b * c))
          (Finset.mul_mem_mul hb hc)
      rw [hSuniv, Finset.card_univ]
      omega
    · have hB_ge2 : 2 ≤ #B := by
        by_contra hlt
        have hB1 : #B ≤ 1 := by omega
        have hmul : #A * #B * #C < Fintype.card F ^ 2 := by
          have : #A * #B * #C ≤ #A * 1 * Fintype.card F :=
            Nat.mul_le_mul (Nat.mul_le_mul_left #A hB1) hC_le
          rw [mul_one] at this
          exact this.trans_lt
            (sq (Fintype.card F) ▸ Nat.mul_lt_mul_of_pos_right hA_lt Fintype.card_pos)
        omega
      let B₀ : Finset F := B.erase 0
      have hB₀_ge : #B - 1 ≤ #B₀ := Finset.pred_card_le_card_erase
      have hB₀_pos : 0 < #B₀ := by omega
      rcases hC_le.eq_or_lt with hCq | hC_lt
      · have hCuniv : C = univ := Finset.eq_univ_of_card C hCq
        obtain ⟨a, ha⟩ := Finset.card_pos.1 hA_pos
        obtain ⟨b, hb₀⟩ := Finset.card_pos.1 hB₀_pos
        have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb₀
        have hSuniv : S = univ := Finset.eq_univ_iff_forall.2 fun x => by
          have hx : a + b * (b⁻¹ * (x - a)) = x := by
            rw [← mul_assoc, mul_inv_cancel₀ hb0, one_mul, add_sub_cancel]
          exact hx ▸ Finset.add_mem_add ha
            (Finset.mul_mem_mul (Finset.mem_of_mem_erase hb₀) (hCuniv ▸ Finset.mem_univ _))
        rw [hSuniv, Finset.card_univ]
        omega
      · by_contra hle
        have hle' : 2 * #S ≤ Fintype.card F := Nat.le_of_not_gt hle
        have hS_pos : 0 < #S :=
          ((Finset.card_pos.1 hA_pos).add
            ((Finset.card_pos.1 hB_pos).mul (Finset.card_pos.1 hC_pos))).card_pos
        let T : Finset F := -(Finset.univ \ S)
        have hT_card : #T = Fintype.card F - #S := by
          rw [Finset.card_neg, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
        have hno : ∀ a ∈ A, ∀ t ∈ T, ∀ b ∈ B₀, ∀ d ∈ -C, a + t ≠ b * d := by
          intro a ha t ht b hb d hd heq
          obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 ht
          obtain ⟨c, hc, rfl⟩ := Finset.mem_neg.1 hd
          have hy_eq : y = a + b * c := by linear_combination -heq
          exact (Finset.mem_sdiff.1 hy).right
            (hy_eq ▸ Finset.add_mem_add ha (Finset.mul_mem_mul (Finset.mem_of_mem_erase hb) hc))
        have hbound := sarkozy_zero_free_bound F (Finset.notMem_erase 0 B) hno
        rw [hT_card, Finset.card_neg, Nat.sub_sub_self (Finset.card_le_univ S)] at hbound
        have hS_le_diff : #S ≤ Fintype.card F - #S := by omega
        have hmul : #S * (#A * #B₀ * #C) ≤
            #S * ((Fintype.card F - #A) * (Fintype.card F - #C)) :=
          calc #S * (#A * #B₀ * #C)
              ≤ (Fintype.card F - #S) * (#A * #B₀ * #C) := Nat.mul_le_mul_right _ hS_le_diff
            _ = #A * (Fintype.card F - #S) * #B₀ * #C := by ring
            _ ≤ (Fintype.card F - #A) * #S * (Fintype.card F - #C) := hbound
            _ = #S * ((Fintype.card F - #A) * (Fintype.card F - #C)) := by ring
        have hABC₀ : #A * #B₀ * #C ≤ (Fintype.card F - #A) * (Fintype.card F - #C) :=
          Nat.le_of_mul_le_mul_left hmul hS_pos
        have h1 : #A * #B * #C ≤ #A * #B₀ * #C + #A * #C :=
          calc #A * #B * #C ≤ #A * (#B₀ + 1) * #C :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
            _ = #A * #B₀ * #C + #A * #C := by ring
        have h2 : ((Fintype.card F - #A) * (Fintype.card F - #C) + #A * #C : ℕ) <
            Fintype.card F ^ 2 := by
          zify [hA_le, hC_le]
          have hA1 : (1 : ℤ) ≤ #A := by exact_mod_cast hA_pos
          have hC1 : (1 : ℤ) ≤ #C := by exact_mod_cast hC_pos
          have hAq' : (#A : ℤ) < Fintype.card F := by exact_mod_cast hA_lt
          have hCq' : (#C : ℤ) < Fintype.card F := by exact_mod_cast hC_lt
          nlinarith only [hA1, hC1, hAq', hCq']
        omega
  have hhit (f : F → F) (hf : Function.Injective f) : ∃ x ∈ S, ∃ y ∈ S, f y = x := by
    have hnd : ¬ Disjoint S (S.image f) := fun hd => by
      have hle := Finset.card_le_univ (S ∪ S.image f)
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective S hf] at hle
      omega
    obtain ⟨x, hxS, hxImg⟩ := Finset.not_disjoint_iff.1 hnd
    obtain ⟨y, hyS, hyx⟩ := Finset.mem_image.1 hxImg
    exact ⟨x, hxS, y, hyS, hyx⟩
  refine ⟨hS_gt, Finset.eq_univ_iff_forall.2 fun z => ?_, Finset.eq_univ_iff_forall.2 fun z => ?_⟩
  · obtain ⟨x, hxS, y, hyS, hyx⟩ := hhit (z - ·) sub_right_injective
    exact (show x + y = z by linear_combination -hyx) ▸ Finset.add_mem_add hxS hyS
  · obtain ⟨x, hxS, y, hyS, hyx⟩ := hhit (· + z) (add_left_injective z)
    exact (show x - y = z by linear_combination -hyx) ▸ Finset.sub_mem_sub hxS hyS

/-- **Quadratic-residue obstruction** over every finite field `F` with `|F| % 4 = 3`. -/
theorem exists_card_eq_half_not_zero_mem_add_mul (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hmod : Fintype.card F % 4 = 3) :
    ∃ H : Finset F, 2 * #H = Fintype.card F - 1 ∧ (0 : F) ∉ H + H * H := by
  classical
  have hchar : ringChar F ≠ 2 := fun h2 => by
    have := FiniteField.even_card_of_char_two h2
    omega
  let H : Finset F := Finset.univ.filter fun x : F => x ≠ 0 ∧ IsSquare x
  refine ⟨H, card_nonzero_squares F hchar, fun h0 => ?_⟩
  obtain ⟨h₁, hh₁, w, hw, hsum⟩ := Finset.mem_add.1 h0
  obtain ⟨h₂, hh₂, h₃, hh₃, rfl⟩ := Finset.mem_mul.1 hw
  have h1' := (Finset.mem_filter.1 hh₁).right
  have h2' := (Finset.mem_filter.1 hh₂).right
  have h3' := (Finset.mem_filter.1 hh₃).right
  have hneg1_sq : IsSquare (-1 : F) := by
    have hEq : (-1 : F) = h₂ * h₃ * h₁⁻¹ := by
      have h1 : h₂ * h₃ = -h₁ := by linear_combination hsum
      rw [h1, neg_mul, mul_inv_cancel₀ h1'.left]
    rw [hEq]
    exact (h2'.right.mul h3'.right).mul h1'.right.inv
  exact FiniteField.isSquare_neg_one_iff.1 hneg1_sq hmod

/-- **Garaev's exact zero-slack large-set sum–product inequality** over every finite field `F`. -/
theorem garaev_sum_product_exact (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (h0 : (0 : F) ∉ A) (hle : #(A + A) * #(A * A) ≤ Fintype.card F * #A) :
    #A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2 ≤
      (Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
        #(A * A) * (Fintype.card F - #(A * A)) := by
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq, Nat.sub_self]
    simp
  have hA_pos : 0 < #A := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, mul_zero] at hlt
    exact Nat.not_lt_zero _ hlt
  have hC0 : (0 : F) ∉ A⁻¹ := fun h => by
    obtain ⟨a, ha, ha0⟩ := Finset.mem_inv.1 h
    exact h0 ((inv_eq_zero.1 ha0) ▸ ha)
  let N : ℕ :=
    ∑ ab ∈ (A + A) ×ˢ (-A), #{cd ∈ A⁻¹ ×ˢ (A * A) | ab.fst + ab.snd = cd.fst * cd.snd}
  have hN_ge : #A ^ 3 ≤ N := by
    let S : Finset ((F × F) × (F × F)) :=
      (((A + A) ×ˢ (-A)) ×ˢ (A⁻¹ ×ˢ (A * A))).filter fun p =>
        p.fst.fst + p.fst.snd = p.snd.fst * p.snd.snd
    have hS_eq : #S = N := by
      dsimp only [S, N]
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun ab _ => (Finset.card_filter _ _).symm
    rw [← hS_eq, show #A ^ 3 = #(A ×ˢ (A ×ˢ A)) by
      rw [Finset.card_product, Finset.card_product]; ring]
    refine Finset.card_le_card_of_injOn
      (fun t : F × (F × F) => ((t.fst + t.snd.fst, -t.fst), (t.snd.snd⁻¹, t.snd.snd * t.snd.fst)))
      ?_ ?_
    · intro t ht
      rcases Finset.mem_product.1 ht with ⟨ha₁, ht2⟩
      rcases Finset.mem_product.1 ht2 with ⟨ha₂, hc⟩
      have hc0 : t.snd.snd ≠ 0 := fun h => h0 (h ▸ hc)
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_product.2 ⟨Finset.add_mem_add ha₁ ha₂, Finset.neg_mem_neg ha₁⟩,
         Finset.mem_product.2 ⟨Finset.inv_mem_inv hc, Finset.mul_mem_mul hc ha₂⟩⟩, ?_⟩
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      ring
    · intro t₁ _ t₂ _ heq
      have h1 : t₁.fst = t₂.fst := neg_injective (congrArg (fun p => p.fst.snd) heq)
      have h2 : t₁.snd.fst = t₂.snd.fst := by
        have hsum := congrArg (fun p => p.fst.fst) heq
        dsimp only at hsum
        rw [h1] at hsum
        exact add_left_cancel hsum
      have h3 : t₁.snd.snd = t₂.snd.snd := inv_injective (congrArg (fun p => p.snd.fst) heq)
      exact Prod.ext h1 (Prod.ext h2 h3)
  have hsq := sarkozy_card_add_eq_mul_sq_le F (A + A) (-A) A⁻¹ (A * A) hC0
  rw [Finset.card_neg, Finset.card_inv] at hsq
  have hdiff_le :
      ((#A : ℤ) ^ 2 * ((Fintype.card F * #A - #(A + A) * #(A * A) : ℕ) : ℤ)) ≤
        ((Fintype.card F * N : ℕ) : ℤ) - (#(A + A) * #A * #A * #(A * A) : ℤ) := by
    rw [Nat.cast_sub hlt.le]
    have hqN : ((Fintype.card F : ℤ) * (#A : ℤ) ^ 3) ≤ ((Fintype.card F * N : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left (Fintype.card F) hN_ge
    push_cast at hqN ⊢
    have hring : (#A : ℤ) ^ 2 * ((Fintype.card F : ℤ) * #A - #(A + A) * #(A * A)) =
        (Fintype.card F : ℤ) * (#A : ℤ) ^ 3 - #(A + A) * #A * #A * #(A * A) := by ring
    linarith only [hqN, hring]
  have hdiff_nn : 0 ≤ (#A : ℤ) ^ 2 * ((Fintype.card F * #A - #(A + A) * #(A * A) : ℕ) : ℤ) := by
    positivity
  have hsq_le :
      ((#A : ℤ) ^ 2 * ((Fintype.card F * #A - #(A + A) * #(A * A) : ℕ) : ℤ)) ^ 2 ≤
        ((#(A + A) * (Fintype.card F - #(A + A)) * #A * (Fintype.card F - #A) *
          #A * #(A * A) * (Fintype.card F - #(A * A)) : ℕ) : ℤ) :=
    (pow_le_pow_left₀ hdiff_nn hdiff_le 2).trans hsq
  have hnat :
      (#A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A))) ^ 2 ≤
        #(A + A) * (Fintype.card F - #(A + A)) * #A * (Fintype.card F - #A) *
          #A * #(A * A) * (Fintype.card F - #(A * A)) := by
    exact_mod_cast hsq_le
  have hmul :
      (#A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2) * #A ^ 2 ≤
        ((Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
          #(A * A) * (Fintype.card F - #(A * A))) * #A ^ 2 := by
    calc (#A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2) * #A ^ 2
        = (#A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A))) ^ 2 := by ring
      _ ≤ #(A + A) * (Fintype.card F - #(A + A)) * #A * (Fintype.card F - #A) *
            #A * #(A * A) * (Fintype.card F - #(A * A)) := hnat
      _ = ((Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
            #(A * A) * (Fintype.card F - #(A * A))) * #A ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity : 0 < #A ^ 2)

private lemma garaev_sum_product_ne_zero (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (h0 : (0 : F) ∉ A) :
    Fintype.card F * #A ≤ 2 * #(A + A) * #(A * A) ∨
      #A ^ 4 ≤ 4 * Fintype.card F * #(A + A) * #(A * A) := by
  by_cases h1 : Fintype.card F * #A ≤ 2 * #(A + A) * #(A * A)
  · exact Or.inl h1
  · right
    have hlt : #(A + A) * #(A * A) < Fintype.card F * #A := by
      have hgt : 2 * (#(A + A) * #(A * A)) < Fintype.card F * #A := by
        rw [← mul_assoc]; exact Nat.lt_of_not_ge h1
      omega
    have hex := garaev_sum_product_exact F A h0 hlt.le
    have hhalf : Fintype.card F * #A ≤ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) := by
      have hgt : 2 * (#(A + A) * #(A * A)) < Fintype.card F * #A := by
        rw [← mul_assoc]; exact Nat.lt_of_not_ge h1
      omega
    have hsq :
        Fintype.card F ^ 2 * #A ^ 4 ≤
          4 * #A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2 := by
      have := Nat.pow_le_pow_left hhalf 2
      have hmul := Nat.mul_le_mul_left (#A ^ 2) this
      calc Fintype.card F ^ 2 * #A ^ 4
          = #A ^ 2 * (Fintype.card F * #A) ^ 2 := by ring
        _ ≤ #A ^ 2 * (2 * (Fintype.card F * #A - #(A + A) * #(A * A))) ^ 2 := hmul
        _ = 4 * #A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2 := by ring
    have hrhs :
        (Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
            #(A * A) * (Fintype.card F - #(A * A)) ≤
          Fintype.card F ^ 3 * #(A + A) * #(A * A) := by
      have h1' : Fintype.card F - #A ≤ Fintype.card F := Nat.sub_le _ _
      have h2' : Fintype.card F - #(A + A) ≤ Fintype.card F := Nat.sub_le _ _
      have h3' : Fintype.card F - #(A * A) ≤ Fintype.card F := Nat.sub_le _ _
      calc (Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
              #(A * A) * (Fintype.card F - #(A * A))
          ≤ Fintype.card F * #(A + A) * Fintype.card F * #(A * A) * Fintype.card F := by
            gcongr
        _ = Fintype.card F ^ 3 * #(A + A) * #(A * A) := by ring
    have htot :
        #A ^ 4 * Fintype.card F ^ 2 ≤
          (4 * Fintype.card F * #(A + A) * #(A * A)) * Fintype.card F ^ 2 := by
      calc #A ^ 4 * Fintype.card F ^ 2
          = Fintype.card F ^ 2 * #A ^ 4 := mul_comm _ _
        _ ≤ 4 * (#A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2) := by
            simpa [mul_assoc] using hsq
        _ ≤ 4 * (Fintype.card F ^ 3 * #(A + A) * #(A * A)) :=
            Nat.mul_le_mul_left 4 (hex.trans hrhs)
        _ = (4 * Fintype.card F * #(A + A) * #(A * A)) * Fintype.card F ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right htot (by positivity : 0 < Fintype.card F ^ 2)

/-- **Unrestricted all-field Garaev sum–product dichotomy** for every `A : Finset F`. -/
theorem garaev_sum_product_all (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) :
    Fintype.card F * #A ≤ 3 * #(A + A) * #(A * A) ∨
      #A ^ 4 ≤ 9 * Fintype.card F * #(A + A) * #(A * A) := by
  by_cases hsmall : #A ≤ 9
  · right
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp
    · by_cases h1 : #A = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
        have hq : 1 ≤ Fintype.card F := Fintype.card_pos
        simp only [Finset.card_singleton, one_pow, Finset.singleton_add_singleton,
          Finset.singleton_mul_singleton, mul_one]
        omega
      · have hA2 : 2 ≤ #A := Nat.lt_of_le_of_ne hAne.card_pos (Ne.symm h1)
        have hpred : #A - 1 ≤ #(A.erase 0) := Finset.pred_card_le_card_erase
        obtain ⟨a, ha_er⟩ := Finset.card_pos.1 (by omega : 0 < #(A.erase 0))
        have haA : a ∈ A := Finset.mem_of_mem_erase ha_er
        have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha_er
        have hS : #A ≤ #(A + A) := A.card_le_card_add_left hAne
        have hP : #A ≤ #(A * A) := by
          have hsub : A.image (a * ·) ⊆ A * A := fun z hz => by
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
            exact Finset.mul_mem_mul haA hb
          rw [← Finset.card_image_of_injective A (mul_right_injective₀ ha0)]
          exact Finset.card_le_card hsub
        have hq : #A ≤ Fintype.card F := Finset.card_le_univ A
        calc #A ^ 4 = #A * #A * #A * #A := by ring
          _ ≤ 9 * Fintype.card F * #(A + A) * #(A * A) := by gcongr
  · let A₀ : Finset F := A.erase 0
    have hA₀_sub : A₀ ⊆ A := Finset.erase_subset 0 A
    have hS_le : #(A₀ + A₀) ≤ #(A + A) :=
      Finset.card_le_card (Finset.add_subset_add hA₀_sub hA₀_sub)
    have hP_le : #(A₀ * A₀) ≤ #(A * A) :=
      Finset.card_le_card (Finset.mul_subset_mul hA₀_sub hA₀_sub)
    have hpred : #A - 1 ≤ #A₀ := Finset.pred_card_le_card_erase
    have h67 : 6 * #A ≤ 7 * #A₀ := by omega
    rcases garaev_sum_product_ne_zero F A₀ (Finset.notMem_erase 0 A) with h1 | h2
    · left
      have h1' : Fintype.card F * #A₀ ^ 1 ≤ 2 * (#(A + A) * #(A * A)) := by
        rw [pow_one, ← mul_assoc]
        exact h1.trans (by gcongr)
      simpa [pow_one, mul_assoc] using
        pow_rescale_le (by decide : 0 < 6) h67 h1' (by decide : 7 ^ 1 * 2 ≤ 3 * 6 ^ 1)
    · right
      have h2' : 1 * #A₀ ^ 4 ≤ 4 * (Fintype.card F * #(A + A) * #(A * A)) := by
        rw [one_mul, ← mul_assoc, ← mul_assoc]
        exact h2.trans (by gcongr)
      simpa [one_mul, mul_assoc] using
        pow_rescale_le (by decide : 0 < 6) h67 h2' (by decide : 7 ^ 4 * 4 ≤ 9 * 6 ^ 4)

/-- **Garaev's matching extremal sum–product construction in `ZMod p`** for every `1 ≤ N ≤ p`. -/
theorem garaev_exists_extremal_sum_product {p : ℕ} [Fact p.Prime] {N : ℕ}
    (hN1 : 1 ≤ N) (hNp : N ≤ p) :
    ∃ A : Finset (ZMod p), #A = N ∧ (N < p → (0 : ZMod p) ∉ A) ∧
      max (#(A + A)) (#(A * A)) ^ 2 < 4 * p * N := by
  have hp : p.Prime := Fact.out
  rcases hNp.eq_or_lt with rfl | hNlt
  · refine ⟨Finset.univ, by simp [ZMod.card], fun h => absurd h (lt_irrefl _), ?_⟩
    exact (Nat.pow_le_pow_left
      (max_le (by simp [ZMod.card]) (by simp [ZMod.card]) : _ ≤ N) 2).trans_lt
      (by nlinarith only [hp.two_le])
  · let s : ℕ := Nat.sqrt ((p - 1) * (N - 1))
    let L : ℕ := s + 1
    have hL_le : L ≤ p - 1 := Nat.succ_le_of_lt <| Nat.sqrt_lt'.2 <|
      sq (p - 1) ▸ Nat.mul_lt_mul_of_pos_left (by omega) (by have := hp.two_le; omega)
    have hL_sq : (p - 1) * (N - 1) < L ^ 2 := by simpa [L, sq] using Nat.lt_succ_sqrt _
    let I : Finset (ZMod p) := (Finset.range L).image fun k => ((k + 1 : ℕ) : ZMod p)
    have hI_card : #I = L := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ p).1 heq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    have hI0 : (0 : ZMod p) ∉ I := fun h0 => by
      obtain ⟨k, hk, hk0⟩ := Finset.mem_image.1 h0
      have := Nat.le_of_dvd (Nat.succ_pos k) ((ZMod.natCast_eq_zero_iff (k + 1) p).1 hk0)
      have := Finset.mem_range.1 hk
      omega
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord_g : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
        ZMod.card]
    let J : Finset (ZMod p) := (Finset.range L).image fun k => ((g ^ k : (ZMod p)ˣ) : ZMod p)
    have hJ_card : #J = L := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      have hmod : a % orderOf g = b % orderOf g := pow_inj_mod.1 (Units.ext heq)
      rwa [hord_g, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    have hJ0 : (0 : ZMod p) ∉ J := fun h0 => by
      obtain ⟨k, _, hk0⟩ := Finset.mem_image.1 h0
      exact (g ^ k).ne_zero hk0
    obtain ⟨t, ht, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := I ×ˢ J) (t := (Finset.univ : Finset (ZMod p)).erase 0)
      (f := fun q : ZMod p × ZMod p => q.fst * q.snd⁻¹) (n := N - 1)
      (fun q hq => by
        rcases Finset.mem_product.1 hq with ⟨hqI, hqJ⟩
        exact Finset.mem_erase.2 ⟨mul_ne_zero (fun h => hI0 (h ▸ hqI))
          (inv_ne_zero fun h => hJ0 (h ▸ hqJ)), Finset.mem_univ _⟩)
      (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
          Finset.card_product, hI_card, hJ_card, ← sq]
        exact hL_sq)
    have hfib_le : #{q ∈ I ×ˢ J | q.fst * q.snd⁻¹ = t} ≤ #(I ∩ t • J) := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun q hq => ?_) fun q₁ hq₁ q₂ hq₂ hfst => ?_
      · rcases Finset.mem_filter.1 hq with ⟨hmem, heq⟩
        rcases Finset.mem_product.1 hmem with ⟨hqI, hqJ⟩
        refine Finset.mem_inter.2 ⟨hqI, Finset.mem_smul_finset.2 ⟨q.snd, hqJ, ?_⟩⟩
        rw [smul_eq_mul, ← heq, mul_assoc, inv_mul_cancel₀ (fun h => hJ0 (h ▸ hqJ)), mul_one]
      · rcases Finset.mem_filter.1 hq₁ with ⟨hmem₁, heq₁⟩
        rcases Finset.mem_filter.1 hq₂ with ⟨_, heq₂⟩
        have hx0 : q₁.fst ≠ 0 := fun h => hI0 (h ▸ (Finset.mem_product.1 hmem₁).left)
        exact Prod.ext hfst (inv_injective (mul_left_cancel₀ hx0 (heq₁.trans (hfst ▸ heq₂).symm)))
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (show N ≤ #(I ∩ t • J) by omega)
    have hAI : A ⊆ I := hAsub.trans Finset.inter_subset_left
    have hAJ : A ⊆ t • J := hAsub.trans Finset.inter_subset_right
    have hAA_add : #(A + A) ≤ 2 * L - 1 := by
      refine (Finset.card_le_card (t := (Finset.range (2 * L - 1)).image
        fun m => ((m + 2 : ℕ) : ZMod p)) fun z hz => ?_).trans
        (Finset.card_image_le.trans_eq (Finset.card_range _))
      obtain ⟨_, hx, _, hy, rfl⟩ := Finset.mem_add.1 hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hAI hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (hAI hy)
      rw [Finset.mem_range] at ha hb
      refine Finset.mem_image.2 ⟨a + b, Finset.mem_range.2 (by omega), ?_⟩
      push_cast
      ring
    have hAA_mul : #(A * A) ≤ 2 * L - 1 := by
      have ht0 : t ≠ 0 := Finset.ne_of_mem_erase ht
      have hAJ2 : #(A * A) ≤ #(J * J) := by
        calc #(A * A) ≤ #((t • J) * (t • J)) := Finset.card_le_card (Finset.mul_subset_mul hAJ hAJ)
          _ = #(J * J) := by
            rw [smul_mul_smul_comm, Finset.card_smul_finset₀ (mul_ne_zero ht0 ht0)]
      refine hAJ2.trans <| (Finset.card_le_card (t := (Finset.range (2 * L - 1)).image
        fun m => ((g ^ m : (ZMod p)ˣ) : ZMod p)) fun z hz => ?_).trans
        (Finset.card_image_le.trans_eq (Finset.card_range _))
      obtain ⟨_, hx, _, hy, rfl⟩ := Finset.mem_mul.1 hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      rw [Finset.mem_range] at ha hb
      exact Finset.mem_image.2
        ⟨a + b, Finset.mem_range.2 (by omega), by rw [pow_add, Units.val_mul]⟩
    refine ⟨A, hAcard, fun _ h0 => hI0 (hAI h0),
      (Nat.pow_le_pow_left (max_le (by omega) (by omega) : _ ≤ 2 * s + 1) 2).trans_lt ?_⟩
    have hs_sq : s ^ 2 ≤ (p - 1) * (N - 1) := by simpa [sq] using Nat.sqrt_le ((p - 1) * (N - 1))
    have hp2 : 2 ≤ p := hp.two_le
    zify [show 1 ≤ p by omega, hN1] at hs_sq ⊢
    have hpZ : (2 : ℤ) ≤ p := by exact_mod_cast hp2
    have hNZ : (1 : ℤ) ≤ N := by exact_mod_cast hN1
    have h2s : 2 * (s : ℤ) ≤ (p - 1 : ℤ) + (N - 1 : ℤ) := by
      nlinarith only [hs_sq, sq_nonneg ((p - 1 : ℤ) - (N - 1)), hpZ, hNZ]
    nlinarith only [hs_sq, h2s, hpZ, hNZ]

/-! ### Part C. Log-Free Katz–Shen (2008) `ZMod p` & Bourgain–Katz–Tao (2004) Sum–Product -/

private lemma geom_sum_four_five_eq (J : ℕ) :
    (∑ j ∈ Finset.range J, 4 ^ j * 5 ^ (J - 1 - j)) + 4 ^ J = 5 ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hshift :
        ∑ j ∈ Finset.range J, 4 ^ j * 5 ^ (J - j) =
          5 * ∑ j ∈ Finset.range J, 4 ^ j * 5 ^ (J - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjJ : j < J := Finset.mem_range.1 hj
      have hpow : 5 ^ (J - j) = 5 * 5 ^ (J - 1 - j) := by
        rw [← pow_succ', show J - 1 - j + 1 = J - j by omega]
      rw [hpow]; ring
    rw [hshift, pow_succ' 4 J, pow_succ' 5 J]
    omega

private lemma geom_sum_four_five (J : ℕ) :
    ∑ j ∈ Finset.range J, 4 ^ j * 5 ^ (J - 1 - j) < 5 ^ J := by
  have h := geom_sum_four_five_eq J
  have h4 : 0 < 4 ^ J := by positivity
  omega

private lemma exists_smul_inter_sum_ge {F : Type u} [Field F] [DecidableEq F]
    {A : Finset F} (hA : A.Nonempty) (h0 : (0 : F) ∉ A) {M : ℕ} (hPM : #(A * A) ≤ M) :
    ∃ a₀ ∈ A, a₀ ≠ 0 ∧
      let A₁ := a₀⁻¹ • A
      #A₁ ^ 3 ≤ M * ∑ a ∈ A₁, #(a • A₁ ∩ A₁) := by
  have hE : Finset.mulEnergy A A = ∑ a₀ ∈ A, ∑ a ∈ A, #(a • A ∩ a₀ • A) := by
    rw [Finset.mulEnergy, Finset.card_filter, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun a₀ ha₀ => Finset.sum_congr rfl fun a ha => ?_
    have ha₀0 : a₀ ≠ 0 := fun h => h0 (h ▸ ha₀)
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun p _ => a₀ * p.fst) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_) ?_
    · rcases Finset.mem_filter.1 hp with ⟨hmem, heq⟩
      rcases Finset.mem_product.1 hmem with ⟨hb₀, hb⟩
      exact Finset.mem_inter.2 ⟨Finset.mem_smul_finset.2 ⟨p.snd, hb, heq.symm⟩,
        Finset.mem_smul_finset.2 ⟨p.fst, hb₀, rfl⟩⟩
    · rcases Finset.mem_filter.1 hp₁ with ⟨_, heq₁⟩
      rcases Finset.mem_filter.1 hp₂ with ⟨_, heq₂⟩
      exact Prod.ext (mul_left_cancel₀ ha₀0 h)
        (mul_left_cancel₀ ha0 (heq₁.symm.trans (h.trans heq₂)))
    · intro x hx
      obtain ⟨b, hb, hbx⟩ := Finset.mem_smul_finset.1 (Finset.mem_inter.1 hx).left
      obtain ⟨b₀, hb₀, hb₀x⟩ := Finset.mem_smul_finset.1 (Finset.mem_inter.1 hx).right
      exact ⟨(b₀, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb₀, hb⟩,
        hb₀x.trans hbx.symm⟩, hb₀x⟩
  have hcs : #A ^ 4 ≤ M * ∑ a₀ ∈ A, ∑ a ∈ A, #(a • A ∩ a₀ • A) := by
    have h1 := Finset.le_card_mul_mul_mulEnergy A A
    rw [hE] at h1
    exact (show #A ^ 4 = #A ^ 2 * #A ^ 2 by ring) ▸ h1.trans (Nat.mul_le_mul_right _ hPM)
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image A (fun a₀ => ∑ a ∈ A, #(a • A ∩ a₀ • A)) hA
  have ha₀_ne : a₀ ≠ 0 := fun h => h0 (h ▸ ha₀)
  have hsum_a₀ : #A ^ 3 ≤ M * ∑ a ∈ A, #(a • A ∩ a₀ • A) := by
    have hle : ∑ x ∈ A, ∑ a ∈ A, #(a • A ∩ x • A) ≤ #A * ∑ a ∈ A, #(a • A ∩ a₀ • A) :=
      (Finset.sum_le_sum fun x hx => hmax x hx).trans_eq (by simp)
    have hmul : #A ^ 3 * #A ≤ (M * ∑ a ∈ A, #(a • A ∩ a₀ • A)) * #A :=
      (show #A ^ 3 * #A = #A ^ 4 by ring) ▸
        (hcs.trans (Nat.mul_le_mul_left M hle)).trans_eq (by ring)
    exact Nat.le_of_mul_le_mul_right hmul hA.card_pos
  refine ⟨a₀, ha₀, ha₀_ne, ?_⟩
  intro A₁
  have hinv_ne : a₀⁻¹ ≠ 0 := inv_ne_zero ha₀_ne
  have hA₁_card : #A₁ = #A := Finset.card_smul_finset₀ hinv_ne A
  have heq : ∑ a ∈ A₁, #(a • A₁ ∩ A₁) = ∑ a ∈ A, #(a • A ∩ a₀ • A) := by
    dsimp only [A₁]
    rw [Finset.smul_finset_def, Finset.sum_image
      (fun _ _ _ _ h => mul_left_cancel₀ hinv_ne (by simpa using h))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.smul_finset_def]
    have hset : (a₀⁻¹ * a) • (a₀⁻¹ • A) ∩ (a₀⁻¹ • A) = (a₀⁻¹ * a₀⁻¹) • (a • A ∩ a₀ • A) := by
      rw [Finset.smul_finset_inter₀ (mul_ne_zero hinv_ne hinv_ne), smul_smul, smul_smul, smul_smul,
        mul_assoc a₀⁻¹ a₀⁻¹ a₀, inv_mul_cancel₀ ha₀_ne, mul_one, mul_right_comm]
    simp only [smul_eq_mul]
    rw [hset, Finset.card_smul_finset₀ (mul_ne_zero hinv_ne hinv_ne)]
  exact hA₁_card.symm ▸ heq.symm ▸ hsum_a₀

/-- Generic `4 / 5` reverse-dyadic pigeonhole selection on a bounded `ℕ`-valued weight `N`. -/
private lemma exists_dyadic_bucket_of_sum_ge {α : Type*}
    {S : Finset α} (hS : S.Nonempty) (N : α → ℕ) (hN_le : ∀ a ∈ S, N a ≤ #S)
    {M : ℕ} (hsum : #S ^ 3 ≤ M * ∑ a ∈ S, N a) :
    ∃ (B : Finset α) (j N₀ : ℕ),
      B ⊆ S ∧ B.Nonempty ∧
      (∀ x ∈ B, N₀ ≤ N x) ∧
      2 ^ j * #S ^ 2 ≤ 2 * M * N₀ ∧
      #S ^ 3 ≤ 1000 * #B ^ 3 * 2 ^ (4 * j) ∧
      #S ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4 := by
  classical
  have hS_pos : 0 < #S := hS.card_pos
  let J : ℕ := 2 * M + 1
  let Bkt : ℕ → Finset α := fun j =>
    S.filter fun a => 2 ^ j * #S ^ 2 ≤ 2 * M * N a ∧ 2 * M * N a < 2 ^ (j + 1) * #S ^ 2
  have hsum_big :
      #S ^ 3 ≤ ∑ a ∈ S.filter (fun a => #S ^ 2 ≤ 2 * M * N a), (2 * M * N a) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun a => #S ^ 2 ≤ 2 * M * N a)
      (fun a => 2 * M * N a)
    have hsmall :
        ∑ a ∈ S.filter (fun a => ¬ #S ^ 2 ≤ 2 * M * N a), (2 * M * N a) ≤ #S ^ 3 :=
      (Finset.sum_le_sum fun a ha =>
        Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.1 ha).right)).trans <| by
          rw [Finset.sum_const, smul_eq_mul, show #S ^ 3 = #S * #S ^ 2 by ring]
          exact Nat.mul_le_mul_right (#S ^ 2) (Finset.card_le_card (Finset.filter_subset _ _))
    have h2 : 2 * #S ^ 3 ≤ ∑ a ∈ S, (2 * M * N a) := by
      rw [← Finset.mul_sum, mul_assoc]
      exact Nat.mul_le_mul_left 2 hsum
    omega
  have hcover_bkt :
      S.filter (fun a => #S ^ 2 ≤ 2 * M * N a) ⊆ (Finset.range J).biUnion Bkt := fun a ha => by
    rcases Finset.mem_filter.1 ha with ⟨haS, hge1⟩
    have hS2 : 0 < #S ^ 2 := pow_pos hS_pos 2
    let q := 2 * M * N a / #S ^ 2
    have hq0 : q ≠ 0 := (Nat.div_pos hge1 hS2).ne'
    have hq_le : q ≤ 2 * M := Nat.div_le_of_le_mul <|
      (Nat.mul_le_mul_left (2 * M) ((hN_le a haS).trans (Nat.le_self_pow two_ne_zero #S))).trans_eq
        (mul_comm _ _)
    refine Finset.mem_biUnion.2 ⟨Nat.log 2 q,
      Finset.mem_range.2 ((Nat.log_le_self 2 q).trans_lt (by omega)),
      Finset.mem_filter.2 ⟨haS,
        (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hq0)).trans (Nat.div_mul_le_self _ _),
        (Nat.div_lt_iff_lt_mul hS2).1 (Nat.lt_pow_succ_log_self (by decide) q)⟩⟩
  have hsum_bkt : #S ≤ ∑ j ∈ Finset.range J, #(Bkt j) * 2 ^ (j + 1) :=
    Nat.le_of_mul_le_mul_right
      (calc #S * #S ^ 2 = #S ^ 3 := by ring
        _ ≤ ∑ a ∈ S.filter (fun a => #S ^ 2 ≤ 2 * M * N a), (2 * M * N a) := hsum_big
        _ ≤ ∑ a ∈ (Finset.range J).biUnion Bkt, (2 * M * N a) :=
            Finset.sum_le_sum_of_subset hcover_bkt
        _ ≤ ∑ j ∈ Finset.range J, ∑ a ∈ Bkt j, (2 * M * N a) :=
            Finset.sum_biUnion_le_of_nonneg _ _ fun _ _ => Nat.zero_le _
        _ ≤ ∑ j ∈ Finset.range J, ∑ _a ∈ Bkt j, (2 ^ (j + 1) * #S ^ 2) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a ha =>
              (Finset.mem_filter.1 ha).right.right.le
        _ = (∑ j ∈ Finset.range J, #(Bkt j) * 2 ^ (j + 1)) * #S ^ 2 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by simp [mul_assoc])
      (pow_pos hS_pos 2)
  have hex_j : ∃ j ∈ Finset.range J, #S * 4 ^ j ≤ 10 * 5 ^ j * #(Bkt j) * 2 ^ j := by
    by_contra hall
    push Not at hall
    have hstrict : ∑ j ∈ Finset.range J, #(Bkt j) * 2 ^ (j + 1) * 5 ^ J <
        #S * ∑ j ∈ Finset.range J, 4 ^ j * 5 ^ (J - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (by omega)⟩ fun j hj => ?_
      have hjJ : j < J := Finset.mem_range.1 hj
      have h5 : 5 ^ J = 5 * 5 ^ j * 5 ^ (J - 1 - j) := by
        rw [mul_assoc, ← pow_add, ← pow_succ', show j + (J - 1 - j) + 1 = J by omega]
      calc #(Bkt j) * 2 ^ (j + 1) * 5 ^ J
          = (10 * 5 ^ j * #(Bkt j) * 2 ^ j) * 5 ^ (J - 1 - j) := by rw [h5, pow_succ]; ring
        _ < (#S * 4 ^ j) * 5 ^ (J - 1 - j) :=
            Nat.mul_lt_mul_of_pos_right (hall j hj) (pow_pos (by decide : 0 < 5) _)
        _ = #S * (4 ^ j * 5 ^ (J - 1 - j)) := by ring
    have hle1 : #S * 5 ^ J ≤ ∑ j ∈ Finset.range J, #(Bkt j) * 2 ^ (j + 1) * 5 ^ J :=
      (Nat.mul_le_mul_right _ hsum_bkt).trans_eq (Finset.sum_mul _ _ _)
    have hlt2 : #S * ∑ j ∈ Finset.range J, 4 ^ j * 5 ^ (J - 1 - j) < #S * 5 ^ J :=
      Nat.mul_lt_mul_of_pos_left (geom_sum_four_five J) hS_pos
    omega
  obtain ⟨j, _, hj_bound⟩ := hex_j
  let B : Finset α := Bkt j
  have hB_ne : B.Nonempty := Finset.card_pos.1 <| by_contra fun h0' => by
    rw [show #(Bkt j) = 0 from Nat.eq_zero_of_not_pos h0'] at hj_bound
    have : 0 < #S * 4 ^ j := by positivity
    omega
  have hcube : #S ^ 3 ≤ 1000 * #B ^ 3 * 2 ^ (4 * j) := by
    have hj1 : #S * 2 ^ j ≤ 10 * 5 ^ j * #B := Nat.le_of_mul_le_mul_right
      (by simpa [mul_assoc, ← mul_pow] using hj_bound) (pow_pos (by decide : 0 < 2) j)
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (pow_pos (by decide : 0 < 2) j) 3)
    calc #S ^ 3 * (2 ^ j) ^ 3 = (#S * 2 ^ j) ^ 3 := (mul_pow _ _ 3).symm
      _ ≤ (10 * 5 ^ j * #B) ^ 3 := Nat.pow_le_pow_left hj1 3
      _ = 1000 * #B ^ 3 * (5 ^ 3) ^ j := by rw [← pow_mul, mul_comm 3 j, pow_mul]; ring
      _ ≤ 1000 * #B ^ 3 * (2 ^ 7) ^ j :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 5 ^ 3 ≤ 2 ^ 7) j)
      _ = (1000 * #B ^ 3 * 2 ^ (4 * j)) * (2 ^ j) ^ 3 := by
          rw [← pow_mul, ← pow_mul, show 7 * j = 4 * j + j * 3 by omega, pow_add]
          ring
  obtain ⟨xmin, hxminB, hminN⟩ := Finset.exists_min_image B N hB_ne
  let N₀ : ℕ := N xmin
  have h2j_N₀ : 2 ^ j * #S ^ 2 ≤ 2 * M * N₀ := (Finset.mem_filter.1 hxminB).right.left
  have h11 : #S ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4 :=
    calc #S ^ 11 = #S ^ 3 * (#S ^ 2) ^ 4 := by ring
      _ ≤ (1000 * #B ^ 3 * 2 ^ (4 * j)) * (#S ^ 2) ^ 4 := Nat.mul_le_mul_right _ hcube
      _ = 1000 * #B ^ 3 * (2 ^ j * #S ^ 2) ^ 4 := by
          rw [mul_pow, ← pow_mul, mul_comm 4 j]
          ring
      _ ≤ 1000 * #B ^ 3 * (2 * M * N₀) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2j_N₀ 4)
      _ = 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4 := by ring
  exact ⟨B, j, N₀, Finset.filter_subset _ S, hB_ne, hminN, h2j_N₀, hcube, h11⟩

/-- Core reverse-dyadic `4 / 5` pigeonhole step (log-free Katz–Shen / Bourgain–Katz–Tao). -/
private lemma exists_dyadic_bucket {F : Type u} [Field F] [DecidableEq F]
    {A : Finset F} (hA : A.Nonempty) (h0 : (0 : F) ∉ A) {M : ℕ} (hPM : #(A * A) ≤ M) :
    ∃ (a₀ : F) (B : Finset F) (j N₀ : ℕ),
      a₀ ∈ A ∧ a₀ ≠ 0 ∧
      let A₁ := a₀⁻¹ • A
      B ⊆ A₁ ∧ B.Nonempty ∧
      (∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁)) ∧
      2 ^ j * #A₁ ^ 2 ≤ 2 * M * N₀ ∧
      #A₁ ^ 3 ≤ 1000 * #B ^ 3 * 2 ^ (4 * j) ∧
      #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4 := by
  obtain ⟨a₀, ha₀, ha₀_ne, hsum_A₁⟩ := exists_smul_inter_sum_ge hA h0 hPM
  let A₁ : Finset F := a₀⁻¹ • A
  have hA₁_ne : A₁.Nonempty := Finset.card_pos.1
    (by rw [Finset.card_smul_finset₀ (inv_ne_zero ha₀_ne)]; exact hA.card_pos)
  obtain ⟨B, j, N₀, hBA, hBne, hN₀, h2j, hcube, h11⟩ :=
    exists_dyadic_bucket_of_sum_ge hA₁_ne (fun a => #(a • A₁ ∩ A₁))
      (fun _ _ => Finset.card_le_card Finset.inter_subset_right) hsum_A₁
  exact ⟨a₀, B, j, N₀, ha₀, ha₀_ne, hBA, hBne, hN₀, h2j, hcube, h11⟩

/-- Step 3a: intersection-to-linear-combination injection (from either `A + A` or `A - A`). -/
private lemma mul_card_sub_smul_le_sq {F : Type u} [Field F] [DecidableEq F]
    {A₁ : Finset F} {M : ℕ} (hM : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M)
    {x : F} (hx0 : x ≠ 0) :
    #(x • A₁ ∩ A₁) * #(A₁ - x • A₁) ≤ M ^ 2 := by
  classical
  have hex : ∀ w : F, w ∈ A₁ - x • A₁ →
      ∃ p : F × F, p.fst ∈ A₁ ∧ p.snd ∈ A₁ ∧ p.fst - x * p.snd = w := fun w hw => by
      obtain ⟨u, hu, y, hy, hEq⟩ := Finset.mem_sub.1 hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_smul_finset.1 hy
      exact ⟨(u, v), hu, hv, hEq⟩
  let pOf : F → F × F := fun w => if hw : w ∈ A₁ - x • A₁ then (hex w hw).choose else (0, 0)
  have hpOf : ∀ {w}, w ∈ A₁ - x • A₁ →
      (pOf w).fst ∈ A₁ ∧ (pOf w).snd ∈ A₁ ∧ (pOf w).fst - x * (pOf w).snd = w := fun hw => by
    simp only [pOf, hw, ↓reduceDIte]
    exact (hex _ hw).choose_spec
  have hcore (isSub : Bool) (hS : #(if isSub then A₁ - A₁ else A₁ + A₁) ≤ M) :
      #(x • A₁ ∩ A₁) * #(A₁ - x • A₁) ≤ M ^ 2 := by
    let S : Finset F := if isSub then A₁ - A₁ else A₁ + A₁
    let op : F → F → F := fun a b => if isSub then a - b else a + b
    have hcard : #((x • A₁ ∩ A₁) ×ˢ (A₁ - x • A₁)) ≤ #(S ×ˢ (x • S)) := by
      refine Finset.card_le_card_of_injOn
        (fun p : F × F => (op p.fst (pOf p.snd).fst, op p.fst (x * (pOf p.snd).snd))) ?_ ?_
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hs, hw⟩
        have hsA₁ : p.fst ∈ A₁ := (Finset.mem_inter.1 hs).right
        obtain ⟨t, htA₁, hxt⟩ := Finset.mem_smul_finset.1 (Finset.mem_inter.1 hs).left
        have hpu := hpOf hw
        cases isSub
        · refine Finset.mem_product.2 ⟨Finset.add_mem_add hsA₁ hpu.left, ?_⟩
          rw [show S = A₁ + A₁ from rfl, smul_add]
          exact Finset.add_mem_add (hxt ▸ Finset.mem_smul_finset.2 ⟨t, htA₁, rfl⟩)
            (Finset.mem_smul_finset.2 ⟨(pOf p.snd).snd, hpu.right.left, rfl⟩)
        · refine Finset.mem_product.2 ⟨Finset.sub_mem_sub hsA₁ hpu.left, ?_⟩
          rw [show S = A₁ - A₁ from rfl, sub_eq_add_neg, smul_add, Finset.smul_finset_neg,
            ← sub_eq_add_neg]
          exact Finset.sub_mem_sub (hxt ▸ Finset.mem_smul_finset.2 ⟨t, htA₁, rfl⟩)
            (Finset.mem_smul_finset.2 ⟨(pOf p.snd).snd, hpu.right.left, rfl⟩)
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.1 hp₁ with ⟨_, hw₁⟩
        rcases Finset.mem_product.1 hp₂ with ⟨_, hw₂⟩
        have h1 : op p₁.fst (pOf p₁.snd).fst = op p₂.fst (pOf p₂.snd).fst := congrArg Prod.fst heq
        have h2 : op p₁.fst (x * (pOf p₁.snd).snd) = op p₂.fst (x * (pOf p₂.snd).snd) :=
          congrArg Prod.snd heq
        have hsub₁ := (hpOf hw₁).right.right
        have hsub₂ := (hpOf hw₂).right.right
        cases isSub <;> simp only [op, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · have hw_eq : p₁.snd = p₂.snd := by rw [← hsub₁, ← hsub₂]; linear_combination h1 - h2
          exact Prod.ext (by rw [hw_eq] at h1; linear_combination h1) hw_eq
        · have hw_eq : p₁.snd = p₂.snd := by rw [← hsub₁, ← hsub₂]; linear_combination h2 - h1
          exact Prod.ext (by rw [hw_eq] at h1; linear_combination h1) hw_eq
    rw [Finset.card_product, Finset.card_product, Finset.card_smul_finset₀ hx0] at hcard
    exact hcard.trans ((Nat.mul_le_mul hS hS).trans_eq (sq M).symm)
  rcases hM with hadd | hdiff
  · exact hcore false hadd
  · exact hcore true hdiff

/-- Step 3b: Katz–Shen slope bound for every ratio `ξ = (a - b) / (c - d)` of `B`. -/
private lemma katz_shen_slope_bound {F : Type u} [Field F] [DecidableEq F]
    {A₁ B : Finset F} (hBA : B ⊆ A₁) (h0 : (0 : F) ∉ A₁) {M N₀ : ℕ}
    (hM : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M) (hN₀ : ∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁))
    {a b c d : F} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) (hcd : c ≠ d) :
    #A₁ ^ 3 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B) ≤ 27 * M ^ 8 := by
  have hlin (x : F) (hx : x ∈ B) : N₀ * #(A₁ - x • A₁) ≤ M ^ 2 := by
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hBA hx)
    exact (Nat.mul_le_mul_right _ (hN₀ x hx)).trans (mul_card_sub_smul_le_sq hM hx0)
  obtain ⟨Z₁, hZ₁A, hZ₁card, hZ₁bd⟩ :=
    petridis_katz_shen_subset_add A₁ (-(c • A₁)) (-(a • A₁)) 1 3
  obtain ⟨Z₂, hZ₂A, hZ₂card, hZ₂bd⟩ :=
    petridis_katz_shen_subset_add A₁ (-(d • A₁)) (-(b • A₁)) 1 3
  let Z : Finset F := Z₁ ∩ Z₂
  have hZ_card : #A₁ ≤ 3 * #Z := by
    have hun : #(Z₁ ∪ Z₂) + #Z = #Z₁ + #Z₂ := Finset.card_union_add_card_inter Z₁ Z₂
    have hle : #(Z₁ ∪ Z₂) ≤ #A₁ := Finset.card_le_card (Finset.union_subset hZ₁A hZ₂A)
    omega
  have htri := Finset.ruzsa_triangle_inequality_sub_sub_sub
    (c • A₁ + a • A₁) Z (d • A₁ + b • A₁)
  have hsub_Z (W U V : Finset F) (hW : Z ⊆ W) : #((U + V) - Z) ≤ #(W + -U + -V) := by
    rw [← Finset.card_neg, neg_sub]
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨w, hwZ, s, hs, rfl⟩ := Finset.mem_sub.1 hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hs
    rw [show w - (u + v) = w + (-u) + (-v) by ring]
    exact Finset.add_mem_add
      (Finset.add_mem_add (hW hwZ) (Finset.neg_mem_neg hu)) (Finset.neg_mem_neg hv)
  have hsub_Z1 := hsub_Z Z₁ (c • A₁) (a • A₁) Finset.inter_subset_left
  have hsub_Z2 := hsub_Z Z₂ (d • A₁) (b • A₁) Finset.inter_subset_right
  have hslope_le : #(B + ((a - b) / (c - d)) • B) ≤ #((c • A₁ + a • A₁) - (d • A₁ + b • A₁)) := by
    have hcd0 : c - d ≠ 0 := sub_ne_zero.2 hcd
    rw [← Finset.card_smul_finset₀ hcd0 (B + ((a - b) / (c - d)) • B)]
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_smul_finset.1 hz
    obtain ⟨x, hxB, y', hy', rfl⟩ := Finset.mem_add.1 hw
    obtain ⟨y, hyB, rfl⟩ := Finset.mem_smul_finset.1 hy'
    have hrew :
        (c - d) * (x + (a - b) / (c - d) * y) = (c * x + a * y) - (d * x + b * y) := by
      have hmul : (c - d) * ((a - b) / (c - d)) = a - b := mul_div_cancel₀ (a - b) hcd0
      calc (c - d) * (x + (a - b) / (c - d) * y)
          = (c - d) * x + ((c - d) * ((a - b) / (c - d))) * y := by ring
        _ = (c - d) * x + (a - b) * y := by rw [hmul]
        _ = (c * x + a * y) - (d * x + b * y) := by ring
    change (c - d) * (x + (a - b) / (c - d) * y) ∈ _
    rw [hrew]
    exact Finset.sub_mem_sub
      (Finset.add_mem_add (Finset.mem_smul_finset.2 ⟨x, hBA hxB, rfl⟩)
        (Finset.mem_smul_finset.2 ⟨y, hBA hyB, rfl⟩))
      (Finset.add_mem_add (Finset.mem_smul_finset.2 ⟨x, hBA hxB, rfl⟩)
        (Finset.mem_smul_finset.2 ⟨y, hBA hyB, rfl⟩))
  have hZbd {W : Finset F} {x y : F} (hWA : W ⊆ A₁)
      (hW : 1 * #A₁ * #(W + -(x • A₁) + -(y • A₁)) ≤ 3 * #(A₁ + -(x • A₁)) * #(W + -(y • A₁))) :
      #A₁ * #(W + -(x • A₁) + -(y • A₁)) ≤ 3 * #(A₁ - x • A₁) * #(A₁ - y • A₁) := by
    rw [one_mul, ← sub_eq_add_neg A₁ (x • A₁)] at hW
    exact hW.trans (Nat.mul_le_mul_left _
      ((sub_eq_add_neg A₁ (y • A₁)).symm ▸ Finset.card_le_card (Finset.add_subset_add_right hWA)))
  have hZ₁bd' := hZbd hZ₁A hZ₁bd
  have hZ₂bd' := hZbd hZ₂A hZ₂bd
  calc #A₁ ^ 3 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B)
      = #A₁ * #A₁ ^ 2 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B) := by ring
    _ ≤ (3 * #Z) * #A₁ ^ 2 * N₀ ^ 4 * #((c • A₁ + a • A₁) - (d • A₁ + b • A₁)) := by gcongr
    _ = 3 * (#((c • A₁ + a • A₁) - (d • A₁ + b • A₁)) * #Z) * #A₁ ^ 2 * N₀ ^ 4 := by ring
    _ ≤ 3 * (#((c • A₁ + a • A₁) - Z) * #((d • A₁ + b • A₁) - Z)) * #A₁ ^ 2 * N₀ ^ 4 := by gcongr
    _ ≤ 3 * (#(Z₁ + -(c • A₁) + -(a • A₁)) * #(Z₂ + -(d • A₁) + -(b • A₁))) * #A₁ ^ 2 * N₀ ^ 4 := by
        gcongr
    _ = 3 * (#A₁ * #(Z₁ + -(c • A₁) + -(a • A₁))) * (#A₁ * #(Z₂ + -(d • A₁) + -(b • A₁))) *
          N₀ ^ 4 := by ring
    _ ≤ 3 * (3 * #(A₁ - c • A₁) * #(A₁ - a • A₁)) * (3 * #(A₁ - d • A₁) * #(A₁ - b • A₁)) *
          N₀ ^ 4 := by gcongr
    _ = 27 * (N₀ * #(A₁ - c • A₁)) * (N₀ * #(A₁ - a • A₁)) *
          (N₀ * #(A₁ - d • A₁)) * (N₀ * #(A₁ - b • A₁)) := by ring
    _ ≤ 27 * M ^ 2 * M ^ 2 * M ^ 2 * M ^ 2 := by
        gcongr
        · exact hlin c hc
        · exact hlin a ha
        · exact hlin d hd
        · exact hlin b hb
    _ = 27 * M ^ 8 := by ring

/-- The ratio set `R(B) = {(a - b) / (c - d) | a, b, c, d ∈ B, c ≠ d}` as a `Finset F`. -/
private def ratioSet {F : Type u} [Field F] [DecidableEq F] (B : Finset F) : Finset F :=
  (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t => t.snd.fst ≠ t.snd.snd).image
    fun t => (t.fst.fst - t.fst.snd) / (t.snd.fst - t.snd.snd)

private lemma mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F} {ξ : F} :
    ξ ∈ ratioSet B ↔ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, c ≠ d ∧ (a - b) / (c - d) = ξ := by
  simp only [ratioSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hcd⟩, hEq⟩
    exact ⟨a, ha, b, hb, c, hc, d, hd, hcd, hEq⟩
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hcd, hEq⟩
    exact ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hcd⟩, hEq⟩

private lemma zero_mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F}
    (hB2 : 2 ≤ #B) : (0 : F) ∈ ratioSet B := by
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 (by omega : 1 < #B)
  exact mem_ratioSet.2 ⟨c, hc, c, hc, c, hc, d, hd, hcd, by simp⟩

private lemma one_mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F}
    (hB2 : 2 ≤ #B) : (1 : F) ∈ ratioSet B := by
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 (by omega : 1 < #B)
  exact mem_ratioSet.2 ⟨c, hc, d, hd, c, hc, d, hd, hcd, div_self (sub_ne_zero.2 hcd)⟩

private lemma neg_mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F} {ξ : F}
    (hξ : ξ ∈ ratioSet B) : -ξ ∈ ratioSet B := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, rfl⟩ := mem_ratioSet.1 hξ
  exact mem_ratioSet.2 ⟨b, hb, a, ha, c, hc, d, hd, hcd, by rw [← neg_div, neg_sub]⟩

private lemma inv_mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F} {ξ : F}
    (hξ : ξ ∈ ratioSet B) (hξ0 : ξ ≠ 0) : ξ⁻¹ ∈ ratioSet B := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, rfl⟩ := mem_ratioSet.1 hξ
  have hab : a ≠ b := fun h => hξ0 (by simp [h])
  exact mem_ratioSet.2 ⟨c, hc, d, hd, a, ha, b, hb, hab, (inv_div (a - b) (c - d)).symm⟩

/-- Cauchy–Schwarz lower bound on the additive energy of `B + ξ • B`. -/
private lemma additiveEnergy_smul_le {F : Type u} [Field F] [DecidableEq F]
    (B : Finset F) (ξ : F) :
    #B ^ 4 ≤ #(B + ξ • B) *
      #{t ∈ (B ×ˢ B) ×ˢ (B ×ˢ B) | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd} := by
  let r : F → ℕ := fun s => #{p ∈ B ×ˢ B | p.fst + ξ * p.snd = s}
  have hsum_r : ∑ s ∈ B + ξ • B, r s = #B ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := B ×ˢ B) (t := B + ξ • B)
      (f := fun p : F × F => p.fst + ξ * p.snd) fun p hp =>
        Finset.add_mem_add (Finset.mem_product.1 hp).left
          (Finset.mem_smul_finset.2 ⟨p.snd, (Finset.mem_product.1 hp).right, rfl⟩)
    rw [Finset.card_product, ← sq] at hfib
    exact hfib.symm
  have hE_eq : ∑ s ∈ B + ξ • B, r s ^ 2 =
      #{t ∈ (B ×ˢ B) ×ˢ (B ×ˢ B) | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd} := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t =>
        t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd)
      (t := B + ξ • B) (f := fun t => t.fst.fst + ξ * t.fst.snd) fun t ht => by
        have h1 := (Finset.mem_product.1 (Finset.mem_filter.1 ht).left).left
        exact Finset.add_mem_add (Finset.mem_product.1 h1).left
          (Finset.mem_smul_finset.2 ⟨t.fst.snd, (Finset.mem_product.1 h1).right, rfl⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sq, ← Finset.card_product]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨h1, hs1⟩, ⟨h2, hs2⟩⟩ => ⟨⟨⟨h1, h2⟩, hs1.trans hs2.symm⟩, hs1⟩,
      fun ⟨⟨⟨h1, h2⟩, heq⟩, hs⟩ => ⟨⟨h1, hs⟩, ⟨h2, heq.symm.trans hs⟩⟩⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (B + ξ • B) (fun _ => (1 : ℕ)) r
  simp only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one, hsum_r, hE_eq] at hcs
  simpa [show (#B ^ 2) ^ 2 = #B ^ 4 by ring] using hcs

/-- Step 4: Fiber-weighted energy pigeonhole over `ratioSet B` (safe at `ξ = 0`!). -/
private lemma exists_mem_ratioSet_card_add_smul_ge {F : Type u} [Field F] [DecidableEq F]
    {B : Finset F} (hB2 : 2 ≤ #B) :
    ∃ ξ₀ ∈ ratioSet B,
      #(ratioSet B) * #B ^ 2 ≤ (#(ratioSet B) + #B ^ 2) * #(B + ξ₀ • B) := by
  let R := ratioSet B
  have hR_ne : R.Nonempty := ⟨0, zero_mem_ratioSet hB2⟩
  let E : F → ℕ := fun ξ =>
    #{t ∈ (B ×ˢ B) ×ˢ (B ×ˢ B) | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd}
  have hsum_E : ∑ ξ ∈ R, E ξ ≤ #R * #B ^ 2 + #B ^ 4 := by
    have hswap :
        ∑ ξ ∈ R, E ξ =
          ∑ t ∈ (B ×ˢ B) ×ˢ (B ×ˢ B),
            #{ξ ∈ R | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd} := by
      simp only [E, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    let D := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t => t.fst = t.snd
    rw [← Finset.sum_filter_add_sum_filter_not ((B ×ˢ B) ×ˢ (B ×ˢ B)) (fun t => t.fst = t.snd)
      (fun t => #{ξ ∈ R | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd})]
    have hdiag :
        ∑ t ∈ D, #{ξ ∈ R | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd} ≤
          #R * #B ^ 2 := by
      have hD_card : #D = #B ^ 2 := by
        have hEq : D = (B ×ˢ B).image fun p => (p, p) := by
          ext t
          simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
          exact ⟨fun ⟨⟨h1, _⟩, heq⟩ => ⟨t.fst, h1, Prod.ext rfl heq⟩,
            fun ⟨p, hp, h⟩ => h ▸ ⟨⟨hp, hp⟩, rfl⟩⟩
        rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
          Finset.card_product, sq]
      exact (Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
        (by simp [hD_card, mul_comm])
    have hoff :
        ∑ t ∈ ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun t => ¬ t.fst = t.snd),
            #{ξ ∈ R | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd} ≤ #B ^ 4 := by
      have hpt : ∀ t ∈ ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun t => ¬ t.fst = t.snd),
          #{ξ ∈ R | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd} ≤ 1 := fun t ht => by
        have hne : t.fst ≠ t.snd := (Finset.mem_filter.1 ht).right
        by_cases hy : t.fst.snd = t.snd.snd
        · have hx : t.fst.fst ≠ t.snd.fst := fun h => hne (Prod.ext h hy)
          have hemp :
              (R.filter fun ξ => t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd) = ∅ := by
            ext ξ
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ heq
            rw [hy] at heq
            exact hx (add_right_cancel heq)
          rw [hemp, Finset.card_empty]
          exact Nat.zero_le 1
        · have hsub :
              (R.filter fun ξ => t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd) ⊆
                {(t.snd.fst - t.fst.fst) / (t.fst.snd - t.snd.snd)} := fun ξ hξ => by
            rw [Finset.mem_singleton, eq_div_iff (sub_ne_zero.2 hy)]
            linear_combination (Finset.mem_filter.1 hξ).right
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      exact (Finset.sum_le_sum hpt).trans <| by
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
          (by simp only [Finset.card_product]; ring)
    exact Nat.add_le_add hdiag hoff
  obtain ⟨ξ₀, hξ₀R, hminE⟩ := Finset.exists_min_image R E hR_ne
  have hRE : #R * E ξ₀ ≤ (#R + #B ^ 2) * #B ^ 2 := by
    have h1 : #R * E ξ₀ ≤ ∑ ξ ∈ R, E ξ :=
      (by simp : #R * E ξ₀ = ∑ _ξ ∈ R, E ξ₀).trans_le (Finset.sum_le_sum fun ξ hξ => hminE ξ hξ)
    exact (h1.trans hsum_E).trans_eq (by ring)
  have hE_cs := additiveEnergy_smul_le B ξ₀
  have hE_pos : 0 < E ξ₀ := Nat.pos_of_mul_pos_left ((by positivity : 0 < #B ^ 4).trans_le hE_cs)
  have hmul : (#R * #B ^ 2) * (#B ^ 2 * E ξ₀) ≤
      ((#R + #B ^ 2) * #(B + ξ₀ • B)) * (#B ^ 2 * E ξ₀) :=
    calc (#R * #B ^ 2) * (#B ^ 2 * E ξ₀)
        = (#R * E ξ₀) * #B ^ 4 := by ring
      _ ≤ ((#R + #B ^ 2) * #B ^ 2) * (#(B + ξ₀ • B) * E ξ₀) := Nat.mul_le_mul hRE hE_cs
      _ = ((#R + #B ^ 2) * #(B + ξ₀ • B)) * (#B ^ 2 * E ξ₀) := by ring
  exact ⟨ξ₀, hξ₀R, Nat.le_of_mul_le_mul_right hmul (by positivity)⟩

private lemma card_pow_seven_of_dyadic {F : Type u} [Field F] [DecidableEq F]
    {A₁ B : Finset F} (hBne : B.Nonempty) (hA₁ : 0 < #A₁) {M N₀ : ℕ}
    (hN₀ : ∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁))
    (h11 : #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) :
    #A₁ ^ 7 ≤ 16000 * M ^ 4 * #B ^ 3 := by
  obtain ⟨x, hxB⟩ := hBne
  have hN₀_le : N₀ ≤ #A₁ := (hN₀ x hxB).trans (Finset.card_le_card Finset.inter_subset_right)
  have hmul : #A₁ ^ 7 * #A₁ ^ 4 ≤ (16000 * M ^ 4 * #B ^ 3) * #A₁ ^ 4 :=
    calc #A₁ ^ 7 * #A₁ ^ 4 = #A₁ ^ 11 := by ring
      _ ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4 := h11
      _ ≤ 16000 * M ^ 4 * #B ^ 3 * #A₁ ^ 4 := by gcongr
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hA₁ 4)

private lemma card_pow_of_dyadic_card_one {F : Type u} [Field F] [DecidableEq F]
    {A₁ B : Finset F} (hB1 : #B = 1) (hA₁ : 0 < #A₁) {M N₀ k C : ℕ} (hAM : #A₁ ≤ M)
    (hN₀ : ∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁))
    (h11 : #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) (hC : 16000 ≤ C) :
    #A₁ ^ (7 + k) ≤ C * M ^ (6 + k) := by
  have h7 : #A₁ ^ 7 ≤ 16000 * M ^ 4 := by
    simpa [hB1] using card_pow_seven_of_dyadic (Finset.card_pos.1 (by omega)) hA₁ hN₀ h11
  have hM1 : 1 ≤ M := hA₁.trans_le hAM
  calc #A₁ ^ (7 + k) = #A₁ ^ 7 * #A₁ ^ k := pow_add _ _ _
    _ ≤ (16000 * M ^ 4) * M ^ k := Nat.mul_le_mul h7 (Nat.pow_le_pow_left hAM k)
    _ ≤ (C * M ^ 4 * M ^ k) * M ^ 2 :=
        (by gcongr : 16000 * M ^ 4 * M ^ k ≤ C * M ^ 4 * M ^ k).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
    _ = C * M ^ (6 + k) := by rw [show 6 + k = 4 + k + 2 by omega, pow_add, pow_add]; ring

private lemma card_pow_fourteen_of_slope {F : Type u} [Field F] [DecidableEq F]
    {A₁ B : Finset F} (hBA : B ⊆ A₁) (h0 : (0 : F) ∉ A₁) {M N₀ C : ℕ}
    (hM : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M) (hN₀ : ∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁))
    (hN₀_pos : 0 < N₀) (h11 : #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4)
    {ξ : F} (hξ : ξ ∈ ratioSet B) (hB3 : #B ^ 3 ≤ C * M * #(B + ξ • B)) :
    #A₁ ^ 14 ≤ 432000 * C * M ^ 13 := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, hξeq⟩ := mem_ratioSet.1 hξ
  have hslope := katz_shen_slope_bound hBA h0 hM hN₀ ha hb hc hd hcd
  rw [hξeq] at hslope
  have hmul : #A₁ ^ 14 * N₀ ^ 4 ≤ (432000 * C * M ^ 13) * N₀ ^ 4 :=
    calc #A₁ ^ 14 * N₀ ^ 4 = #A₁ ^ 11 * (#A₁ ^ 3 * N₀ ^ 4) := by ring
      _ ≤ (16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) := Nat.mul_le_mul_right _ h11
      _ ≤ (16000 * M ^ 4 * (C * M * #(B + ξ • B)) * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) := by gcongr
      _ = 16000 * C * M ^ 5 * (#A₁ ^ 3 * N₀ ^ 4 * #(B + ξ • B)) * N₀ ^ 4 := by ring
      _ ≤ 16000 * C * M ^ 5 * (27 * M ^ 8) * N₀ ^ 4 := by gcongr
      _ = (432000 * C * M ^ 13) * N₀ ^ 4 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hN₀_pos 4)

private lemma card_cube_le_of_add_notMem_ratioSet {F : Type u} [Field F] [DecidableEq F]
    {B : Finset F} {ξ₁ ξ₂ : F} (hsum_out : ξ₁ + ξ₂ ∉ ratioSet B) :
    #B ^ 3 ≤ 8 * #(B + ξ₁ • B) * #(B + ξ₂ • B) := by
  obtain ⟨B', hB'B, hB'card, hB'bd⟩ := petridis_katz_shen_subset_add B (ξ₁ • B) (ξ₂ • B) 1 2
  have hinj : #B' ^ 2 ≤ #(B' + ξ₁ • B + ξ₂ • B) := by
    rw [sq, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun q : F × F => q.fst + (ξ₁ + ξ₂) * q.snd) ?_ ?_
    · intro q hq
      rcases Finset.mem_product.1 hq with ⟨hq1, hq2⟩
      dsimp only
      rw [show q.fst + (ξ₁ + ξ₂) * q.snd = q.fst + ξ₁ * q.snd + ξ₂ * q.snd by ring]
      exact Finset.add_mem_add
        (Finset.add_mem_add hq1 (Finset.mem_smul_finset.2 ⟨q.snd, hB'B hq2, rfl⟩))
        (Finset.mem_smul_finset.2 ⟨q.snd, hB'B hq2, rfl⟩)
    · intro q₁ hq₁ q₂ hq₂ heq
      dsimp only at heq
      have hy : q₁.snd = q₂.snd := by_contra fun hne => hsum_out <| by
        refine mem_ratioSet.2 ⟨q₁.fst, hB'B (Finset.mem_product.1 hq₁).left,
          q₂.fst, hB'B (Finset.mem_product.1 hq₂).left,
          q₂.snd, hB'B (Finset.mem_product.1 hq₂).right,
          q₁.snd, hB'B (Finset.mem_product.1 hq₁).right, Ne.symm hne, ?_⟩
        rw [div_eq_iff (sub_ne_zero.2 (Ne.symm hne))]
        linear_combination heq
      have hx : q₁.fst = q₂.fst := by
        rw [hy] at heq
        linear_combination heq
      exact Prod.ext hx hy
  rw [one_mul] at hB'bd
  have hB'bd' : #B * #(B' + ξ₁ • B + ξ₂ • B) ≤ 2 * #(B + ξ₁ • B) * #(B + ξ₂ • B) :=
    hB'bd.trans (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.add_subset_add_right hB'B)))
  calc #B ^ 3 = #B ^ 2 * #B := by ring
    _ ≤ (2 * #B') ^ 2 * #B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    _ = 4 * (#B' ^ 2 * #B) := by ring
    _ ≤ 4 * (#(B' + ξ₁ • B + ξ₂ • B) * #B) := by gcongr
    _ = 4 * (#B * #(B' + ξ₁ • B + ξ₂ • B)) := by ring
    _ ≤ 4 * (2 * #(B + ξ₁ • B) * #(B + ξ₂ • B)) := Nat.mul_le_mul_left 4 hB'bd'
    _ = 8 * #(B + ξ₁ • B) * #(B + ξ₂ • B) := by ring

private lemma card_cube_le_of_mul_notMem_ratioSet {F : Type u} [Field F] [DecidableEq F]
    {B : Finset F} {ξ₁ ξ₂ : F} (hξ₁0 : ξ₁ ≠ 0) (hprod_out : ξ₁ * ξ₂ ∉ ratioSet B) :
    #B ^ 3 ≤ #(B + (-ξ₁) • B) * #(B + (-ξ₂) • B) := by
  have htri := Finset.ruzsa_triangle_inequality_add_sub_add (ξ₂ • B) B (-(ξ₁⁻¹ • B))
  have hinj : #B ^ 2 ≤ #(ξ₂ • B + -(ξ₁⁻¹ • B)) := by
    rw [sq, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn
      (fun q : F × F => ξ₂ * q.snd + -(ξ₁⁻¹ * q.fst)) (fun q hq =>
        Finset.add_mem_add
          (Finset.mem_smul_finset.2 ⟨q.snd, (Finset.mem_product.1 hq).right, rfl⟩)
          (Finset.neg_mem_neg
            (Finset.mem_smul_finset.2 ⟨q.fst, (Finset.mem_product.1 hq).left, rfl⟩)))
      fun q₁ hq₁ q₂ hq₂ heq => ?_
    dsimp only at heq
    have hy : q₁.snd = q₂.snd := by_contra fun hne => hprod_out <| by
      refine mem_ratioSet.2 ⟨q₁.fst, (Finset.mem_product.1 hq₁).left,
        q₂.fst, (Finset.mem_product.1 hq₂).left,
        q₁.snd, (Finset.mem_product.1 hq₁).right,
        q₂.snd, (Finset.mem_product.1 hq₂).right, hne, ?_⟩
      rw [div_eq_iff (sub_ne_zero.2 hne)]
      have hmul := congrArg (ξ₁ * ·) heq
      have hinv : ξ₁ * ξ₁⁻¹ = 1 := mul_inv_cancel₀ hξ₁0
      linear_combination -(q₁.fst - q₂.fst) * hinv - hmul
    exact Prod.ext
      (mul_left_cancel₀ (inv_ne_zero hξ₁0) (neg_injective (add_left_cancel (hy ▸ heq)))) hy
  have hterm1 : #(B + -(ξ₁⁻¹ • B)) = #(B + (-ξ₁) • B) := by
    rw [← Finset.card_smul_finset₀ (neg_ne_zero.2 hξ₁0), smul_add, Finset.smul_finset_neg,
      smul_smul, neg_mul, mul_inv_cancel₀ hξ₁0,
      show -((-1 : F) • B) = B by rw [Finset.neg_smul_finset, one_smul, neg_neg], add_comm]
  have hterm2 : #(B - ξ₂ • B) = #(B + (-ξ₂) • B) := by
    rw [sub_eq_add_neg, ← Finset.neg_smul_finset]
  rw [hterm1, hterm2] at htri
  exact ((show #B ^ 3 = #B * #B ^ 2 by ring) ▸ Nat.mul_le_mul_left #B hinj).trans
    (htri.trans_eq (mul_comm _ _))

private lemma pos_of_dyadic_h11 {a M b N₀ : ℕ} (ha : 0 < a)
    (h11 : a ^ 11 ≤ 16000 * M ^ 4 * b ^ 3 * N₀ ^ 4) : 0 < N₀ :=
  Nat.pos_of_ne_zero fun h => by
    rw [h, zero_pow (by decide), mul_zero] at h11
    have : 0 < a ^ 11 := pow_pos ha 11
    omega

/-- Shared all-field Step 4 consequence from `exists_mem_ratioSet_card_add_smul_ge`. -/
private lemma katz_shen_ratioSet_energy_branch {F : Type u} [Field F] [DecidableEq F]
    {A₁ B : Finset F} (hBA : B ⊆ A₁) (hB2 : 2 ≤ #B) (h0 : (0 : F) ∉ A₁) {M N₀ : ℕ}
    (hM_add : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M) (hAM : #A₁ ≤ M)
    (hN₀ : ∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁))
    (h11 : #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) :
    #A₁ ^ 14 ≤ 864000 * M ^ 13 ∨ #(ratioSet B) * #A₁ ^ 11 ≤ 864000 * M ^ 12 := by
  have hA_pos : 0 < #A₁ := (show 0 < #B by omega).trans_le (Finset.card_le_card hBA)
  have hN₀_pos : 0 < N₀ := pos_of_dyadic_h11 hA_pos h11
  obtain ⟨ξ₀, hξ₀R, hξ₀bd⟩ := exists_mem_ratioSet_card_add_smul_ge hB2
  set R := ratioSet B
  by_cases hcmp : #B ^ 2 ≤ #R
  · left
    have hB2_le : #B ^ 2 ≤ 2 * #(B + ξ₀ • B) := by
      have h1 : #R * #B ^ 2 ≤ (2 * #R) * #(B + ξ₀ • B) :=
        hξ₀bd.trans (Nat.mul_le_mul_right _ (by omega))
      exact Nat.le_of_mul_le_mul_left (by simpa [mul_assoc, mul_left_comm] using h1)
        (Finset.card_pos.2 ⟨_, hξ₀R⟩)
    have hB_le_M : #B ≤ M := (Finset.card_le_card hBA).trans hAM
    have hB3_le : #B ^ 3 ≤ 2 * M * #(B + ξ₀ • B) :=
      calc #B ^ 3 = #B * #B ^ 2 := by ring
        _ ≤ M * (2 * #(B + ξ₀ • B)) := Nat.mul_le_mul hB_le_M hB2_le
        _ = 2 * M * #(B + ξ₀ • B) := by ring
    exact card_pow_fourteen_of_slope hBA h0 hM_add hN₀ hN₀_pos h11 hξ₀R hB3_le
  · right
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, rfl⟩ := mem_ratioSet.1 hξ₀R
    have hslope := katz_shen_slope_bound hBA h0 hM_add hN₀ ha hb hc hd hcd
    have hR_le : #R ≤ 2 * #(B + ((a - b) / (c - d)) • B) := by
      have h1 : #R * #B ^ 2 ≤ (2 * #(B + ((a - b) / (c - d)) • B)) * #B ^ 2 := by
        calc #R * #B ^ 2 ≤ (2 * #B ^ 2) * #(B + ((a - b) / (c - d)) • B) :=
              hξ₀bd.trans (Nat.mul_le_mul_right _ (by omega))
          _ = (2 * #(B + ((a - b) / (c - d)) • B)) * #B ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right h1 (by positivity)
    have hB_le_A : #B ≤ #A₁ := Finset.card_le_card hBA
    calc #R * #A₁ ^ 11
        ≤ (2 * #(B + ((a - b) / (c - d)) • B)) * (16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) :=
          Nat.mul_le_mul hR_le h11
      _ ≤ (2 * #(B + ((a - b) / (c - d)) • B)) * (16000 * M ^ 4 * #A₁ ^ 3 * N₀ ^ 4) := by gcongr
      _ = 32000 * M ^ 4 * (#A₁ ^ 3 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B)) := by ring
      _ ≤ 32000 * M ^ 4 * (27 * M ^ 8) := Nat.mul_le_mul_left _ hslope
      _ = 864000 * M ^ 12 := by ring

/-- Unified zero-free `ZMod p` Katz–Shen disjunction for both `A + A` (`isSub = false`) and
`A - A` (`isSub = true`). -/
private lemma katz_shen_zmod_ne_zero_core {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (h0 : (0 : ZMod p) ∉ A) (isSub : Bool) :
    let M := max (if isSub then #(A - A) else #(A + A)) (#(A * A))
    #A ^ 14 ≤ 3456000 * M ^ 13 ∨ p * #A ^ 11 ≤ 864000 * M ^ 12 := by
  intro M
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · left
    simp
  have hAM : #A ≤ M := by
    cases isSub
    · exact (A.card_le_card_add_left hAne).trans (le_max_left _ _)
    · exact (A.card_le_card_sub_left hAne).trans (le_max_left _ _)
  obtain ⟨a₀, B, _, N₀, _, ha₀_ne, hBA, hBne, hN₀, _, _, h11⟩ :=
    exists_dyadic_bucket hAne h0 (le_max_right _ _ : #(A * A) ≤ M)
  let A₁ : Finset (ZMod p) := a₀⁻¹ • A
  have hinv_ne : a₀⁻¹ ≠ 0 := inv_ne_zero ha₀_ne
  have hA₁_card : #A₁ = #A := Finset.card_smul_finset₀ hinv_ne A
  have hA₁_0 : (0 : ZMod p) ∉ A₁ := (Finset.zero_mem_smul_finset_iff hinv_ne).not.2 h0
  have hA₁_add : #(A₁ + A₁) = #(A + A) := by
    rw [← smul_add, Finset.card_smul_finset₀ hinv_ne]
  have hA₁_sub : #(A₁ - A₁) = #(A - A) := by
    rw [sub_eq_add_neg, ← Finset.smul_finset_neg, ← smul_add, ← sub_eq_add_neg,
      Finset.card_smul_finset₀ hinv_ne]
  have hM_cond : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M := by
    cases isSub
    · exact Or.inl (hA₁_add.le.trans (le_max_left _ _))
    · exact Or.inr (hA₁_sub.le.trans (le_max_left _ _))
  have hA₁M : #A₁ ≤ M := hA₁_card ▸ hAM
  rw [← hA₁_card]
  by_cases hB1 : #B = 1
  · exact Or.inl <| card_pow_of_dyadic_card_one (k := 7) hB1 (hA₁_card ▸ hAne.card_pos) hA₁M
      hN₀ h11 (by decide)
  · have hB2 : 2 ≤ #B := Nat.lt_of_le_of_ne hBne.card_pos (Ne.symm hB1)
    by_cases hRuniv : ratioSet B = Finset.univ
    · rcases katz_shen_ratioSet_energy_branch hBA hB2 hA₁_0 hM_cond hA₁M hN₀ h11 with hL | hR
      · exact Or.inl (hL.trans (Nat.mul_le_mul_right _ (by decide)))
      · rw [hRuniv, Finset.card_univ, ZMod.card] at hR
        exact Or.inr hR
    · left
      have hex_out : ∃ k : ℕ, (k : ZMod p) ∉ ratioSet B := by
        have hne : ∃ z : ZMod p, z ∉ ratioSet B := by_contra fun hall => by
          push Not at hall
          exact hRuniv (Finset.eq_univ_iff_forall.2 hall)
        obtain ⟨z, hz⟩ := hne
        exact ⟨z.val, by simpa [ZMod.natCast_zmod_val] using hz⟩
      classical
      let k := Nat.find hex_out
      have hk_out : (k : ZMod p) ∉ ratioSet B := Nat.find_spec hex_out
      have hk_pos : 1 ≤ k := by_contra fun h0k => by
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.cast_zero] at hk_out
        exact hk_out (zero_mem_ratioSet hB2)
      let ξ₀ : ZMod p := ((k - 1 : ℕ) : ZMod p)
      have hξ₀_in : ξ₀ ∈ ratioSet B := not_not.1 (Nat.find_min hex_out (show k - 1 < k by omega))
      have hξ₀_next : ξ₀ + 1 ∉ ratioSet B := by
        have heq : ξ₀ + 1 = (k : ZMod p) := by
          dsimp only [ξ₀]
          rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, Nat.sub_add_cancel hk_pos]
        rwa [heq]
      have hN₀_pos : 0 < N₀ := pos_of_dyadic_h11 (hA₁_card ▸ hAne.card_pos) h11
      cases isSub
      · have hB3 := card_cube_le_of_add_notMem_ratioSet (ξ₁ := (1 : ZMod p)) (ξ₂ := ξ₀)
          (by rwa [add_comm])
        rw [one_smul] at hB3
        have hBB : #(B + B) ≤ M :=
          (Finset.card_le_card (Finset.add_subset_add hBA hBA)).trans
            (hA₁_add.le.trans (le_max_left _ _))
        exact card_pow_fourteen_of_slope hBA hA₁_0 hM_cond hN₀ hN₀_pos h11 hξ₀_in
          (hB3.trans (by gcongr))
      · have hneg_out : (-1 : ZMod p) + (-ξ₀) ∉ ratioSet B := fun h => hξ₀_next <| by
          have := neg_mem_ratioSet h
          simpa [add_comm] using this
        have hB3 := card_cube_le_of_add_notMem_ratioSet hneg_out
        have hBB : #(B + (-1 : ZMod p) • B) ≤ M := by
          rw [Finset.neg_smul_finset, one_smul, ← sub_eq_add_neg]
          exact (Finset.card_le_card (Finset.sub_subset_sub hBA hBA)).trans
            (hA₁_sub.le.trans (le_max_left _ _))
        exact card_pow_fourteen_of_slope hBA hA₁_0 hM_cond hN₀ hN₀_pos h11
          (neg_mem_ratioSet hξ₀_in) (hB3.trans (by gcongr))

private lemma katz_shen_zmod_all_core {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (isSub : Bool) :
    let M := max (if isSub then #(A - A) else #(A + A)) (#(A * A))
    (#A ^ 14 ≤ 6000000 * M ^ 13 ∨ p * #A ^ 11 ≤ 1500000 * M ^ 12) ∧
      min (#A ^ 14) (p * #A ^ 12) ≤ 6000000 * M ^ 13 := by
  intro M
  have hAM : #A ≤ M := by
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact Nat.zero_le _
    · cases isSub
      · exact (A.card_le_card_add_left hAne).trans (le_max_left _ _)
      · exact (A.card_le_card_sub_left hAne).trans (le_max_left _ _)
  have hdisj : #A ^ 14 ≤ 6000000 * M ^ 13 ∨ p * #A ^ 11 ≤ 1500000 * M ^ 12 := by
    by_cases hsmall : #A ≤ 28
    · left
      calc #A ^ 14 = #A * #A ^ 13 := by ring
        _ ≤ 28 * M ^ 13 := Nat.mul_le_mul hsmall (Nat.pow_le_pow_left hAM 13)
        _ ≤ 6000000 * M ^ 13 := Nat.mul_le_mul_right _ (by decide)
    · let A₀ := A.erase 0
      have hsub : A₀ ⊆ A := Finset.erase_subset 0 A
      have hM₀ : max (if isSub then #(A₀ - A₀) else #(A₀ + A₀)) (#(A₀ * A₀)) ≤ M := by
        refine max_le ?_ ((Finset.card_le_card (Finset.mul_subset_mul hsub hsub)).trans
          (le_max_right _ _))
        cases isSub
        · exact (Finset.card_le_card (Finset.add_subset_add hsub hsub)).trans (le_max_left _ _)
        · exact (Finset.card_le_card (Finset.sub_subset_sub hsub hsub)).trans (le_max_left _ _)
      have hpred : #A - 1 ≤ #A₀ := Finset.pred_card_le_card_erase
      have h2829 : 28 * #A ≤ 29 * #A₀ := by omega
      rcases katz_shen_zmod_ne_zero_core A₀ (Finset.notMem_erase 0 A) isSub with h1 | h2
      · left
        have h1' : 1 * #A₀ ^ 14 ≤ 3456000 * M ^ 13 := by
          simpa [one_mul] using h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 13))
        simpa [one_mul] using
          pow_rescale_le (by decide : 0 < 28) h2829 h1'
            (by decide : 29 ^ 14 * 3456000 ≤ 6000000 * 28 ^ 14)
      · right
        have h2' : p * #A₀ ^ 11 ≤ 864000 * M ^ 12 :=
          h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 12))
        exact pow_rescale_le (by decide : 0 < 28) h2829 h2'
          (by decide : 29 ^ 11 * 864000 ≤ 1500000 * 28 ^ 11)
  refine ⟨hdisj, ?_⟩
  rcases hdisj with h1 | h2
  · exact (min_le_left _ _).trans h1
  · refine (min_le_right _ _).trans ?_
    calc p * #A ^ 12 = (p * #A ^ 11) * #A := by ring
      _ ≤ (1500000 * M ^ 12) * M := Nat.mul_le_mul h2 hAM
      _ = 1500000 * M ^ 13 := by ring
      _ ≤ 6000000 * M ^ 13 := Nat.mul_le_mul_right _ (by decide)

/-- **Unrestricted log-free Katz–Shen sum–product theorem in `ZMod p`**. -/
theorem katz_shen_sum_product {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (#A ^ 14 ≤ 6000000 * max (#(A + A)) (#(A * A)) ^ 13 ∨
      p * #A ^ 11 ≤ 1500000 * max (#(A + A)) (#(A * A)) ^ 12) ∧
      min (#A ^ 14) (p * #A ^ 12) ≤ 6000000 * max (#(A + A)) (#(A * A)) ^ 13 := by
  simpa using katz_shen_zmod_all_core A false

/-- **Difference-product Katz–Shen theorem in `ZMod p`**. -/
theorem katz_shen_diff_product {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (#A ^ 14 ≤ 6000000 * max (#(A - A)) (#(A * A)) ^ 13 ∨
      p * #A ^ 11 ≤ 1500000 * max (#(A - A)) (#(A * A)) ^ 12) ∧
      min (#A ^ 14) (p * #A ^ 12) ≤ 6000000 * max (#(A - A)) (#(A * A)) ^ 13 := by
  simpa using katz_shen_zmod_all_core A true

/-- **Explicit `14 / 13` sum–product growth in `ZMod p`** in the Katz–Shen small-set regime
`#A ^ 25 ≤ p ^ 13` and the Garaev large-set regime `p ^ 13 ≤ #A ^ 24 ∧ #A ^ 15 ≤ p ^ 13`
(leaving the narrow intermediate gap `p ^ (13 / 25) < #A < p ^ (13 / 24)` uncovered at exponent
`14 / 13`; see `sum_product_pow_fifteen_le` for seamless all-scale coverage up to `#A ^ 8 ≤ p ^ 7`
at exponent `15 / 14`). -/
theorem katz_shen_pow_fourteen_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (hreg : #A ^ 25 ≤ p ^ 13 ∨ (p ^ 13 ≤ #A ^ 24 ∧ #A ^ 15 ≤ p ^ 13)) :
    #A ^ 14 ≤ 6000000 * max (#(A + A)) (#(A * A)) ^ 13 := by
  set M := max (#(A + A)) (#(A * A))
  have hpow_elim : ∀ {k a b c : ℕ}, k ≠ 0 → a + 13 * b = 14 * k →
      #A ^ a ≤ p ^ 13 → p * #A ^ b ≤ c * M ^ k → c ^ 13 ≤ 6000000 ^ k →
      #A ^ 14 ≤ 6000000 * M ^ 13 := by
    intro k a b c hk hab ha hpb hc
    have h1 : (#A ^ 14) ^ k ≤ (6000000 * M ^ 13) ^ k :=
      calc (#A ^ 14) ^ k = #A ^ a * (#A ^ b) ^ 13 := by
            rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm b 13, hab]
        _ ≤ p ^ 13 * (#A ^ b) ^ 13 := Nat.mul_le_mul_right _ ha
        _ = (p * #A ^ b) ^ 13 := (mul_pow _ _ _).symm
        _ ≤ (c * M ^ k) ^ 13 := Nat.pow_le_pow_left hpb 13
        _ = c ^ 13 * M ^ (13 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 13]
        _ ≤ 6000000 ^ k * M ^ (13 * k) := Nat.mul_le_mul_right _ hc
        _ = (6000000 * M ^ 13) ^ k := by rw [mul_pow, ← pow_mul]
    exact le_of_pow_le_pow_left₀ hk (Nat.zero_le _) h1
  rcases hreg with hsmall | ⟨hmid1, hmid2⟩
  · rcases (katz_shen_sum_product A).left with h1 | h2
    · exact h1
    · exact hpow_elim (k := 12) (a := 25) (b := 11) (by decide) (by decide) hsmall h2 (by decide)
  · have hgar := garaev_sum_product_all (ZMod p) A
    rw [ZMod.card] at hgar
    have hSP : #(A + A) * #(A * A) ≤ M ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    rcases hgar with hg1 | hg2
    · have h1 : p * #A ^ 1 ≤ 3 * M ^ 2 := by
        simpa [pow_one, mul_assoc] using
          hg1.trans (by simpa [mul_assoc] using Nat.mul_le_mul_left 3 hSP)
      exact hpow_elim (k := 2) (a := 15) (b := 1) (by decide) (by decide) hmid2 h1 (by decide)
    · rcases Nat.eq_zero_or_pos #A with hA0 | hApos
      · simp [hA0]
      have h2 : #A ^ 4 ≤ 9 * p * M ^ 2 :=
        hg2.trans (by simpa [mul_assoc] using Nat.mul_le_mul_left (9 * p) hSP)
      have hpow2 : (#A ^ 14) ^ 2 * #A ^ 24 ≤ (6000000 * M ^ 13) ^ 2 * #A ^ 24 :=
        calc (#A ^ 14) ^ 2 * #A ^ 24 = (#A ^ 4) ^ 13 := by ring
          _ ≤ (9 * p * M ^ 2) ^ 13 := Nat.pow_le_pow_left h2 13
          _ = 9 ^ 13 * p ^ 13 * M ^ 26 := by ring
          _ ≤ 9 ^ 13 * #A ^ 24 * M ^ 26 := by gcongr
          _ = 9 ^ 13 * M ^ 26 * #A ^ 24 := by ring
          _ ≤ (6000000 ^ 2 * M ^ 26) * #A ^ 24 := by
              have hconst : 9 ^ 13 ≤ 6000000 ^ 2 := by decide
              gcongr
          _ = (6000000 * M ^ 13) ^ 2 * #A ^ 24 := by ring
      exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _)
        (Nat.le_of_mul_le_mul_right hpow2 (by positivity))

/-- **Seamless unified `15 / 14` sum–product theorem across `#A ^ 8 ≤ p ^ 7`**. -/
theorem sum_product_pow_fifteen_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (hA : #A ^ 8 ≤ p ^ 7) :
    #A ^ 15 ≤ 13500000 * max (#(A + A)) (#(A * A)) ^ 14 := by
  have hp : p.Prime := Fact.out
  set M := max (#(A + A)) (#(A * A))
  have hAM : #A ≤ M := by
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact Nat.zero_le _
    · exact (A.card_le_card_add_left hAne).trans (le_max_left _ _)
  rcases (katz_shen_sum_product A).left with h1 | h2
  · calc #A ^ 15 = #A ^ 14 * #A := by ring
      _ ≤ (6000000 * M ^ 13) * M := Nat.mul_le_mul h1 hAM
      _ = 6000000 * M ^ 14 := by ring
      _ ≤ 13500000 * M ^ 14 := Nat.mul_le_mul_right _ (by decide)
  · have hgar := garaev_sum_product_all (ZMod p) A
    rw [ZMod.card] at hgar
    have hSP : #(A + A) * #(A * A) ≤ M ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    rcases hgar with hg1 | hg2
    · have h1 : p * #A ≤ 3 * M ^ 2 :=
        hg1.trans (by simpa [mul_assoc] using Nat.mul_le_mul_left 3 hSP)
      have h7 := Nat.pow_le_pow_left h1 7
      calc #A ^ 15 = #A ^ 8 * #A ^ 7 := by ring
        _ ≤ p ^ 7 * #A ^ 7 := Nat.mul_le_mul_right _ hA
        _ = (p * #A) ^ 7 := by ring
        _ ≤ (3 * M ^ 2) ^ 7 := h7
        _ = 2187 * M ^ 14 := by ring
        _ ≤ 13500000 * M ^ 14 := Nat.mul_le_mul_right _ (by decide)
    · have h2' : #A ^ 4 ≤ 9 * p * M ^ 2 :=
        hg2.trans (by simpa [mul_assoc] using Nat.mul_le_mul_left (9 * p) hSP)
      have hmul : #A ^ 15 * p ≤ (13500000 * M ^ 14) * p :=
        calc #A ^ 15 * p = #A ^ 4 * (p * #A ^ 11) := by ring
          _ ≤ (9 * p * M ^ 2) * (1500000 * M ^ 12) := Nat.mul_le_mul h2' h2
          _ = (13500000 * M ^ 14) * p := by ring
      exact Nat.le_of_mul_le_mul_right hmul hp.pos

private lemma zero_mem_of_max_card_add_mul_eq {F : Type u} [Field F] [DecidableEq F]
    {A : Finset F} (hA2 : 2 ≤ #A) (hAdd_eq : #(A + A) = #A) (hMul_le : #(A * A) ≤ #A) :
    (0 : F) ∈ A := by
  by_contra h0not
  obtain ⟨u, huA⟩ := Finset.card_pos.1 (by omega : 0 < #A)
  have hu0 : u ≠ 0 := fun h => h0not (h ▸ huA)
  let G : Finset F := u⁻¹ • A
  have hinv_ne : u⁻¹ ≠ 0 := inv_ne_zero hu0
  have hG_card : #G = #A := Finset.card_smul_finset₀ hinv_ne A
  have h1G : (1 : F) ∈ G := Finset.mem_smul_finset.2 ⟨u, huA, inv_mul_cancel₀ hu0⟩
  have h0G : (0 : F) ∉ G := (Finset.zero_mem_smul_finset_iff hinv_ne).not.2 h0not
  have hG_add : #(G + G) = #G := by
    rw [← smul_add, Finset.card_smul_finset₀ hinv_ne, hAdd_eq, hG_card]
  have hG_mul : #(G * G) ≤ #G := by
    rw [smul_mul_smul_comm, Finset.card_smul_finset₀ (mul_ne_zero hinv_ne hinv_ne), hG_card]
    exact hMul_le
  have hGG_eq : G * G = G := (Finset.eq_of_subset_of_card_le
    (fun x hx => by simpa using Finset.mul_mem_mul h1G hx) hG_mul).symm
  have hadd_trans (g : F) (hg : g ∈ G) : G.image (g + ·) = G + G :=
    Finset.eq_of_subset_of_card_le (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact Finset.add_mem_add hg hx)
      (by rw [Finset.card_image_of_injective G (add_right_injective g), hG_add])
  let H : Finset F := G.image fun g => g - 1
  have hH_card : #H = #G := Finset.card_image_of_injective G sub_left_injective
  have hH_mem (x : F) : x ∈ H ↔ 1 + x ∈ G := by
    simp only [H, Finset.mem_image]
    exact ⟨fun ⟨g, hg, hEq⟩ => (show 1 + x = g by linear_combination -hEq) ▸ hg,
      fun h => ⟨1 + x, h, add_sub_cancel_left 1 x⟩⟩
  have hH_add (x y : F) (hx : x ∈ H) (hy : y ∈ H) : x + y ∈ H := by
    rw [hH_mem] at hx hy ⊢
    have hmem : (1 + x) + (1 + y) ∈ G.image (1 + ·) :=
      hadd_trans 1 h1G ▸ Finset.add_mem_add hx hy
    obtain ⟨g, hgG, hgEq⟩ := Finset.mem_image.1 hmem
    exact (show 1 + (x + y) = g by linear_combination -hgEq) ▸ hgG
  have hH_neg (x : F) (hx : x ∈ H) : -x ∈ H := by
    rw [hH_mem] at hx ⊢
    have hmem : (1 : F) + 1 ∈ G.image ((1 + x) + ·) :=
      hadd_trans (1 + x) hx ▸ Finset.add_mem_add h1G h1G
    obtain ⟨g, hgG, hgEq⟩ := Finset.mem_image.1 hmem
    exact (show 1 + (-x) = g by linear_combination -hgEq) ▸ hgG
  have hH_mul_mem (k h : F) (hk : k ∈ H) (hh : h ∈ H) : k * h ∈ H := by
    have hprod : (1 + k) * (1 + h) ∈ G := hGG_eq ▸
      Finset.mul_mem_mul ((hH_mem k).1 hk) ((hH_mem h).1 hh)
    have hsumH : k + h + k * h ∈ H := (hH_mem _).2 <|
      (show 1 + (k + h + k * h) = (1 + k) * (1 + h) by ring) ▸ hprod
    have hres := hH_add _ _ hsumH (hH_neg _ (hH_add k h hk hh))
    exact (show k + h + k * h + -(k + h) = k * h by ring) ▸ hres
  obtain ⟨k, hkH, hk0⟩ := Finset.exists_mem_ne (by omega : 1 < #H) 0
  have hkH_eq : k • H = H := Finset.eq_of_subset_of_card_le
    (fun z hz => by
      obtain ⟨h, hh, rfl⟩ := Finset.mem_smul_finset.1 hz
      exact hH_mul_mem k h hkH hh)
    (by rw [Finset.card_smul_finset₀ hk0])
  obtain ⟨h₁, hh₁, heq⟩ := Finset.mem_smul_finset.1 (hkH_eq.symm ▸ hkH)
  have h1H : (1 : F) ∈ H := (mul_left_cancel₀ hk0 (by simpa using heq) : h₁ = 1) ▸ hh₁
  exact h0G (by simpa using (hH_mem (-1)).1 (hH_neg 1 h1H))

/-- **Exact subfield-coset sum–product rigidity characterization** over every field `F`. -/
theorem max_card_add_card_mul_eq_iff (F : Type u) [Field F] [DecidableEq F]
    (A : Finset F) :
    max (#(A + A)) (#(A * A)) = #A ↔
      #A ≤ 1 ∨ ∃ (K : Subfield F) (u : F), u ≠ 0 ∧ ∀ x : F, x ∈ A ↔ ∃ y : F, y ∈ K ∧ u * y = x := by
  constructor
  · intro hmax
    by_cases hle1 : #A ≤ 1
    · exact Or.inl hle1
    · right
      have hA2 : 2 ≤ #A := by omega
      have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
      have hAdd_le : #(A + A) ≤ #A := (le_max_left _ _).trans_eq hmax
      have hMul_le : #(A * A) ≤ #A := (le_max_right _ _).trans_eq hmax
      have hAdd_eq : #(A + A) = #A := le_antisymm hAdd_le (A.card_le_card_add_left hAne)
      have h0A : (0 : F) ∈ A := zero_mem_of_max_card_add_mul_eq hA2 hAdd_eq hMul_le
      obtain ⟨u, huA, hu0⟩ := Finset.exists_mem_ne (by omega : 1 < #A) 0
      let S : Finset F := u⁻¹ • A
      have hinv_ne : u⁻¹ ≠ 0 := inv_ne_zero hu0
      have hS_card : #S = #A := Finset.card_smul_finset₀ hinv_ne A
      have h0S : (0 : F) ∈ S := Finset.mem_smul_finset.2 ⟨0, h0A, mul_zero _⟩
      have h1S : (1 : F) ∈ S := Finset.mem_smul_finset.2 ⟨u, huA, inv_mul_cancel₀ hu0⟩
      have hS_add_le : #(S + S) ≤ #S := by
        rw [← smul_add, Finset.card_smul_finset₀ hinv_ne, hS_card]
        exact hAdd_le
      have hS_mul_le : #(S * S) ≤ #S := by
        rw [smul_mul_smul_comm, Finset.card_smul_finset₀ (mul_ne_zero hinv_ne hinv_ne), hS_card]
        exact hMul_le
      have hSS_add : S + S = S := (Finset.eq_of_subset_of_card_le
        (fun x hx => by simpa using Finset.add_mem_add h0S hx) hS_add_le).symm
      have hSS_mul : S * S = S := (Finset.eq_of_subset_of_card_le
        (fun x hx => by simpa using Finset.mul_mem_mul h1S hx) hS_mul_le).symm
      have hS_neg (x : F) (hx : x ∈ S) : -x ∈ S := by
        have heq : S.image (x + ·) = S := Finset.eq_of_subset_of_card_le
          (fun z hz => by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
            exact hSS_add ▸ Finset.add_mem_add hx hy)
          (by rw [Finset.card_image_of_injective S (add_right_injective x)])
        obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (heq.symm ▸ h0S)
        exact (show y = -x by linear_combination hxy) ▸ hy
      have hS_inv (x : F) (hx : x ∈ S) : x⁻¹ ∈ S := by
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero]
          exact h0S
        · have heq : x • S = S := Finset.eq_of_subset_of_card_le
            (fun z hz => by
              obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.1 hz
              exact hSS_mul ▸ Finset.mul_mem_mul hx hy)
            (by rw [Finset.card_smul_finset₀ hx0])
          obtain ⟨y, hy, hxy⟩ := Finset.mem_smul_finset.1 (heq.symm ▸ h1S)
          exact (mul_left_cancel₀ hx0 (by simpa [mul_inv_cancel₀ hx0] using hxy) : y = x⁻¹) ▸ hy
      let K : Subfield F :=
        { carrier := (S : Set F)
          zero_mem' := h0S
          one_mem' := h1S
          add_mem' := fun hx hy => hSS_add ▸ Finset.add_mem_add hx hy
          neg_mem' := fun {x} hx => hS_neg x hx
          mul_mem' := fun hx hy => hSS_mul ▸ Finset.mul_mem_mul hx hy
          inv_mem' := fun {x} hx => hS_inv x hx }
      refine ⟨K, u, hu0, fun x => ?_⟩
      change x ∈ A ↔ ∃ y : F, y ∈ S ∧ u * y = x
      constructor
      · intro hxA
        exact ⟨u⁻¹ * x, Finset.mem_smul_finset.2 ⟨x, hxA, rfl⟩,
          by rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]⟩
      · rintro ⟨y, hyS, rfl⟩
        obtain ⟨a, haA, rfl⟩ := Finset.mem_smul_finset.1 hyS
        simpa [← mul_assoc, mul_inv_cancel₀ hu0] using haA
  · rintro (hle1 | ⟨K, u, hu0, hAK⟩)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle1 with h0 | h1
      · rw [Finset.card_eq_zero.1 h0]
        simp
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
        simp
    · have hadd : A + A = A := by
        ext x
        rw [Finset.mem_add, hAK x]
        constructor
        · rintro ⟨a, ha, b, hb, rfl⟩
          obtain ⟨ya, hya, rfl⟩ := (hAK a).1 ha
          obtain ⟨yb, hyb, rfl⟩ := (hAK b).1 hb
          exact ⟨ya + yb, K.add_mem hya hyb, by ring⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨0, (hAK 0).2 ⟨0, K.zero_mem, mul_zero u⟩, u * y, (hAK _).2 ⟨y, hy, rfl⟩,
            zero_add _⟩
      have hmul : A * A = u • A := by
        ext x
        rw [Finset.mem_mul, Finset.mem_smul_finset]
        constructor
        · rintro ⟨a, ha, b, hb, rfl⟩
          obtain ⟨ya, hya, rfl⟩ := (hAK a).1 ha
          obtain ⟨yb, hyb, rfl⟩ := (hAK b).1 hb
          exact ⟨u * (ya * yb), (hAK _).2 ⟨ya * yb, K.mul_mem hya hyb, rfl⟩,
            by simp only [smul_eq_mul]; ring⟩
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨y, hy, rfl⟩ := (hAK a).1 ha
          exact ⟨u, (hAK u).2 ⟨1, K.one_mem, mul_one u⟩, u * y, (hAK _).2 ⟨y, hy, rfl⟩, rfl⟩
      rw [hadd, hmul, Finset.card_smul_finset₀ hu0, max_self]

/-- **Prime-field sum–product rigidity**: in `ZMod p`, `max (#(A + A)) (#(A * A)) = #A` iff
`#A ≤ 1 ∨ A = Finset.univ`. -/
theorem max_card_add_card_mul_eq_iff_zmod {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    max (#(A + A)) (#(A * A)) = #A ↔ #A ≤ 1 ∨ A = univ := by
  rw [max_card_add_card_mul_eq_iff (ZMod p) A]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨K, u, hu0, hAK⟩
    ext x
    simp only [Finset.mem_univ, iff_true]
    exact (hAK x).2 ⟨u⁻¹ * x, by simpa [ZMod.natCast_zmod_val] using natCast_mem K (u⁻¹ * x).val,
      by rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]⟩
  · rintro rfl
    exact ⟨⊤, 1, one_ne_zero, fun x => by simp⟩

private lemma bourgain_katz_tao_finiteField_sum_product_ne_zero (F : Type u) [Field F]
    [DecidableEq F] (A₀ : Finset F) (h0 : (0 : F) ∉ A₀) (hA₀ne : A₀.Nonempty) :
    let M₀ := max (#(A₀ + A₀)) (#(A₀ * A₀))
    #A₀ ^ 25 ≤ 1492992000 * M₀ ^ 24 ∨
      ∃ (K : Subfield F) (B₀ : Finset F) (u v : F),
        (K : Set F).Finite ∧
        u ≠ 0 ∧ B₀ ⊆ A₀ ∧ (∀ x ∈ B₀, ∃ y : F, y ∈ K ∧ x = u * y + v) ∧
        (K : Set F).ncard * #A₀ ^ 11 ≤ 864000 * M₀ ^ 12 ∧
        #A₀ ^ 7 ≤ 16000 * M₀ ^ 4 * #B₀ ^ 3 := by
  intro M₀
  have hA₀M₀ : #A₀ ≤ M₀ := (A₀.card_le_card_add_left hA₀ne).trans (le_max_left _ _)
  obtain ⟨a₀, B, j, N₀, _, ha₀_ne, hBA, hBne, hN₀, h2j_N₀, hcube, h11⟩ :=
    exists_dyadic_bucket hA₀ne h0 (le_max_right _ _ : #(A₀ * A₀) ≤ M₀)
  let A₁ : Finset F := a₀⁻¹ • A₀
  have hinv_ne : a₀⁻¹ ≠ 0 := inv_ne_zero ha₀_ne
  have hA₁_card : #A₁ = #A₀ := Finset.card_smul_finset₀ hinv_ne A₀
  have hA₁_0 : (0 : F) ∉ A₁ := (Finset.zero_mem_smul_finset_iff hinv_ne).not.2 h0
  have hA₁_add : #(A₁ + A₁) = #(A₀ + A₀) := by
    rw [← smul_add, Finset.card_smul_finset₀ hinv_ne]
  have hM_cond : #(A₁ + A₁) ≤ M₀ ∨ #(A₁ - A₁) ≤ M₀ := Or.inl (hA₁_add.le.trans (le_max_left _ _))
  have hA₁M₀ : #A₁ ≤ M₀ := hA₁_card ▸ hA₀M₀
  have hN₀_pos : 0 < N₀ := pos_of_dyadic_h11 (hA₁_card ▸ hA₀ne.card_pos) h11
  by_cases hB1 : #B = 1
  · exact Or.inl <| hA₁_card ▸ card_pow_of_dyadic_card_one (k := 18) hB1
      (hA₁_card ▸ hA₀ne.card_pos) hA₁M₀ hN₀ h11 (by decide)
  · have hB2 : 2 ≤ #B := Nat.lt_of_le_of_ne hBne.card_pos (Ne.symm hB1)
    let Q : Finset F := ratioSet B
    have hfinish_B3 (ξ₁ ξ₂ : F) (hξ₁ : ξ₁ ∈ Q) (hξ₂ : ξ₂ ∈ Q)
        (hB3 : #B ^ 3 ≤ 8 * #(B + ξ₁ • B) * #(B + ξ₂ • B)) :
        #A₀ ^ 25 ≤ 1492992000 * M₀ ^ 24 := by
      obtain ⟨a₁, ha₁, b₁, hb₁, c₁, hc₁, d₁, hd₁, hcd₁, hq₁⟩ := mem_ratioSet.1 hξ₁
      obtain ⟨a₂, ha₂, b₂, hb₂, c₂, hc₂, d₂, hd₂, hcd₂, hq₂⟩ := mem_ratioSet.1 hξ₂
      have hs1 := hq₁ ▸ katz_shen_slope_bound hBA hA₁_0 hM_cond hN₀ ha₁ hb₁ hc₁ hd₁ hcd₁
      have hs2 := hq₂ ▸ katz_shen_slope_bound hBA hA₁_0 hM_cond hN₀ ha₂ hb₂ hc₂ hd₂ hcd₂
      have hmul : #A₁ ^ 25 * N₀ ^ 8 ≤ (1492992000 * M₀ ^ 24) * N₀ ^ 8 :=
        calc #A₁ ^ 25 * N₀ ^ 8
            = #A₁ ^ 3 * (#A₁ ^ 2) ^ 8 * (#A₁ ^ 3 * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) := by ring
          _ ≤ (1000 * #B ^ 3 * 2 ^ (4 * j)) * (#A₁ ^ 2) ^ 8 * (#A₁ ^ 3 * N₀ ^ 4) *
                (#A₁ ^ 3 * N₀ ^ 4) := by gcongr
          _ ≤ (1000 * (8 * #(B + ξ₁ • B) * #(B + ξ₂ • B)) * 2 ^ (8 * j)) * (#A₁ ^ 2) ^ 8 *
                (#A₁ ^ 3 * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) := by
              have h2j_le : 2 ^ (4 * j) ≤ 2 ^ (8 * j) := Nat.pow_le_pow_right (by decide) (by omega)
              gcongr
          _ = 8000 * (2 ^ j * #A₁ ^ 2) ^ 8 *
                (#A₁ ^ 3 * N₀ ^ 4 * #(B + ξ₁ • B)) * (#A₁ ^ 3 * N₀ ^ 4 * #(B + ξ₂ • B)) := by
              rw [mul_pow, ← pow_mul, mul_comm 8 j]
              ring
          _ ≤ 8000 * (2 * M₀ * N₀) ^ 8 * (27 * M₀ ^ 8) * (27 * M₀ ^ 8) := by
              have h2j8 := Nat.pow_le_pow_left h2j_N₀ 8
              gcongr
          _ = (1492992000 * M₀ ^ 24) * N₀ ^ 8 := by ring
      exact hA₁_card ▸ Nat.le_of_mul_le_mul_right hmul (by positivity)
    by_cases hadd_closed : ∀ ξ₁ ∈ Q, ∀ ξ₂ ∈ Q, ξ₁ + ξ₂ ∈ Q
    · by_cases hmul_closed : ∀ ξ₁ ∈ Q, ∀ ξ₂ ∈ Q, ξ₁ * ξ₂ ∈ Q
      · let K : Subfield F :=
          { carrier := (Q : Set F)
            zero_mem' := zero_mem_ratioSet hB2
            one_mem' := one_mem_ratioSet hB2
            add_mem' := fun hx hy => hadd_closed _ hx _ hy
            neg_mem' := fun hx => neg_mem_ratioSet hx
            mul_mem' := fun hx hy => hmul_closed _ hx _ hy
            inv_mem' := fun {x} hx => by
              by_cases hx0 : x = 0
              · rw [hx0, inv_zero]
                exact zero_mem_ratioSet hB2
              · exact inv_mem_ratioSet hx hx0 }
        rcases katz_shen_ratioSet_energy_branch hBA hB2 hA₁_0 hM_cond hA₁M₀ hN₀ h11 with hL | hR
        · left
          rw [← hA₁_card]
          calc #A₁ ^ 25 = #A₁ ^ 14 * #A₁ ^ 11 := by ring
            _ ≤ (864000 * M₀ ^ 13) * M₀ ^ 11 := Nat.mul_le_mul hL (Nat.pow_le_pow_left hA₁M₀ 11)
            _ = 864000 * M₀ ^ 24 := by ring
            _ ≤ 1492992000 * M₀ ^ 24 := Nat.mul_le_mul_right _ (by decide)
        · right
          obtain ⟨c₀, hc₀B, d₀, hd₀B, hcd₀⟩ := Finset.one_lt_card.1 (by omega : 1 < #B)
          let B₀ : Finset F := a₀ • B
          have hB₀_sub : B₀ ⊆ A₀ := fun z hz => by
            obtain ⟨x, hxB, rfl⟩ := Finset.mem_smul_finset.1 hz
            obtain ⟨a, haA, rfl⟩ := Finset.mem_smul_finset.1 (hBA hxB)
            simpa [← mul_assoc, mul_inv_cancel₀ ha₀_ne] using haA
          have h7 : #A₀ ^ 7 ≤ 16000 * M₀ ^ 4 * #B₀ ^ 3 := by
            rw [← hA₁_card, Finset.card_smul_finset₀ ha₀_ne B]
            exact card_pow_seven_of_dyadic hBne (hA₁_card ▸ hA₀ne.card_pos) hN₀ h11
          refine ⟨K, B₀, a₀ * (c₀ - d₀), a₀ * d₀, Q.finite_toSet,
            mul_ne_zero ha₀_ne (sub_ne_zero.2 hcd₀), hB₀_sub, ?_, ?_, h7⟩
          · intro z hz
            obtain ⟨x, hxB, rfl⟩ := Finset.mem_smul_finset.1 hz
            refine ⟨(x - d₀) / (c₀ - d₀),
              mem_ratioSet.2 ⟨x, hxB, d₀, hd₀B, c₀, hc₀B, d₀, hd₀B, hcd₀, rfl⟩, ?_⟩
            have hmul := mul_div_cancel₀ (x - d₀) (sub_ne_zero.2 hcd₀)
            calc a₀ * x = a₀ * ((x - d₀) + d₀) := by ring
              _ = a₀ * ((c₀ - d₀) * ((x - d₀) / (c₀ - d₀)) + d₀) := by rw [hmul]
              _ = a₀ * (c₀ - d₀) * ((x - d₀) / (c₀ - d₀)) + a₀ * d₀ := by ring
          · rw [show (K : Set F).ncard = #Q from Set.ncard_coe_finset Q, ← hA₁_card]
            exact hR
      · left
        push Not at hmul_closed
        obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hprod_out⟩ := hmul_closed
        have hξ₁0 : ξ₁ ≠ 0 := fun h => hprod_out (by simpa [h] using zero_mem_ratioSet hB2)
        exact hfinish_B3 (-ξ₁) (-ξ₂) (neg_mem_ratioSet hξ₁) (neg_mem_ratioSet hξ₂) <|
          (card_cube_le_of_mul_notMem_ratioSet hξ₁0 hprod_out).trans
            ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans_eq (mul_assoc _ _ _).symm)
    · left
      push Not at hadd_closed
      obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hsum_out⟩ := hadd_closed
      exact hfinish_B3 ξ₁ ξ₂ hξ₁ hξ₂ (card_cube_le_of_add_notMem_ratioSet hsum_out)

/-- **Quantitative `25 / 24` Bourgain–Katz–Tao (2004) sum–product dichotomy** in exact `ℕ` over any
field `F` (specializing directly to every finite field `F`, with `(K : Set F).Finite` certifying
finiteness of the exceptional subfield `K`). This log-free explicit-constant `25 / 24` bound is an
original Katz–Shen (2008)-style ratio-set / `4 / 5` reverse-dyadic proof rather than
Bourgain–Katz–Tao (2004)'s unspecified `1 + ε`. -/
theorem bourgain_katz_tao_finiteField_sum_product (F : Type u) [Field F] [DecidableEq F]
    (A : Finset F) :
    let M := max (#(A + A)) (#(A * A))
    #A ^ 25 ≤ 3000000000 * M ^ 24 ∨
      ∃ (K : Subfield F) (B : Finset F) (u v : F),
        (K : Set F).Finite ∧
        u ≠ 0 ∧ B ⊆ A ∧ (∀ x ∈ B, ∃ y : F, y ∈ K ∧ x = u * y + v) ∧
        (K : Set F).ncard * #A ^ 11 ≤ 1500000 * M ^ 12 ∧
        #A ^ 7 ≤ 20000 * M ^ 4 * #B ^ 3 := by
  intro M
  have hAM : #A ≤ M := by
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact Nat.zero_le _
    · exact (A.card_le_card_add_left hAne).trans (le_max_left _ _)
  by_cases hsmall : #A ≤ 36
  · left
    calc #A ^ 25 = #A * #A ^ 24 := by ring
      _ ≤ 36 * M ^ 24 := Nat.mul_le_mul hsmall (Nat.pow_le_pow_left hAM 24)
      _ ≤ 3000000000 * M ^ 24 := Nat.mul_le_mul_right _ (by decide)
  · let A₀ : Finset F := A.erase 0
    have hsub : A₀ ⊆ A := Finset.erase_subset 0 A
    have hM₀ : max (#(A₀ + A₀)) (#(A₀ * A₀)) ≤ M :=
      max_le ((Finset.card_le_card (Finset.add_subset_add hsub hsub)).trans (le_max_left _ _))
        ((Finset.card_le_card (Finset.mul_subset_mul hsub hsub)).trans (le_max_right _ _))
    have hA₀_ge : #A - 1 ≤ #A₀ := Finset.pred_card_le_card_erase
    have h3637 : 36 * #A ≤ 37 * #A₀ := by omega
    rcases bourgain_katz_tao_finiteField_sum_product_ne_zero F A₀ (Finset.notMem_erase 0 A)
        (Finset.card_pos.1 (by omega)) with
      hL | ⟨K, B₀, u, v, hKfin, hu0, hB₀A₀, hline, hK, h7⟩
    · left
      have hL' : 1 * #A₀ ^ 25 ≤ 1492992000 * M ^ 24 := by
        simpa [one_mul] using hL.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 24))
      simpa [one_mul] using
        pow_rescale_le (by decide : 0 < 36) h3637 hL'
          (by decide : 37 ^ 25 * 1492992000 ≤ 3000000000 * 36 ^ 25)
    · right
      refine ⟨K, B₀, u, v, hKfin, hu0, hB₀A₀.trans hsub, hline, ?_, ?_⟩
      · exact pow_rescale_le (by decide : 0 < 36) h3637
          (hK.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 12)))
          (by decide : 37 ^ 11 * 864000 ≤ 1500000 * 36 ^ 11)
      · have h7' : 1 * #A₀ ^ 7 ≤ 16000 * (M ^ 4 * #B₀ ^ 3) := by
          simpa [one_mul, mul_assoc] using
            h7.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 4)))
        simpa [one_mul, mul_assoc] using
          pow_rescale_le (by decide : 0 < 36) h3637 h7'
            (by decide : 37 ^ 7 * 16000 ≤ 20000 * 36 ^ 7)

end Cslib.Combinatorics.Additive
