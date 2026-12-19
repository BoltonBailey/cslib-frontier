/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Density
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extension-spread positive DNFs, pair DNFs, and reduction

This module defines the gate approximators used in Rossman's constant-depth `k`-clique lower
bound [Rossman2008]: purely positive DNFs (`PosDNF`), extension-spreadness (`extSum`, `weightSum`,
`IsSpread`), conditioned reduction (`reduceDNF`), pair DNFs (`PairDNF`, `PairTerm`,
`SignedPairDNF`), well-formedness (`PairDNF.WellFormed`), and the planted-clique smallness
invariants (`SmallOn`, `PairDNF.SmallOn`), together with the core fiberwise peeling bounds.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.PosDNF`: purely positive DNF of edge-set conjunctions.
* `Cslib.Circuits.Boolean.RossmanClique.PosDNF.eval`: semantic evaluation of a `PosDNF`.
* `Cslib.Circuits.Boolean.RossmanClique.PosDNF.BoundedIn`: width and support bound on a `PosDNF`.
* `Cslib.Circuits.Boolean.RossmanClique.extSum`, `weightSum`, `IsSpread`: extension-sum spreadness.
* `Cslib.Circuits.Boolean.RossmanClique.reduceDNF`: conditioning a `PosDNF` modulo an edge set.
* `Cslib.Circuits.Boolean.RossmanClique.PairDNF`, `PairTerm`, `SignedPairDNF`: paired DNF
  approximators and their signed Boolean wrappers.
* `Cslib.Circuits.Boolean.RossmanClique.PairDNF.WellFormed`, `SmallOn`, `PairDNF.SmallOn`:
  well-formedness and planted-clique smallness invariants.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.sum_pow_sdiff_le_two_pow_mul`: fiberwise powerset peeling
  bound for `p ^ #(A \ E)` sums.
* `Cslib.Circuits.Boolean.RossmanClique.sum_sdiff_not_subset_le`, `sum_sdiff_all_le`: peeling
  bounds for `(p, γ)`-spread families.
* `Cslib.Circuits.Boolean.RossmanClique.isSpread_reduceDNF`: reducing a `(p, γ)`-spread DNF modulo
  `E` yields a `(p, 2 ^ #E * γ)`-spread DNF.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph

variable {n : ℕ}

/-! ### Positive DNFs and extension-spreadness -/

/-- A purely positive DNF represented as a finite set of edge-set conjunctions. -/
abbrev PosDNF (n : ℕ) : Type := Finset (Finset (Edge n))

/-- Semantic evaluation of a positive DNF on an edge set `G`. -/
@[expose] def PosDNF.eval (D : PosDNF n) (G : Finset (Edge n)) : Prop :=
  ∃ A ∈ D, A ⊆ G

instance (D : PosDNF n) (G : Finset (Edge n)) : Decidable (D.eval G) :=
  inferInstanceAs (Decidable (∃ A ∈ D, A ⊆ G))

/-- The empty positive DNF is always false. -/
@[simp] theorem PosDNF.eval_empty (G : Finset (Edge n)) : ¬(∅ : PosDNF n).eval G := by
  simp [PosDNF.eval]

/-- Positive DNF evaluation is monotone in the input edge set. -/
theorem PosDNF.eval_mono {D : PosDNF n} {G₁ G₂ : Finset (Edge n)} (h : G₁ ⊆ G₂)
    (he : D.eval G₁) : D.eval G₂ :=
  let ⟨A, hA, hAG⟩ := he
  ⟨A, hA, hAG.trans h⟩

/-- Every term of `D` is nonempty, has size at most `r`, and lies inside `E`. -/
@[expose] def PosDNF.BoundedIn (E : Finset (Edge n)) (r : ℕ) (D : PosDNF n) : Prop :=
  ∀ A ∈ D, A.Nonempty ∧ A.card ≤ r ∧ A ⊆ E

/-- Extension sum `∑_{A ∈ D, T ⊂ A} p ^ #(A \ T)`. -/
@[expose] def extSum (p : ℝ) (D : PosDNF n) (T : Finset (Edge n)) : ℝ :=
  ∑ A ∈ D.filter (T ⊂ ·), p ^ (A \ T).card

/-- Total weight `∑_{A ∈ D} p ^ #A`. -/
@[expose] def weightSum (p : ℝ) (D : PosDNF n) : ℝ :=
  ∑ A ∈ D, p ^ A.card

/-- `D` is `(p, γ)`-spread when every strict extension sum (including `T = ∅`) is at most `γ`.
Unlike `Cslib.Combinatorics.ImprovedSunflower.IsSpread` (which bounds raw counting overlap
`#(F.filter (T ⊆ ·)) ≤ κ ^ (-#T) * #F` in the ALWZ sunflower lemma), this Rossman extension-sum
spread weights each strict superset `A ⊃ T` by `p ^ #(A \ T)` directly. -/
@[expose] def IsSpread (p γ : ℝ) (D : PosDNF n) : Prop :=
  ∀ T : Finset (Edge n), extSum p D T ≤ γ

/-- Extension sums are nonnegative when `0 ≤ p`. -/
theorem extSum_nonneg {p : ℝ} (hp0 : 0 ≤ p) (D : PosDNF n) (T : Finset (Edge n)) :
    0 ≤ extSum p D T :=
  sum_nonneg fun _ _ => pow_nonneg hp0 _

/-- `extSum` is monotone in the DNF family when `0 ≤ p`. -/
theorem extSum_mono_left {p : ℝ} (hp0 : 0 ≤ p) {D₁ D₂ : PosDNF n} (h : D₁ ⊆ D₂)
    (T : Finset (Edge n)) : extSum p D₁ T ≤ extSum p D₂ T :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) fun _ _ _ => pow_nonneg hp0 _

/-- A `(p, γ)`-spread family of nonempty terms has total weight at most `γ`. -/
theorem weightSum_le_of_isSpread {p γ : ℝ} {D : PosDNF n} (hD : ∀ A ∈ D, A.Nonempty)
    (hs : IsSpread p γ D) : weightSum p D ≤ γ := by
  have heq : extSum p D ∅ = weightSum p D := by
    rw [extSum, weightSum, filter_eq_self.mpr fun A hA => empty_ssubset.mpr (hD A hA)]
    exact sum_congr rfl fun _ _ => by simp
  exact heq ▸ hs ∅

/-- Subfamilies of a `(p, γ)`-spread family remain `(p, γ)`-spread. -/
theorem IsSpread.mono_set {p γ : ℝ} (hp0 : 0 ≤ p) {D₁ D₂ : PosDNF n} (h : D₁ ⊆ D₂)
    (hs : IsSpread p γ D₂) : IsSpread p γ D₁ :=
  fun T => (extSum_mono_left hp0 h T).trans (hs T)

/-- Increasing the spread parameter preserves `IsSpread`. -/
theorem IsSpread.mono_gamma {p γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) {D : PosDNF n}
    (hs : IsSpread p γ₁ D) : IsSpread p γ₂ D :=
  fun T => (hs T).trans h

/-- The empty positive DNF is `(p, γ)`-spread for every `0 ≤ γ`. -/
theorem isSpread_empty {p γ : ℝ} (hγ : 0 ≤ γ) : IsSpread p γ (∅ : PosDNF n) :=
  fun _ => by simp [extSum, hγ]

/-- Subadditivity of `weightSum` over a `biUnion` of DNF families. -/
theorem weightSum_biUnion_le_sum {α : Type*} {p : ℝ} (hp0 : 0 ≤ p) (s : Finset α)
    (t : α → PosDNF n) :
    weightSum p (s.biUnion t) ≤ ∑ a ∈ s, weightSum p (t a) :=
  sum_biUnion_le_of_nonneg s t fun _ _ => pow_nonneg hp0 _

/-- Subadditivity of relative `p ^ #(· \ E)` weights over `insert`. -/
theorem sum_pow_sdiff_insert_le {p : ℝ} (hp0 : 0 ≤ p) (A E : Finset (Edge n)) (D : PosDNF n) :
    ∑ x ∈ insert A D, p ^ (x \ E).card ≤ p ^ (A \ E).card + ∑ x ∈ D, p ^ (x \ E).card := by
  by_cases hA : A ∈ D
  · rw [insert_eq_of_mem hA]
    linarith [pow_nonneg hp0 (A \ E).card]
  · rw [sum_insert hA]

/-- Subadditivity of relative `p ^ #(· \ E)` weights over a `biUnion`. -/
theorem sum_pow_sdiff_biUnion_le {α : Type*} {p : ℝ} (hp0 : 0 ≤ p) (s : Finset α)
    (t : α → PosDNF n) (E : Finset (Edge n)) :
    ∑ x ∈ s.biUnion t, p ^ (x \ E).card ≤ ∑ a ∈ s, ∑ x ∈ t a, p ^ (x \ E).card :=
  sum_biUnion_le_of_nonneg s t fun _ _ => pow_nonneg hp0 _

/-- Subadditivity of `extSum` over a `biUnion` of DNFs. -/
theorem extSum_biUnion_le {α : Type*} {p : ℝ} (hp0 : 0 ≤ p) (s : Finset α)
    (child : α → PosDNF n) (S : Finset (Edge n)) :
    extSum p (s.biUnion child) S ≤ ∑ a ∈ s, extSum p (child a) S := by
  unfold extSum
  rw [show (s.biUnion child).filter (S ⊂ ·) = s.biUnion fun a => (child a).filter (S ⊂ ·) by
    ext F
    simp only [mem_filter, mem_biUnion]
    tauto]
  exact sum_biUnion_le_of_nonneg s _ fun _ _ => pow_nonneg hp0 _

/-- Any singleton DNF `{A}` is `(p, γ)`-spread whenever `0 ≤ p ≤ 1` and `p ≤ γ`. -/
theorem isSpread_singleton {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpγ : p ≤ γ)
    (A : Finset (Edge n)) : IsSpread p γ ({A} : PosDNF n) := by
  intro T
  unfold extSum
  by_cases hTA : T ⊂ A
  · simp only [filter_singleton, hTA, ↓reduceIte, sum_singleton]
    exact (pow_le_pow_of_le_one hp0 hp1 (card_pos.mpr (sdiff_nonempty.mpr hTA.not_subset))).trans
      (by simpa using hpγ)
  · simp only [filter_singleton, hTA, ↓reduceIte, sum_empty]
    linarith

/-- `extSum` is subadditive under union of DNF families. -/
theorem extSum_union_le {p : ℝ} (hp0 : 0 ≤ p) (D₁ D₂ : PosDNF n) (T : Finset (Edge n)) :
    extSum p (D₁ ∪ D₂) T ≤ extSum p D₁ T + extSum p D₂ T := by
  simp only [extSum, filter_union]
  exact sum_union_le_of_nonneg fun _ _ => pow_nonneg hp0 _

/-- If every term of `D` has size at most `r`, then `extSum p D T = 0` for `#T ≥ r`. -/
theorem extSum_eq_zero_of_width {p : ℝ} {r : ℕ} {D : PosDNF n}
    (hr : ∀ A ∈ D, A.card ≤ r) {T : Finset (Edge n)} (hT : r ≤ T.card) :
    extSum p D T = 0 := by
  unfold extSum
  rw [filter_eq_empty_iff.mpr fun A hA hTA => by
    have := card_lt_card hTA
    have := hr A hA
    omega]
  simp

/-! ### Powerset-fiber peeling bounds -/

/-- Summing `p ^ #(A \ E)` over terms of `D` contained in `E` yields at most `2 ^ #E`. -/
theorem sum_pow_sdiff_filter_subset_le (p : ℝ) (D : PosDNF n) (E : Finset (Edge n)) :
    ∑ A ∈ D.filter (· ⊆ E), p ^ (A \ E).card ≤ (2 : ℝ) ^ E.card := by
  rw [sum_congr rfl fun A hA => by
      rw [sdiff_eq_empty_iff_subset.mpr (mem_filter.mp hA).2, card_empty, pow_zero],
    sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (card_le_card fun _ hA => mem_powerset.mpr (mem_filter.mp hA).2).trans_eq
    (card_powerset E)

/-- Fiberwise peeling over `E.powerset`: if no member of `D'` is contained in `E` and every
nonempty fiber `T = A ∩ E` has strict extension sum bounded by `M`, then
`∑ A ∈ D', p ^ #(A \ E) ≤ 2 ^ #E * M`. -/
theorem sum_pow_sdiff_le_two_pow_mul {p M : ℝ} (hp0 : 0 ≤ p) (hM0 : 0 ≤ M)
    {D' : PosDNF n} {E : Finset (Edge n)} (hnsub : ∀ A ∈ D', ¬A ⊆ E)
    (hbound : ∀ T ∈ E.powerset, (D'.filter (fun A => A ∩ E = T)).Nonempty → extSum p D' T ≤ M) :
    ∑ A ∈ D', p ^ (A \ E).card ≤ (2 : ℝ) ^ E.card * M := by
  rw [← sum_fiberwise_of_maps_to (g := fun A => A ∩ E) (t := E.powerset)
    (fun _ _ => mem_powerset.mpr inter_subset_right)]
  refine (sum_le_sum fun T hT => ?_).trans_eq
    (by rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat])
  by_cases hne : (D'.filter (fun A => A ∩ E = T)).Nonempty
  · rw [sum_congr (g := fun A => p ^ (A \ T).card) rfl fun A hA => by
      rw [← (mem_filter.mp hA).2, sdiff_inter_self_left]]
    refine (sum_le_sum_of_subset_of_nonneg (fun A hA => by
      simp only [mem_filter] at hA ⊢
      exact ⟨hA.1, Finset.ssubset_iff_subset_ne.mpr ⟨hA.2 ▸ inter_subset_left,
        fun heq => hnsub A hA.1 (heq ▸ hA.2 ▸ inter_subset_right)⟩⟩)
      fun _ _ _ => pow_nonneg hp0 _).trans (hbound T hT hne)
  · simp [not_nonempty_iff_eq_empty.mp hne, hM0]

/-- Peeling lemma: for a `(p, γ)`-spread family `D`, summing `p ^ #(A \ E)` over `A ∈ D` not
contained in `E` gives at most `2 ^ #E * γ`. -/
theorem sum_sdiff_not_subset_le {p γ : ℝ} (hp0 : 0 ≤ p)
    {D : PosDNF n} (hs : IsSpread p γ D) (E : Finset (Edge n)) :
    ∑ A ∈ D.filter (fun A => ¬A ⊆ E), p ^ (A \ E).card ≤ (2 : ℝ) ^ E.card * γ :=
  sum_pow_sdiff_le_two_pow_mul hp0 ((extSum_nonneg hp0 D ∅).trans (hs ∅))
    (fun _ hA => (mem_filter.mp hA).2)
    fun T _ _ => (extSum_mono_left hp0 (filter_subset _ _) T).trans (hs T)

/-- Total peeling bound: summing `p ^ #(A \ E)` over all `A ∈ D` gives at most
`2 ^ #E * (1 + γ)`. -/
theorem sum_sdiff_all_le {p γ : ℝ} (hp0 : 0 ≤ p)
    {D : PosDNF n} (hs : IsSpread p γ D) (E : Finset (Edge n)) :
    ∑ A ∈ D, p ^ (A \ E).card ≤ (2 : ℝ) ^ E.card * (1 + γ) := by
  rw [← sum_filter_add_sum_filter_not D (· ⊆ E)]
  linarith [sum_pow_sdiff_filter_subset_le p D E, sum_sdiff_not_subset_le hp0 hs E]

/-- Reduce a positive DNF modulo a conditioned edge set `E`, dropping terms contained in `E` and
removing `E` from the rest. -/
@[expose] def reduceDNF (E : Finset (Edge n)) (D : PosDNF n) : PosDNF n :=
  (D.filter (fun A => ¬A ⊆ E)).image (· \ E)

/-- Every member of `reduceDNF E D` is nonempty, disjoint from `E`, and of the form `A \ E`. -/
theorem mem_reduceDNF_props {E : Finset (Edge n)} {D : PosDNF n} {B : Finset (Edge n)}
    (hB : B ∈ reduceDNF E D) :
    B.Nonempty ∧ Disjoint B E ∧ ∃ A ∈ D, ¬A ⊆ E ∧ A \ E = B := by
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
  simp only [mem_filter] at hA
  exact ⟨sdiff_nonempty.mpr hA.2, disjoint_sdiff_self_left, A, hA.1, hA.2, rfl⟩

/-- When `E ⊆ G` and no term of `D` is contained in `E`, `reduceDNF E D` matches `D` on `G`. -/
theorem reduceDNF_eval_iff {E G : Finset (Edge n)} {D : PosDNF n}
    (hEG : E ⊆ G) (hno : ∀ A ∈ D, ¬A ⊆ E) :
    (reduceDNF E D).eval G ↔ D.eval G := by
  constructor
  · rintro ⟨B, hB, hBG⟩
    obtain ⟨_, _, A, hAD, _, rfl⟩ := mem_reduceDNF_props hB
    exact ⟨A, hAD, (sdiff_le_iff.mp hBG).trans (union_subset hEG Subset.rfl)⟩
  · rintro ⟨A, hAD, hAG⟩
    exact ⟨A \ E, mem_image.mpr ⟨A, mem_filter.mpr ⟨hAD, hno A hAD⟩, rfl⟩,
      sdiff_subset.trans hAG⟩

/-- Reducing a `(p, γ)`-spread DNF modulo `E` yields a `(p, 2 ^ #E * γ)`-spread DNF. -/
theorem isSpread_reduceDNF {p γ : ℝ} (hp0 : 0 ≤ p) (hγ : 0 ≤ γ)
    {D : PosDNF n} (hs : IsSpread p γ D) (E : Finset (Edge n)) :
    IsSpread p ((2 : ℝ) ^ E.card * γ) (reduceDNF E D) := by
  intro S
  unfold extSum
  by_cases hSE : Disjoint S E
  · have himg : (reduceDNF E D).filter (S ⊂ ·) ⊆
        (D.filter (fun A => ¬A ⊆ E ∪ S ∧ S ⊆ A)).image (· \ E) := fun B hB => by
      simp only [mem_filter] at hB
      obtain ⟨_, _, A, hAD, _, rfl⟩ := mem_reduceDNF_props hB.1
      exact mem_image.mpr ⟨A, mem_filter.mpr ⟨hAD,
        fun hsub => hB.2.not_subset (sdiff_le_iff.mpr hsub), hB.2.subset.trans sdiff_subset⟩, rfl⟩
    refine ((sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => pow_nonneg hp0 _).trans
      (sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0 _)).trans ?_
    rw [← sum_fiberwise_of_maps_to (g := fun A => A ∩ E) (t := E.powerset)
      (fun _ _ => mem_powerset.mpr inter_subset_right)]
    refine (sum_le_sum fun T₀ _ => ?_).trans_eq
      (by rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat])
    rw [sum_congr (g := fun A => p ^ (A \ (T₀ ∪ S)).card) rfl fun A hA => by
      have hT : A ∩ E = T₀ := (mem_filter.mp hA).2
      congr 2
      ext e
      simp only [mem_sdiff, mem_union, ← hT, mem_inter]
      tauto]
    refine (sum_le_sum_of_subset_of_nonneg (fun A hA => by
      simp only [mem_filter] at hA ⊢
      exact ⟨hA.1.1, Finset.ssubset_iff_subset_ne.mpr
        ⟨union_subset (hA.2 ▸ inter_subset_left) hA.1.2.2, fun heq => hA.1.2.1
          (heq ▸ union_subset_union (hA.2 ▸ inter_subset_right) Subset.rfl)⟩⟩)
      fun _ _ _ => pow_nonneg hp0 _).trans (hs (T₀ ∪ S))
  · rw [filter_eq_empty_iff.mpr fun B hB hSB =>
      hSE (disjoint_of_subset_left hSB.subset (mem_reduceDNF_props hB).2.1), sum_empty]
    positivity

/-! ### Pair DNFs and signed pair DNFs -/

/-- A disjunction `⋁_{A ∈ dom} ([A] ∧ ¬(neg A))` indexed by distinct positive edge sets `dom`. -/
structure PairDNF (n : ℕ) where
  /-- The distinct positive conjunctions. -/
  dom : PosDNF n
  /-- For each `A ∈ dom`, the negated positive DNF guarding `A`. -/
  neg : Finset (Edge n) → PosDNF n

/-- Semantic evaluation of a `PairDNF`. -/
@[expose] def PairDNF.eval (F : PairDNF n) (G : Finset (Edge n)) : Prop :=
  ∃ A ∈ F.dom, A ⊆ G ∧ ¬(F.neg A).eval G

instance (F : PairDNF n) (G : Finset (Edge n)) : Decidable (F.eval G) :=
  inferInstanceAs (Decidable (∃ A ∈ F.dom, A ⊆ G ∧ ¬(F.neg A).eval G))

/-- The empty `PairDNF`, always evaluating to `False`. -/
@[expose] def PairDNF.empty : PairDNF n :=
  ⟨∅, fun _ => ∅⟩

/-- A single paired term `[A] ∧ ¬D` encoded as a `PairDNF`. -/
@[expose] def PairDNF.singleton (A : Finset (Edge n)) (D : PosDNF n) : PairDNF n :=
  ⟨{A}, fun _ => D⟩

/-- The empty `PairDNF` always evaluates to `False`. -/
@[simp] theorem PairDNF.eval_empty (G : Finset (Edge n)) :
    ¬(PairDNF.empty : PairDNF n).eval G := by
  simp [PairDNF.eval, PairDNF.empty]

/-- Evaluating a singleton `PairDNF` checks `A ⊆ G ∧ ¬D.eval G`. -/
@[simp] theorem PairDNF.eval_singleton (A : Finset (Edge n)) (D : PosDNF n)
    (G : Finset (Edge n)) : (PairDNF.singleton A D).eval G ↔ A ⊆ G ∧ ¬D.eval G := by
  simp [PairDNF.eval, PairDNF.singleton]

/-- A single paired term `[pos] ∧ ¬neg` (used as an input entry to `greedyClean`). -/
structure PairTerm (n : ℕ) where
  /-- Positive conjunction of edges. -/
  pos : Finset (Edge n)
  /-- Negated positive DNF guarding `pos`. -/
  neg : PosDNF n

/-- View a `PairTerm` as a singleton `PairDNF`. -/
@[expose] def PairTerm.toPairDNF (t : PairTerm n) : PairDNF n :=
  PairDNF.singleton t.pos t.neg

/-- A `PairDNF` bundled with a polarity bit `pol` (negating the output when `pol = true`). -/
structure SignedPairDNF (n : ℕ) where
  /-- Polarity bit (`true` means negated). -/
  pol : Bool
  /-- Underlying `PairDNF`. -/
  body : PairDNF n

/-- Boolean evaluation of a `SignedPairDNF`. -/
@[expose] def SignedPairDNF.eval (S : SignedPairDNF n) (G : Finset (Edge n)) : Bool :=
  decide (S.body.eval G) ^^ S.pol

/-- Negating a `SignedPairDNF` simply flips its polarity bit. -/
@[expose] def SignedPairDNF.not (S : SignedPairDNF n) : SignedPairDNF n :=
  ⟨!S.pol, S.body⟩

/-- Negating a `SignedPairDNF` negates its Boolean output. -/
@[simp] theorem SignedPairDNF.eval_not (S : SignedPairDNF n) (G : Finset (Edge n)) :
    S.not.eval G = !S.eval G := by
  by_cases h : S.body.eval G <;> cases S.pol <;> simp [SignedPairDNF.eval, SignedPairDNF.not, h]

/-- Constant `b` as a `SignedPairDNF`. -/
@[expose] def SignedPairDNF.const (b : Bool) : SignedPairDNF n :=
  ⟨b, PairDNF.empty⟩

/-- Evaluating a constant `SignedPairDNF` returns its constant bit. -/
@[simp] theorem SignedPairDNF.eval_const (b : Bool) (G : Finset (Edge n)) :
    (SignedPairDNF.const b).eval G = b := by
  cases b <;> simp [SignedPairDNF.const, SignedPairDNF.eval]

/-- Single positive edge literal `e` as a `SignedPairDNF`. -/
@[expose] def SignedPairDNF.edgeLit (e : Edge n) : SignedPairDNF n :=
  ⟨false, ⟨{ {e} }, fun _ => ∅⟩⟩

/-- Evaluating an edge literal checks membership in `G`. -/
@[simp] theorem SignedPairDNF.eval_edgeLit (e : Edge n) (G : Finset (Edge n)) :
    (SignedPairDNF.edgeLit e).eval G = decide (e ∈ G) := by
  simp [SignedPairDNF.edgeLit, SignedPairDNF.eval, PairDNF.eval]

/-- Well-formedness and spreadness of a `PairDNF` on edge set `E` with width `r` and spread `γ`. -/
@[expose] def PairDNF.WellFormed (E : Finset (Edge n)) (p γ : ℝ) (r : ℕ) (F : PairDNF n) : Prop :=
  F.dom.BoundedIn E r ∧ IsSpread p γ F.dom ∧
    ∀ A ∈ F.dom, (F.neg A).BoundedIn E r ∧ IsSpread p γ (F.neg A) ∧
      ∀ B ∈ F.neg A, Disjoint B A

/-- The empty `PairDNF` is well-formed for every `0 ≤ γ`. -/
theorem PairDNF.wellFormed_empty (E : Finset (Edge n)) {p γ : ℝ} (hγ : 0 ≤ γ) (r : ℕ) :
    (PairDNF.empty : PairDNF n).WellFormed E p γ r :=
  ⟨fun _ h => by simp [PairDNF.empty] at h, isSpread_empty hγ,
    fun _ h => by simp [PairDNF.empty] at h⟩

/-- Smallness invariant for a `PosDNF` on `G ∪ E_X`. -/
@[expose] def SmallOn (k : ℕ) (G E_X : Finset (Edge n)) (D : PosDNF n) : Prop :=
  ∀ A ∈ D, A ⊆ G ∪ E_X → Small k (A ∩ E_X)

/-- Smallness invariant for a `PairDNF` on `G ∪ E_X`. -/
@[expose] def PairDNF.SmallOn (k : ℕ) (G E_X : Finset (Edge n)) (F : PairDNF n) : Prop :=
  RossmanClique.SmallOn k G E_X F.dom ∧
    ∀ A ∈ F.dom, A ⊆ G ∪ E_X → RossmanClique.SmallOn k G E_X (F.neg A)

/-- The empty `PairDNF` trivially satisfies `PairDNF.SmallOn`. -/
theorem PairDNF.smallOn_empty (k : ℕ) (G E_X : Finset (Edge n)) :
    (PairDNF.empty : PairDNF n).SmallOn k G E_X :=
  ⟨fun _ h => by simp [PairDNF.empty] at h, fun _ h => by simp [PairDNF.empty] at h⟩

end Cslib.Circuits.Boolean.RossmanClique
