/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.HomGrid
public import CslibFrontier.Foundations.Geometry.CAT0.Quadrilateral
public import CslibFrontier.Foundations.Geometry.CAT0.Tables
import CslibFrontier.Foundations.Geometry.CAT0.FlatGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat grids with homogeneous coefficients

Consider words of a fixed length in a complete CAT(0) space. Suppose each square
formed by changing disjoint blocks of letters has zero defect. The one- and
two-coordinate distances at a single word then determine all distances.

We implement the flat grid calculation from [OpenAI2026HamiltonianPermanent] for
coefficients that are independent of the coordinate positions. In the limit theorem
the input tables already converge and have these homogeneous coefficients in the limit.

## Main definitions

* `FlatTable.IsFlat` expresses flatness of block squares.
* `FlatTable.tableDefect` measures the defect before a table is realized.

## Main results

* `FlatTable.dist_eq_of_agree` allows unchanged letters to vary.
* `FlatTable.exists_realization_of_tendsto` gives a realization with squared lengths
  `HomGrid.gramSq` and, for two or more coordinates, oddness in both arguments of the cross term.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, 24 November 2026,
  product.tex, lines 137–156][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Filter Topology

namespace Cslib.CAT0.FlatTable

variable {A : Type*} {s : ℕ} {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-- Every square spanned by changes of two disjoint blocks has defect zero. -/
@[expose] def IsFlat (x : (Fin s → A) → Y) : Prop :=
  ∀ J S : Finset (Fin s), Disjoint J S → ∀ u v w y : Fin s → A,
    quadDefect (x (J.piecewise u w)) (x (J.piecewise u (S.piecewise y w)))
      (x (J.piecewise v (S.piecewise y w))) (x (J.piecewise v w)) = 0

variable {x : (Fin s → A) → Y}

/-- On a flat grid, the distance of two words only depends on the
coordinates where they differ and their letters there. -/
theorem dist_eq_of_agree (hx : IsFlat x) {u w u' w' : Fin s → A}
    (h₁ : ∀ i, u i ≠ w i → u' i = u i ∧ w' i = w i) (h₂ : ∀ i, u i = w i → u' i = w' i) :
    dist (x u) (x w) = dist (x u') (x w') := by
  classical
  let J := univ.filter fun i => u i ≠ w i
  have key := hx J Jᶜ disjoint_compl_right u w u u'
  have e2 : J.piecewise u u' = u' := funext fun i => by
    by_cases h : u i = w i <;> simp [Finset.piecewise, J, h, fun h' => (h₁ i h').1]
  have e3 : J.piecewise w u' = w' := funext fun i => by
    by_cases h : u i = w i <;> simp [Finset.piecewise, J, h, fun h' => (h₁ i h').2, h₂ i]
  have e4 : J.piecewise w u = w := funext fun i => by
    by_cases h : u i = w i <;> simp [Finset.piecewise, J, h]
  rw [piecewise_same, piecewise_compl, piecewise_idem_right, piecewise_idem_right,
    e2, e3, e4] at key
  exact (sides_eq_of_quadDefect_eq_zero key).2.symm

/-! ### Changes with unchanged coordinates at the origin -/

private def src (o : Fin s → A) (c : Fin s → Option (A × A)) : Fin s → A :=
  fun i => (c i).elim (o i) Prod.fst

private def tgt (o : Fin s → A) (c : Fin s → Option (A × A)) : Fin s → A :=
  fun i => (c i).elim (o i) Prod.snd

private noncomputable def len (x : (Fin s → A) → Y) (o : Fin s → A)
    (c : Fin s → Option (A × A)) : ℝ := dist (x (src o c)) (x (tgt o c)) ^ 2

/-- Opposite sides agree, so it suffices to identify two sides and the diagonals. -/
private theorem parallelogram (hx : IsFlat x) (o : Fin s → A) :
    FlatGram.Parallelogram Prod.swap (len x o) := by
  intro c S
  let u := src o c
  let v := tgt o c
  have h := hx S Sᶜ disjoint_compl_right u v u v
  simp only [piecewise_compl, piecewise_idem_right, piecewise_same] at h
  have hr (T : Finset (Fin s)) :
      len x o (FlatGram.restr T c) = dist (x u) (x (T.piecewise v u)) ^ 2 :=
    congrArg (· ^ 2) <| dist_eq_of_agree hx
      (fun i hi => by by_cases ht : i ∈ T <;> simp_all [u, v, src, tgt, FlatGram.restr])
      (fun i hi => by by_cases ht : i ∈ T <;> simp_all [u, v, src, tgt, FlatGram.restr])
  have hd : len x o (FlatGram.revOn Prod.swap S c) =
      dist (x (S.piecewise u v)) (x (S.piecewise v u)) ^ 2 := by
    rw [len, dist_comm]
    congr 3 <;> ext i <;> by_cases hi : i ∈ S <;> cases hc : c i <;>
      simp [src, tgt, u, v, FlatGram.revOn, hi, hc]
  obtain ⟨h₁, h₂⟩ := sides_eq_of_quadDefect_eq_zero h
  unfold quadDefect at h
  rw [← h₁, h₂, dist_comm _ (x u)] at h
  rw [hd, hr, hr, piecewise_compl]
  change dist (x u) (x v) ^ 2 + _ = _
  linarith

/-! ### Homogeneous coefficients -/

private theorem dist_sq_eq_gramSq (hx : IsFlat x) (o : Fin s → A) (D : A × A → ℝ)
    (B : A × A → A × A → ℝ)
    (hD : ∀ (i : Fin s) (a b : A), dist (x (Function.update o i a))
      (x (Function.update o i b)) ^ 2 = D (a, b))
    (hB : ∀ (i j : Fin s), i < j → ∀ a b c e : A,
      dist (x (Function.update (Function.update o i a) j c))
        (x (Function.update (Function.update o i b) j e)) ^ 2 =
          D (a, b) + D (c, e) + 2 * B (a, b) (c, e))
    (u w : Fin s → A) :
    dist (x u) (x w) ^ 2 = HomGrid.gramSq D B fun i => (u i, w i) := by
  set c : Fin s → Option (A × A) := fun i => some (u i, w i)
  have hlen : dist (x u) (x w) ^ 2 = len x o c := rfl
  rw [hlen, FlatGram.eq_gram (parallelogram hx o) c]
  have hr (S : Finset (Fin s)) : len x o (FlatGram.restr S c) =
      dist (x (S.piecewise u o)) (x (S.piecewise w o)) ^ 2 := by
    unfold len
    congr 3 <;> ext i <;> by_cases hi : i ∈ S <;> simp [src, tgt, FlatGram.restr, hi, c]
  have h1 (i) : len x o (FlatGram.restr {i} c) = D (u i, w i) := by
    rw [hr, piecewise_singleton, piecewise_singleton, hD]
  let g (i j : Fin s) := if i < j then 2 * B (u i, w i) (u j, w j) else 0
  have h2 (i j) (hij : i < j) : FlatGram.cross (len x o) c i j = g i j + g j i := by
    rw [FlatGram.cross, h1, h1, hr, Finset.pair_comm]
    simp only [piecewise_insert, piecewise_singleton, hB i j hij, g, hij, not_lt.mpr hij.le,
      ↓reduceIte]
    ring
  have hsum (i) : ∑ j ∈ univ.erase i, FlatGram.cross (len x o) c i j =
      ∑ j, (g i j + g j i) := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    have hii : g i i = 0 := by simp [g]
    rw [hii, add_zero, add_zero]
    refine sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h | h
    · rw [add_comm, ← h2 j i h, FlatGram.cross, FlatGram.cross, Finset.pair_comm]
      ring
    · exact h2 i j h
  unfold FlatGram.gram HomGrid.gramSq
  simp only [h1, hsum, sum_add_distrib]
  rw [sum_comm (f := fun i j => g j i)]
  simp only [g, sum_filter, mul_sum, mul_ite, mul_zero]
  ring

private theorem odd_of_flat (hx : IsFlat x) (o : Fin s → A) (D : A × A → ℝ) (B : A × A → A × A → ℝ)
    (hD : ∀ (i : Fin s) (a b : A), dist (x (Function.update o i a))
      (x (Function.update o i b)) ^ 2 = D (a, b))
    (hB : ∀ (i j : Fin s), i < j → ∀ a b c e : A,
      dist (x (Function.update (Function.update o i a) j c))
        (x (Function.update (Function.update o i b) j e)) ^ 2 =
          D (a, b) + D (c, e) + 2 * B (a, b) (c, e))
    (hs : 2 ≤ s) :
    (∀ u v, B (Prod.swap u) v = -B u v) ∧ (∀ u v, B u (Prod.swap v) = -B u v) := by
  let i : Fin s := ⟨0, by omega⟩
  let j : Fin s := ⟨1, by omega⟩
  have hij : i < j := Fin.mk_lt_mk.2 (by decide)
  have side (v : Fin s → A) (k : Fin s) (a b : A) :
      dist (x (Function.update v k a)) (x (Function.update v k b)) ^ 2 = D (a, b) :=
    (hD k a b).symm ▸ congrArg (· ^ 2) (dist_eq_of_agree hx
      (fun l h => by by_cases hl : l = k <;> simp_all [Function.update])
      (fun l h => by by_cases hl : l = k <;> simp_all [Function.update]))
  have hsymm (a b : A) : D (a, b) = D (b, a) := by rw [← hD i a b, ← hD i b a, dist_comm]
  have key (a b c d : A) :
      B (a, b) (d, c) = -B (a, b) (c, d) ∧ B (b, a) (c, d) = -B (a, b) (c, d) := by
    have h := hx {j} {i} (by simp [hij.ne']) (fun _ => c) (fun _ => d)
      (Function.update o i a) (fun _ => b)
    simp only [piecewise_singleton, Function.update_idem] at h
    obtain ⟨h₁, h₂⟩ := sides_eq_of_quadDefect_eq_zero h
    unfold quadDefect at h
    rw [← h₁, h₂, dist_comm _ (x (Function.update (Function.update o i a) j c)),
      hB i j hij a b c d, side] at h
    have hi := side (Function.update o j c) i a b
    rw [Function.update_comm hij.ne', Function.update_comm hij.ne'] at hi
    have he := hsymm b a ▸ hB i j hij b a c d
    have hf := hB i j hij a b d c
    rw [dist_comm, hsymm d c] at hf
    constructor <;> linarith
  exact ⟨fun u v => (key u.1 u.2 v.1 v.2).2, fun u v => (key u.1 u.2 v.1 v.2).1⟩

/-! ### Limits of nearly flat tables -/

/-- The defect of four labels of a table. -/
@[expose] def tableDefect {T : Type*} (t : T → T → ℝ) (p q r z : T) : ℝ :=
  t p q ^ 2 + t q r ^ 2 + t r z ^ 2 + t z p ^ 2 - t p r ^ 2 - t q z ^ 2

/-- When all square defects are bounded above by a sequence tending to zero,
the limiting one- and two-coordinate data at any one word determine all squared
distances. With at least two positions, reversing either transition negates `B`. -/
theorem exists_realization_of_tendsto {M : HadamardClass} (o : Fin s → A)
    (D : A × A → ℝ) (B : A × A → A × A → ℝ) {t : ℕ → (Fin s → A) → (Fin s → A) → ℝ}
    {t₀ : (Fin s → A) → (Fin s → A) → ℝ} (ht : ∀ k, M.Allowed (t k))
    (hlim : ∀ w w', Tendsto (fun k => t k w w') atTop (𝓝 (t₀ w w'))) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hflat : ∀ k (J S : Finset (Fin s)), Disjoint J S → ∀ u v w y : Fin s → A,
      tableDefect (t k) (J.piecewise u w) (J.piecewise u (S.piecewise y w))
        (J.piecewise v (S.piecewise y w)) (J.piecewise v w) ≤ δ k)
    (hD : ∀ (i : Fin s) (a b : A),
      t₀ (Function.update o i a) (Function.update o i b) ^ 2 = D (a, b))
    (hB : ∀ (i j : Fin s), i < j → ∀ a b c e : A,
      t₀ (Function.update (Function.update o i a) j c)
        (Function.update (Function.update o i b) j e) ^ 2 =
          D (a, b) + D (c, e) + 2 * B (a, b) (c, e)) :
    (∃ (Y : Type) (_ : MetricSpace Y) (x : (Fin s → A) → Y), M.Mem Y ∧
      ∀ u w, dist (x u) (x w) ^ 2 = HomGrid.gramSq D B fun i => (u i, w i)) ∧
    (2 ≤ s → (∀ u v, B (Prod.swap u) v = -B u v) ∧ (∀ u v, B u (Prod.swap v) = -B u v)) := by
  obtain ⟨Y, _, x, hY, hx⟩ := HadamardClass.allowed_of_tendsto ht hlim
  have : CompleteCAT0Space Y := M.cat0 _ hY
  have hq : ∀ p q r z, quadDefect (x p) (x q) (x r) (x z) = tableDefect t₀ p q r z := by
    intro p q r z
    simp only [quadDefect, tableDefect, hx]
  have hflat₀ : IsFlat x := by
    intro J S hJS u v w y
    rw [hq]
    refine le_antisymm ?_ ((quadDefect_nonneg _ _ _ _).trans (hq _ _ _ _).le)
    refine le_of_tendsto_of_tendsto' ?_ hδ (fun k => hflat k J S hJS u v w y)
    simp only [tableDefect]
    exact ((((((hlim _ _).pow 2).add ((hlim _ _).pow 2)).add ((hlim _ _).pow 2)).add
      ((hlim _ _).pow 2)).sub ((hlim _ _).pow 2)).sub ((hlim _ _).pow 2)
  simp_rw [← hx] at hD hB
  exact ⟨⟨Y, _, x, hY, dist_sq_eq_gramSq hflat₀ o D B hD hB⟩,
    fun hs => odd_of_flat hflat₀ o D B hD hB hs⟩

end Cslib.CAT0.FlatTable
