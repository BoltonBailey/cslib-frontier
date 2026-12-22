/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeCuts

/-!
# Vandermonde minor tables from one dictionary

The manuscript of #8623 bounds syntactically multilinear circuits in every characteristic through
one *dictionary* of small factors that writes every Vandermonde minor table as a sum of products
[Anonymous, Section 7.1][Anonymous2026MonotoneCNF]. Each label of the dictionary has an assigned
set of at most `t` coordinates, each product takes one factor in the coordinates of each of its
labels, and the sets of the labels of each product partition the coordinates. The labels, their
sets and the products are fixed before the Vandermonde parameters; only the factors and the
coefficients depend on them. Its counts bound the logarithms of the number of labels and of
products by `O(q)` and `O((d / t) q)` for a circuit with `s` gates and `N` inputs, where
`q = log (2 + s + N)`.

Every minor table has such a dictionary with factors of one coordinate: the point indicators give
`D = 2 d` labels and `L = 2 ^ d` products. The content of a dictionary is in its counts.

## Main definitions

* `Cslib.Circuits.IsVandermondeDictionary`: labels and products writing every Vandermonde minor
  table as a sum of products of factors.
* `Cslib.Circuits.VandermondeDictionaryRepresentable`: such a dictionary exists.

## Main results

* `Cslib.Circuits.exists_minorTable_ne_zero` gives a nonzero minor for distinct parameters.
* `Cslib.Circuits.IsVandermondeDictionary.products_pos` then rules out an empty product list.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 7.1][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits

/-- A Vandermonde minor table at distinct parameters has a nonzero entry. -/
theorem exists_minorTable_ne_zero {K : Type*} [CommRing K] [IsDomain K] {n : ℕ} (v : Fin n → K)
    (hv : Function.Injective v) :
    ∃ x, (Matrix.rectVandermonde v 1 (n / 2)).transpose.minorTable x ≠ 0 := by
  let f := Fin.castLEOrderEmb (Nat.div_le_self n 2)
  let s := (Finset.univ : Finset (Fin (n / 2))).map f.toEmbedding
  refine ⟨fun i => decide (i ∈ s), ?_⟩
  rw [Matrix.minorTable_eq_det _ f (fun i => by simp [s]) (by
    simp [s, Finset.card_image_of_injective _ f.injective])]
  have hm : ((Matrix.rectVandermonde v 1 (n / 2)).transpose.submatrix id f) =
      (Matrix.vandermonde (v ∘ f)).transpose := by
    ext i j
    simp [Matrix.rectVandermonde_apply]
  rw [hm, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
  exact hv.comp f.injective

/-- The labels `A` and the sets of labels `term` form a *dictionary for the Vandermonde tables*
on `d` coordinates with factors of at most `t` coordinates: each label `f` has a set `A f` of
between `1` and `t` coordinates, the sets of the labels of each `term ℓ` partition the coordinates,
and every Vandermonde minor table is a sum of `L` products: the term `ℓ` is a coefficient times the
product, over the labels `f` of `term ℓ`, of a table `T f` of the coordinates of `f`. Each label
has one table shared by every product containing it. A Vandermonde minor table is the minor table
of `(rectVandermonde v 1 (d / 2))ᵀ` at distinct parameters `v`, as in
`Cslib.Circuits.VandermondeCutRepresentable`. -/
@[expose]
def IsVandermondeDictionary (K : Type*) [Field K] {d D L : ℕ} (t : ℕ)
    (A : Fin D → Finset (Fin d)) (term : Fin L → Finset (Fin D)) : Prop :=
  (∀ f, (A f).Nonempty ∧ (A f).card ≤ t) ∧
    (∀ ℓ, (↑(term ℓ) : Set (Fin D)).PairwiseDisjoint A ∧ (term ℓ).biUnion A = Finset.univ) ∧
    ∀ v : Fin d → K, Function.Injective v →
      ∃ (T : Fin D → (Fin d → Bool) → K) (coef : Fin L → K), (∀ f, DependsOn (T f) (A f)) ∧
        ∀ x, (Matrix.rectVandermonde v 1 (d / 2)).transpose.minorTable x =
          ∑ ℓ, coef ℓ * ∏ f ∈ term ℓ, T f x

/-- A dictionary for a table with distinct Vandermonde parameters has a nonempty sum. -/
theorem IsVandermondeDictionary.products_pos {K : Type*} [Field K] {D n L t : ℕ}
    {A : Fin D → Finset (Fin n)}
    {term : Fin L → Finset (Fin D)} (H : IsVandermondeDictionary K t A term)
    (v : Fin n → K) (hv : Function.Injective v) : 0 < L := by
  obtain ⟨x, hx⟩ := exists_minorTable_ne_zero v hv
  obtain ⟨_, _, _, hsum⟩ := H.2.2 v hv
  by_contra! hn
  obtain rfl : L = 0 := by omega
  exact hx (by simpa using hsum x)

/-- One dictionary of `D` labels, each with a set of between `1` and `t` of the `d` coordinates, and
`L` sets of labels whose sets partition the coordinates, writes every Vandermonde minor table as a
sum of `L` products of its factors (`Cslib.Circuits.IsVandermondeDictionary`). The labels, their
sets and the sets of labels are chosen before the parameters. -/
@[expose]
def VandermondeDictionaryRepresentable (K : Type*) [Field K] (d t D L : ℕ) : Prop :=
  ∃ (A : Fin D → Finset (Fin d)) (term : Fin L → Finset (Fin D)), IsVandermondeDictionary K t A term

end Cslib.Circuits
