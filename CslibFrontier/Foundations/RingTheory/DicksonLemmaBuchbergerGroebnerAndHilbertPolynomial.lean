/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Finsupp.PWO
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.Tactic.Lemma

/-!
# Dickson's Monomial Lemma, Buchberger's Gröbner Bases, Macaulay Bases, and Hilbert Polynomials

Pure-algebraic, strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) development over arbitrary fields built directly on Mathlib's
`MonomialOrder`, `MvPolynomial.MonomialOrder`, `MvPolynomial.Groebner`,
`Finsupp.wellQuasiOrderedLE`, and `IsUpperSet` / `upperClosure` APIs:

1. **Gordan–Dickson monomial theory:** unique finite minimal antichain bases (`∃!`) for upper
   closures in `Fin n →₀ ℕ`, and the ascending chain condition on monomial upper sets.
2. **Graded reverse lexicographic order (`grevlex`):** constructs
   `grevlex n : MonomialOrder (Fin n)` and separates it from Mathlib's `MonomialOrder.degLex` in
   `n = 3` variables.
3. **Buchberger's Gröbner basis theory:** normal remainders, leading monoideals, Gröbner basis
   existence and ideal-span generation, unique canonical normal forms (`groebnerNormalForm`, its
   `K`-linear map `groebnerNormalFormLinearMap`, and basis-independence `groebnerNormalForm_congr`),
   ideal membership testing, Buchberger's `S`-polynomial criterion (`iff`), Buchberger completion
   with explicit division decompositions and multidegree bounds terminating via Dickson's ACC,
   unique reduced Gröbner bases (`∃!`), and lexicographic elimination (`MonomialOrder.lex`).
4. **Macaulay's quotient basis and Hilbert's Hilbert polynomial theorem:** the standard-monomial
   `K`-basis of `MvPolynomial (Fin n) K ⧸ I`, the pure-power zero-dimensionality criterion (`iff`)
   and exact `finrank = ncard`, monomial and computable finite-basis Hilbert functions,
   stars-and-bars evaluation `hilbertMonoFunc_empty`, the unique monomial Hilbert polynomial in
   `ℚ[X]` of degree `< n`, order-independent graded quotient dimensions for homogeneous ideals
   (`Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K)`) under every
   `MonomialOrder (Fin n)` (including ungraded `MonomialOrder.lex`), and the projective twisted
   cubic dimension `3 * d + 1` over every field.

## Main definitions

* `Cslib.RingTheory.BuchbergerGroebner.grevlex`: graded reverse lexicographic
  `MonomialOrder (Fin n)` (characterized by `@[simp]` interface lemmas `grevlex_lt_iff` and
  `grevlex_le_iff`).
* `Cslib.RingTheory.BuchbergerGroebner.IsNormalRem`,
  `Cslib.RingTheory.BuchbergerGroebner.leadMonoideal`,
  `Cslib.RingTheory.BuchbergerGroebner.IsGroebnerBasis`,
  `Cslib.RingTheory.BuchbergerGroebner.groebnerNormalForm`,
  `Cslib.RingTheory.BuchbergerGroebner.groebnerNormalFormLinearMap` (with `@[simp]` interface
  lemma `groebnerNormalFormLinearMap_apply`),
  `Cslib.RingTheory.BuchbergerGroebner.HasZeroRem`,
  `Cslib.RingTheory.BuchbergerGroebner.IsReducedGroebnerBasis`: normal remainders, leading
  monoideals, Gröbner bases, canonical normal forms, standard zero-remainder representations, and
  reduced Gröbner bases.
* `Cslib.RingTheory.BuchbergerGroebner.stdMonoms`,
  `Cslib.RingTheory.BuchbergerGroebner.macaulayQuotientBasis` (with `@[simp]` interface lemma
  `macaulayQuotientBasis_apply`),
  `Cslib.RingTheory.BuchbergerGroebner.hilbertMonoFunc`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbertBasisFunc`,
  `Cslib.RingTheory.BuchbergerGroebner.homogQuotPiece`: standard monomials, Macaulay's quotient
  basis, monomial and computable finite-basis Hilbert functions, and graded quotient pieces.

## Main results

* `Cslib.RingTheory.BuchbergerGroebner.dickson_existsUnique_minimal_basis`,
  `Cslib.RingTheory.BuchbergerGroebner.dickson_monoideal_acc`: unique finite minimal antichain
  basis (`∃!`) and ascending chain condition for monomial upper sets in `Fin n →₀ ℕ`.
* `Cslib.RingTheory.BuchbergerGroebner.degLex_separates_grevlex_fin3`: `n = 3` separation between
  `MonomialOrder.degLex` and `grevlex 3`.
* `Cslib.RingTheory.BuchbergerGroebner.isUpperSet_leadMonoideal`,
  `Cslib.RingTheory.BuchbergerGroebner.exists_isGroebnerBasis_and_span`,
  `Cslib.RingTheory.BuchbergerGroebner.existsUnique_groebnerNormalForm`,
  `Cslib.RingTheory.BuchbergerGroebner.groebnerNormalForm_spec`,
  `Cslib.RingTheory.BuchbergerGroebner.groebnerNormalForm_congr`,
  `Cslib.RingTheory.BuchbergerGroebner.mem_ideal_iff_groebnerNormalForm_eq_zero`: Gröbner basis
  existence and ideal-span generation, canonical normal form uniqueness, basis-independence, and
  ideal membership.
* `Cslib.RingTheory.BuchbergerGroebner.buchberger_sPoly_criterion_iff`,
  `Cslib.RingTheory.BuchbergerGroebner.buchberger_completion_correct`,
  `Cslib.RingTheory.BuchbergerGroebner.existsUnique_reducedGroebnerBasis`,
  `Cslib.RingTheory.BuchbergerGroebner.lex_elimination_groebnerBasis`: Buchberger's `S`-polynomial
  criterion, finite ACC completion with division bounds, unique reduced Gröbner bases (`∃!`), and
  lexicographic elimination.
* `Cslib.RingTheory.BuchbergerGroebner.stdMonoms_eq_of_isGroebnerBasis`,
  `Cslib.RingTheory.BuchbergerGroebner.macaulay_basis_and_finiteDimensional_iff`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbertMonoFunc_upperClosure_eq_hilbertBasisFunc`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbertMonoFunc_empty`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbert_monoideal_polynomial_existsUnique`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbert_homogeneous_ideal_polynomial`,
  `Cslib.RingTheory.BuchbergerGroebner.finrank_homogQuotPiece_twistedCubic`: Macaulay's
  zero-dimensionality criterion and quotient dimension, stars-and-bars, monomial and
  homogeneous-ideal Hilbert polynomial theorems (`∃!`), and the twisted cubic dimension `3 * d + 1`.

## References

* P. Gordan, *Neuer Beweis des Hilbertschen Satzes über homogene Funktionen*, Nachr. Königl.
  Ges. Wiss. Göttingen, Math.-Phys. Kl. (1899), 240–242; L. E. Dickson, *Finiteness of the odd
  perfect and primitive abundant numbers with n distinct prime factors*, Amer. J. Math. 35
  (1913), no. 4, 413–422 (Lemma A, p. 413).
* B. Buchberger, *Ein Algorithmus zum Auffinden der Basiselemente des Restklassenringes nach
  einem nulldimensionalen Polynomideal* (PhD thesis, Univ. Innsbruck, 1965; English transl. J.
  Symbolic Comput. 41 (2006), 475–511), *Ein algorithmisches Kriterium für die Lösbarkeit eines
  algebraischen Gleichungssystems*, Aequationes Math. 4 (1970), 374–383, and *A theoretical
  basis for the reduction of polynomials to canonical forms*, ACM SIGSAM Bull. 10 (1976), no. 3,
  19–29; W. Trinks, *Über B. Buchbergers Verfahren, Systeme algebraischer Gleichungen zu lösen*,
  J. Number Theory 10 (1978), 475–488.
* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer,
  2015 (Ch. 2 §§2–7; Ch. 3 §1; Ch. 5 §3; Ch. 9 §§2–3).
* F. S. Macaulay, *Some properties of enumeration in the theory of modular systems*, Proc.
  London Math. Soc. (2) 26 (1927), 531–555.
* D. Hilbert, *Ueber die Theorie der algebraischen Formen*, Math. Ann. 36 (1890), no. 4,
  473–534 (§IV, pp. 493–507).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.BuchbergerGroebner

open scoped BigOperators MonomialOrder

universe u v

/-! ### 1. Gordan–Dickson minimal monomial basis (`∃!`) and upper-set ACC -/

private def minElems {n : ℕ} (M : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ) :=
  {α ∈ M | ∀ β ∈ M, β ≤ α → β = α}

private lemma exists_minElem_le {n : ℕ} (M : Set (Fin n →₀ ℕ))
    {α : Fin n →₀ ℕ} (hα : α ∈ M) : ∃ β ∈ minElems M, β ≤ α := by
  let S : Set (Fin n →₀ ℕ) := {γ | γ ∈ M ∧ γ ≤ α}
  have hSne : S.Nonempty := ⟨α, hα, le_rfl⟩
  let β : Fin n →₀ ℕ := wellFounded_lt.min S hSne
  have hβ : β ∈ S := wellFounded_lt.min_mem S hSne
  refine ⟨β, ⟨hβ.left, fun γ hγM hγβ => ?_⟩, hβ.right⟩
  have hγS : γ ∈ S := ⟨hγM, hγβ.trans hβ.right⟩
  exact eq_of_le_of_not_lt hγβ (wellFounded_lt.not_lt_min S hγS)

private lemma finite_minElems {n : ℕ} (M : Set (Fin n →₀ ℕ)) : (minElems M).Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain fun _ hα _ hβ hne hle => hne (hβ.right _ hα.left hle)

/-- Dickson's unique finite minimal monomial basis theorem (`∃!`): every subset
`M : Set (Fin n →₀ ℕ)` admits a unique finite antichain `B : Finset (Fin n →₀ ℕ)` contained in
`M` whose upward closure equals `upperClosure M`. -/
theorem dickson_existsUnique_minimal_basis {n : ℕ} (M : Set (Fin n →₀ ℕ)) :
    ∃! B : Finset (Fin n →₀ ℕ),
      (B : Set (Fin n →₀ ℕ)) ⊆ M ∧
        (∀ α ∈ B, ∀ β ∈ B, α ≤ β → α = β) ∧
        upperClosure (B : Set (Fin n →₀ ℕ)) = upperClosure M := by
  have hfin := finite_minElems M
  refine ⟨hfin.toFinset, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro α hα
    exact (hfin.mem_toFinset.mp hα).left
  · intro α hα β hβ hle
    exact (hfin.mem_toFinset.mp hβ).right α (hfin.mem_toFinset.mp hα).left hle
  · apply SetLike.ext
    intro γ
    simp only [mem_upperClosure, Finset.mem_coe, hfin.mem_toFinset]
    constructor
    · rintro ⟨α, hα, hαγ⟩
      exact ⟨α, hα.left, hαγ⟩
    · rintro ⟨α, hα, hαγ⟩
      obtain ⟨β, hβmin, hβα⟩ := exists_minElem_le M hα
      exact ⟨β, hβmin, hβα.trans hαγ⟩
  · rintro B' ⟨hB'M, hanti, hgen⟩
    apply Finset.coe_injective
    rw [hfin.coe_toFinset]
    apply Set.Subset.antisymm
    · intro α hα
      refine ⟨hB'M hα, fun β hβM hβα => ?_⟩
      have hβgen : β ∈ upperClosure (B' : Set (Fin n →₀ ℕ)) := by
        rw [hgen]
        exact ⟨β, hβM, le_rfl⟩
      obtain ⟨γ, hγB', hγβ⟩ := hβgen
      have hγα : γ = α := hanti γ hγB' α hα (hγβ.trans hβα)
      exact le_antisymm hβα (hγα ▸ hγβ)
    · intro α hα
      have hαgen : α ∈ upperClosure (B' : Set (Fin n →₀ ℕ)) := by
        rw [hgen]
        exact ⟨α, hα.left, le_rfl⟩
      obtain ⟨β, hβB', hβα⟩ := hαgen
      have hβα_eq : β = α := hα.right β (hB'M hβB') hβα
      exact hβα_eq ▸ hβB'

/-- Ascending chain condition on monomial upper sets: every weakly ascending sequence of
upward-closed subsets of `Fin n →₀ ℕ` stabilizes at a finite threshold `N`. -/
theorem dickson_monoideal_acc {n : ℕ} (M : ℕ → Set (Fin n →₀ ℕ))
    (hmono : ∀ k : ℕ, IsUpperSet (M k)) (hchain : ∀ k : ℕ, M k ⊆ M (k + 1)) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → M k = M N := by
  have hle_sub : ∀ {a b : ℕ}, a ≤ b → M a ⊆ M b := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hchain _)
  let U : Set (Fin n →₀ ℕ) := ⋃ k : ℕ, M k
  obtain ⟨B, ⟨hBU, _, hgen⟩, _⟩ := dickson_existsUnique_minimal_basis U
  let idx : (Fin n →₀ ℕ) → ℕ := fun α =>
    letI := Classical.dec (∃ k : ℕ, α ∈ M k)
    if h : ∃ k : ℕ, α ∈ M k then Classical.choose h else 0
  have hidx : ∀ α ∈ B, α ∈ M (idx α) := by
    intro α hα
    have hex : ∃ k : ℕ, α ∈ M k := Set.mem_iUnion.mp (hBU hα)
    dsimp only [idx]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let N : ℕ := B.sup idx
  refine ⟨N, fun k hk => Set.Subset.antisymm ?_ (hle_sub hk)⟩
  intro β hβk
  have hβgen : β ∈ upperClosure (B : Set (Fin n →₀ ℕ)) := by
    rw [hgen]
    exact ⟨β, Set.mem_iUnion.mpr ⟨k, hβk⟩, le_rfl⟩
  obtain ⟨α, hαB, hαβ⟩ := hβgen
  exact hmono N hαβ (hle_sub (Finset.le_sup hαB) (hidx α hαB))

/-! ### 2. Graded reverse lexicographic order (`grevlex`) and `n = 3` separation from `degLex` -/

private def GrevLex (n : ℕ) : Type := Fin n →₀ ℕ

private def toGrevLex {n : ℕ} : (Fin n →₀ ℕ) ≃ GrevLex n := Equiv.refl _

private def ofGrevLex {n : ℕ} : GrevLex n ≃ (Fin n →₀ ℕ) := Equiv.refl _

private noncomputable instance {n : ℕ} : AddCommMonoid (GrevLex n) :=
  ofGrevLex.addCommMonoid

private def grevLexKey {n : ℕ} (x : GrevLex n) : Lex (ℕ × (Colex (Fin n →₀ ℕ))ᵒᵈ) :=
  toLex ((ofGrevLex x).degree, OrderDual.toDual (toColex (ofGrevLex x)))

private lemma grevLexKey_injective {n : ℕ} : Function.Injective (grevLexKey (n := n)) := by
  intro x y h
  have h2 := congrArg (fun p => ofColex (OrderDual.ofDual (ofLex p).snd)) h
  exact ofGrevLex.injective h2

private noncomputable instance {n : ℕ} : LinearOrder (GrevLex n) :=
  LinearOrder.lift' grevLexKey grevLexKey_injective

private lemma grevLex_lt_iff_aux {n : ℕ} {x y : GrevLex n} :
    x < y ↔
      (ofGrevLex x).degree < (ofGrevLex y).degree ∨
        ((ofGrevLex x).degree = (ofGrevLex y).degree ∧
          ∃ i : Fin n, (∀ j : Fin n, i < j → ofGrevLex x j = ofGrevLex y j) ∧
            ofGrevLex y i < ofGrevLex x i) := by
  change grevLexKey x < grevLexKey y ↔ _
  dsimp only [grevLexKey]
  rw [Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual, Finsupp.Colex.lt_iff]
  refine or_congr_right (and_congr_right fun _ => exists_congr fun i => ?_)
  exact and_congr_left fun _ => forall_congr' fun j => imp_congr_right fun _ => eq_comm

private lemma ofGrevLex_add {n : ℕ} (x y : GrevLex n) :
    ofGrevLex (x + y) = ofGrevLex x + ofGrevLex y :=
  rfl

private instance {n : ℕ} : IsOrderedAddMonoid (GrevLex n) where
  add_le_add_left a b h c := by
    rcases h.eq_or_lt with rfl | hlt
    · exact le_rfl
    · apply le_of_lt
      rw [grevLex_lt_iff_aux] at hlt ⊢
      rw [ofGrevLex_add, ofGrevLex_add, map_add, map_add]
      rcases hlt with hdeg | ⟨hdeg, i, hafter, hi⟩
      · exact Or.inl (Nat.add_lt_add_right hdeg _)
      · refine Or.inr ⟨congrArg (· + (ofGrevLex c).degree) hdeg, i, fun j hj => ?_, ?_⟩
        · simp only [FunLike.coe_add, Pi.add_apply, hafter j hj]
        · simp only [FunLike.coe_add, Pi.add_apply]
          exact Nat.add_lt_add_right hi _

private lemma toGrevLex_monotone {n : ℕ} : Monotone (toGrevLex (n := n)) := by
  intro a b h
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (grevLex_lt_iff_aux.mpr (Or.inl (Finsupp.degree_strictMono hlt)))

private instance {n : ℕ} : WellFoundedLT (GrevLex n) := by
  rw [WellFoundedLT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  obtain ⟨a, b, hab, hle⟩ := wellQuasiOrdered_le (fun k => ofGrevLex (f k))
  have hlt : f b < f a := f.map_rel_iff.mpr hab
  exact hlt.not_ge (toGrevLex_monotone hle)

/-- Graded reverse lexicographic monomial order on `Fin n →₀ ℕ` (total degree first, ties broken
by smaller exponent in the last differing coordinate, so `X 0 > X 1 > … > X (n - 1)`). -/
noncomputable def grevlex (n : ℕ) : MonomialOrder (Fin n) where
  syn := GrevLex n
  toSyn :=
    { toEquiv := toGrevLex
      map_add' := fun _ _ => rfl }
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

private lemma grevlex_lt_of_last_lt {m : ℕ} {α β : Fin (m + 1) →₀ ℕ}
    (hdeg : α.degree = β.degree) (hlast : β (Fin.last m) < α (Fin.last m)) :
    α ≺[grevlex (m + 1)] β :=
  grevlex_lt_iff.mpr (Or.inr ⟨hdeg, Fin.last m, fun j hj =>
    False.elim (Nat.not_lt.mpr (Nat.le_of_lt_succ j.isLt) hj), hlast⟩)

/-- Separation between `MonomialOrder.degLex` and `grevlex 3` in three variables:
`X Y² ≺[degLex] X² Z`, whereas `X² Z ≺[grevlex 3] X Y²`. -/
theorem degLex_separates_grevlex_fin3 :
    let α : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
    let β : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 1
    α ≺[MonomialOrder.degLex] β ∧ β ≺[grevlex 3] α := by
  intro α β
  have hdegα : α.degree = 3 := by
    simp only [α, map_add, Finsupp.degree_single]
  have hdegβ : β.degree = 3 := by
    simp only [β, map_add, Finsupp.degree_single]
  constructor
  · rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff, ofDegLex_toDegLex, ofDegLex_toDegLex,
      hdegα, hdegβ]
    refine Or.inr ⟨rfl, ?_⟩
    rw [Finsupp.Lex.lt_iff]
    refine ⟨0, fun j hj => False.elim (Nat.not_lt_zero j.val hj), ?_⟩
    change α 0 < β 0
    simp only [α, β, FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    omega
  · refine grevlex_lt_of_last_lt (hdegβ.trans hdegα.symm) ?_
    change α (Fin.last 2) < β (Fin.last 2)
    have hlast : Fin.last 2 = (2 : Fin 3) := rfl
    rw [hlast]
    simp only [α, β, FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    omega

/-! ### 3. Gröbner bases, canonical normal forms, Buchberger's criterion, and reduced GB (`∃!`) -/

/-- A polynomial `r` is `G`-reduced (a normal remainder modulo `G`) if no monomial in `r.support`
is divisible by `ord.degree g` for any nonzero `g ∈ G`. -/
@[expose] def IsNormalRem {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (G : Finset (MvPolynomial (Fin n) K)) (r : MvPolynomial (Fin n) K) : Prop :=
  ∀ α ∈ r.support, ∀ g ∈ G, g ≠ 0 → ¬ ord.degree g ≤ α

private lemma isNormalRem_zero {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (G : Finset (MvPolynomial (Fin n) K)) : IsNormalRem ord G 0 := by
  intro α hα
  rw [MvPolynomial.support_zero] at hα
  exact False.elim (Finset.notMem_empty α hα)

private lemma isNormalRem_add {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) K)} {r₁ r₂ : MvPolynomial (Fin n) K}
    (h1 : IsNormalRem ord G r₁) (h2 : IsNormalRem ord G r₂) :
    IsNormalRem ord G (r₁ + r₂) := by
  intro α hα g hg hg0
  rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with hα1 | hα2
  · exact h1 α hα1 g hg hg0
  · exact h2 α hα2 g hg hg0

private lemma isNormalRem_sub {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) K)} {r₁ r₂ : MvPolynomial (Fin n) K}
    (h1 : IsNormalRem ord G r₁) (h2 : IsNormalRem ord G r₂) :
    IsNormalRem ord G (r₁ - r₂) := by
  intro α hα g hg hg0
  rw [sub_eq_add_neg] at hα
  rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with hα1 | hα2
  · exact h1 α hα1 g hg hg0
  · rw [MvPolynomial.support_neg] at hα2
    exact h2 α hα2 g hg hg0

private lemma isNormalRem_smul {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) K)} {r : MvPolynomial (Fin n) K} (c : K)
    (hr : IsNormalRem ord G r) : IsNormalRem ord G (c • r) := by
  intro α hα g hg hg0
  have hne : r.coeff α ≠ 0 := right_ne_zero_of_mul (MvPolynomial.mem_support_iff.mp hα)
  exact hr α (MvPolynomial.mem_support_iff.mpr hne) g hg hg0

private lemma finset_division_of_div {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (G : Finset (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin n) K) :
    ∃ (q : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K) (r : MvPolynomial (Fin n) K),
      f = (∑ g ∈ G, q g * g) + r ∧
        IsNormalRem ord G r ∧
        (∀ g ∈ G, ord.degree (q g * g) ≼[ord] ord.degree f) ∧
        ord.degree r ≼[ord] ord.degree f := by
  let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
  let B : Set (MvPolynomial (Fin n) K) := {g : MvPolynomial (Fin n) K | g ∈ G ∧ g ≠ 0}
  have hB : ∀ b ∈ B, IsUnit (ord.leadingCoeff b) := fun b hb =>
    ord.isUnit_leadingCoeff.mpr hb.right
  obtain ⟨g', r, hdec, hq_deg, hr_norm⟩ := ord.div_set hB f
  let q : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K := fun g =>
    if h : g ∈ B then g' ⟨g, h⟩ else 0
  have hsum_eq : Finsupp.linearCombination (MvPolynomial (Fin n) K)
      (fun b : B => (b : MvPolynomial (Fin n) K)) g' = ∑ g ∈ G, q g * g := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hsub : g'.support.image (Subtype.val : B → MvPolynomial (Fin n) K) ⊆ G := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      exact b.property.left
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [q]
      simp only [b.property, ↓reduceDIte, smul_eq_mul]
    · intro x hxG hxnot
      dsimp only [q]
      split_ifs with hxB
      · have hnotmem : (⟨x, hxB⟩ : B) ∉ g'.support := fun hm =>
          hxnot (Finset.mem_image_of_mem Subtype.val hm)
        rw [Finsupp.notMem_support_iff.mp hnotmem, zero_mul]
      · rw [zero_mul]
  have hdec' : f = (∑ g ∈ G, q g * g) + r := by
    rw [← hsum_eq]
    exact hdec
  have hq_le : ∀ g ∈ G, ord.degree (q g * g) ≼[ord] ord.degree f := by
    intro g hgG
    dsimp only [q]
    split_ifs with hgB
    · rw [mul_comm]
      exact hq_deg ⟨g, hgB⟩
    · rw [zero_mul, ord.degree_zero, map_zero]
      exact ord.zero_le _
  have hr_le : ord.degree r ≼[ord] ord.degree f := by
    have hreq : r = f - ∑ g ∈ G, q g * g := by
      rw [hdec']
      ring
    rw [hreq]
    refine ord.degree_sub_le.trans (sup_le le_rfl ?_)
    exact ord.degree_sum_le.trans (Finset.sup_le fun g hgG => hq_le g hgG)
  refine ⟨q, r, hdec', ?_, hq_le, hr_le⟩
  intro α hα g hgG hg0
  exact hr_norm α hα g ⟨hgG, hg0⟩

/-- Leading monoideal `{ord.degree f | f ∈ I, f ≠ 0}` of an ideal `I` in `Fin n →₀ ℕ`. -/
@[expose] def leadMonoideal {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n →₀ ℕ) :=
  {α : Fin n →₀ ℕ | ∃ f ∈ I, f ≠ 0 ∧ ord.degree f = α}

/-- The leading monoideal of any ideal is upward-closed (`IsUpperSet`) in `Fin n →₀ ℕ`. -/
theorem isUpperSet_leadMonoideal {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) :
    IsUpperSet (leadMonoideal ord I) := by
  rintro α β hle ⟨f, hfI, hf0, hflm⟩
  have hne : (MvPolynomial.monomial (β - α) (1 : K)) ≠ 0 :=
    (MvPolynomial.monomial_eq_zero.not).mpr one_ne_zero
  refine ⟨MvPolynomial.monomial (β - α) 1 * f, I.mul_mem_left _ hfI, mul_ne_zero hne hf0, ?_⟩
  classical
  rw [ord.degree_mul hne hf0, ord.degree_monomial, ite_eq_right one_ne_zero, hflm,
    tsub_add_cancel_of_le hle]

/-- `G` is a Gröbner basis of `I` with respect to `ord` if `G ⊆ I \ {0}` and the leading monomials
of `G` generate `leadMonoideal ord I`. -/
@[expose] def IsGroebnerBasis {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (G : Finset (MvPolynomial (Fin n) K)) : Prop :=
  (G : Set (MvPolynomial (Fin n) K)) ⊆ (I : Set (MvPolynomial (Fin n) K)) ∧
    (∀ g ∈ G, g ≠ 0) ∧
    ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, ord.degree g ≤ ord.degree f

private lemma ideal_field_smul_mem {n : ℕ} {K : Type u} [Field K]
    {I : Ideal (MvPolynomial (Fin n) K)} (c : K) {f : MvPolynomial (Fin n) K} (hf : f ∈ I) :
    c • f ∈ I := by
  rw [MvPolynomial.smul_eq_C_mul]
  exact I.mul_mem_left (MvPolynomial.C c) hf

private lemma sum_mul_mem_ideal {n : ℕ} {K : Type u} [Field K]
    {I : Ideal (MvPolynomial (Fin n) K)} {G : Finset (MvPolynomial (Fin n) K)}
    (hGI : (G : Set (MvPolynomial (Fin n) K)) ⊆ (I : Set (MvPolynomial (Fin n) K)))
    (q : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K) :
    (∑ g ∈ G, q g * g) ∈ I :=
  I.sum_mem fun g hg => I.mul_mem_left (q g) (hGI hg)

private lemma eq_zero_of_mem_of_isNormalRem {n : ℕ} {K : Type u} [Field K]
    {ord : MonomialOrder (Fin n)} {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    {r : MvPolynomial (Fin n) K} (hrI : r ∈ I) (hrem : IsNormalRem ord G r) : r = 0 := by
  by_contra hr0
  obtain ⟨g, hgG, hle⟩ := hG.right.right r hrI hr0
  exact hrem (ord.degree r) (ord.degree_mem_support hr0) g hgG (hG.right.left g hgG) hle

private lemma isGroebnerBasis_of_image_gen {n : ℕ} {K : Type u} [Field K]
    [DecidableEq (MvPolynomial (Fin n) K)] (ord : MonomialOrder (Fin n))
    {I : Ideal (MvPolynomial (Fin n) K)} {B : Finset (Fin n →₀ ℕ)}
    (hgen : upperClosure (B : Set (Fin n →₀ ℕ)) = upperClosure (leadMonoideal ord I))
    (mk : (Fin n →₀ ℕ) → MvPolynomial (Fin n) K)
    (hmk : ∀ α ∈ B, mk α ∈ I ∧ mk α ≠ 0 ∧ ord.degree (mk α) = α) :
    IsGroebnerBasis ord I (B.image mk) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨α, hαB, rfl⟩ := Finset.mem_image.mp hg
    exact (hmk α hαB).left
  · intro g hg
    obtain ⟨α, hαB, rfl⟩ := Finset.mem_image.mp hg
    exact (hmk α hαB).right.left
  · intro f hfI hf0
    have hlm : ord.degree f ∈ upperClosure (B : Set (Fin n →₀ ℕ)) := by
      rw [hgen]
      exact ⟨ord.degree f, ⟨f, hfI, hf0, rfl⟩, le_rfl⟩
    obtain ⟨α, hαB, hle⟩ := hlm
    refine ⟨mk α, Finset.mem_image_of_mem mk hαB, ?_⟩
    rw [(hmk α hαB).right.right]
    exact hle

/-- Gröbner basis existence and ideal-span generation (Hilbert Basis Theorem): every ideal `I` of
`MvPolynomial (Fin n) K` admits a finite Gröbner basis `G`, and every Gröbner basis spans `I`. -/
theorem exists_isGroebnerBasis_and_span {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) :
    (∃ G : Finset (MvPolynomial (Fin n) K), IsGroebnerBasis ord I G) ∧
    ∀ G : Finset (MvPolynomial (Fin n) K),
      IsGroebnerBasis ord I G → Ideal.span (G : Set (MvPolynomial (Fin n) K)) = I := by
  constructor
  · obtain ⟨B, ⟨hBM, _, hgen⟩, _⟩ := dickson_existsUnique_minimal_basis (leadMonoideal ord I)
    let pick : (Fin n →₀ ℕ) → MvPolynomial (Fin n) K := fun α =>
      letI := Classical.dec (α ∈ leadMonoideal ord I)
      if h : α ∈ leadMonoideal ord I then Classical.choose h else 0
    have hpick : ∀ α ∈ B, pick α ∈ I ∧ pick α ≠ 0 ∧ ord.degree (pick α) = α := by
      intro α hα
      have hαM : α ∈ leadMonoideal ord I := hBM hα
      dsimp only [pick]
      simp only [hαM, ↓reduceDIte]
      exact Classical.choose_spec hαM
    let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
    exact ⟨B.image pick, isGroebnerBasis_of_image_gen ord hgen pick hpick⟩
  · intro G hG
    apply le_antisymm
    · exact Ideal.span_le.mpr hG.left
    · intro f hfI
      obtain ⟨q, r, hdec, hrem, _, _⟩ := finset_division_of_div ord G f
      have hsum_mem : (∑ g ∈ G, q g * g) ∈ Ideal.span (G : Set (MvPolynomial (Fin n) K)) :=
        sum_mul_mem_ideal Ideal.subset_span q
      have hrI : r ∈ I := by
        have hsub : f - ∑ g ∈ G, q g * g = r := by
          rw [hdec]
          ring
        rw [← hsub]
        exact I.sub_mem hfI (Ideal.span_le.mpr hG.left hsum_mem)
      have hr0 : r = 0 := eq_zero_of_mem_of_isNormalRem hG hrI hrem
      rw [hdec, hr0, add_zero]
      exact hsum_mem

/-- Unique normal form theorem (`∃!`): for any Gröbner basis `G` of `I` and any `f`, there exists
a unique `G`-reduced polynomial `r` congruent to `f` modulo `I`. -/
theorem existsUnique_groebnerNormalForm {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    (f : MvPolynomial (Fin n) K) :
    ∃! r : MvPolynomial (Fin n) K, f - r ∈ I ∧ IsNormalRem ord G r := by
  obtain ⟨q, r, hdec, hrem, _, _⟩ := finset_division_of_div ord G f
  have hfrI : f - r ∈ I := by
    have hsub : f - r = ∑ g ∈ G, q g * g := by
      rw [hdec]
      ring
    rw [hsub]
    exact sum_mul_mem_ideal hG.left q
  refine ⟨r, ⟨hfrI, hrem⟩, ?_⟩
  rintro r' ⟨hr'I, hr'rem⟩
  have hdiffI : r' - r ∈ I := by
    have heq : r' - r = (f - r) - (f - r') := by ring
    rw [heq]
    exact I.sub_mem hfrI hr'I
  exact sub_eq_zero.mp (eq_zero_of_mem_of_isNormalRem hG hdiffI (isNormalRem_sub ord hr'rem hrem))

/-- Canonical normal form of `f` modulo a Gröbner basis `G` of `I`. -/
noncomputable def groebnerNormalForm {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    (f : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  Classical.choose (existsUnique_groebnerNormalForm ord hG f).exists

/-- Defining specification of `groebnerNormalForm`: `f - groebnerNormalForm ord hG f ∈ I` and
`groebnerNormalForm ord hG f` is `G`-reduced. -/
theorem groebnerNormalForm_spec {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    (f : MvPolynomial (Fin n) K) :
    f - groebnerNormalForm ord hG f ∈ I ∧ IsNormalRem ord G (groebnerNormalForm ord hG f) :=
  Classical.choose_spec (existsUnique_groebnerNormalForm ord hG f).exists

private lemma groebnerNormalForm_eq_of_spec {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    {f r : MvPolynomial (Fin n) K} (hfr : f - r ∈ I) (hrem : IsNormalRem ord G r) :
    groebnerNormalForm ord hG f = r := by
  obtain ⟨r₀, _, huniq⟩ := existsUnique_groebnerNormalForm ord hG f
  exact (huniq _ (groebnerNormalForm_spec ord hG f)).trans (huniq r ⟨hfr, hrem⟩).symm

private lemma isNormalRem_iff_not_mem_leadMonoideal {n : ℕ} {K : Type u} [Field K]
    {ord : MonomialOrder (Fin n)} {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    (r : MvPolynomial (Fin n) K) :
    IsNormalRem ord G r ↔ ∀ α ∈ r.support, α ∉ leadMonoideal ord I := by
  constructor
  · rintro hrem α hα ⟨f, hfI, hf0, rfl⟩
    obtain ⟨g, hgG, hle⟩ := hG.right.right f hfI hf0
    exact hrem (ord.degree f) hα g hgG (hG.right.left g hgG) hle
  · intro hnot α hα g hgG hg0 hle
    exact hnot α hα (isUpperSet_leadMonoideal ord I hle ⟨g, hG.left hgG, hg0, rfl⟩)

/-- Basis-independence of canonical normal forms: any two Gröbner bases `G₁, G₂` of the same ideal
`I` with respect to `ord` induce the exact same normal form function. -/
theorem groebnerNormalForm_congr {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G₁ G₂ : Finset (MvPolynomial (Fin n) K)}
    (hG₁ : IsGroebnerBasis ord I G₁) (hG₂ : IsGroebnerBasis ord I G₂)
    (f : MvPolynomial (Fin n) K) :
    groebnerNormalForm ord hG₁ f = groebnerNormalForm ord hG₂ f := by
  have h2 := groebnerNormalForm_spec ord hG₂ f
  have hrem1 : IsNormalRem ord G₁ (groebnerNormalForm ord hG₂ f) :=
    (isNormalRem_iff_not_mem_leadMonoideal hG₁ _).mpr
      ((isNormalRem_iff_not_mem_leadMonoideal hG₂ _).mp h2.right)
  exact groebnerNormalForm_eq_of_spec ord hG₁ h2.left hrem1

/-- `K`-linear map sending each polynomial to its canonical Gröbner normal form modulo `G`. -/
noncomputable def groebnerNormalFormLinearMap {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G) :
    MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K where
  toFun := groebnerNormalForm ord hG
  map_add' f g := by
    have hf := groebnerNormalForm_spec ord hG f
    have hg := groebnerNormalForm_spec ord hG g
    refine groebnerNormalForm_eq_of_spec ord hG ?_ (isNormalRem_add ord hf.right hg.right)
    have heq : (f + g) - (groebnerNormalForm ord hG f + groebnerNormalForm ord hG g) =
        (f - groebnerNormalForm ord hG f) + (g - groebnerNormalForm ord hG g) := by
      abel
    rw [heq]
    exact I.add_mem hf.left hg.left
  map_smul' c f := by
    have hf := groebnerNormalForm_spec ord hG f
    refine groebnerNormalForm_eq_of_spec ord hG ?_ (isNormalRem_smul ord c hf.right)
    rw [RingHom.id_apply, ← smul_sub]
    exact ideal_field_smul_mem c hf.left

/-- Evaluation of `groebnerNormalFormLinearMap` equals `groebnerNormalForm`. -/
@[simp] theorem groebnerNormalFormLinearMap_apply {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    (f : MvPolynomial (Fin n) K) :
    groebnerNormalFormLinearMap ord hG f = groebnerNormalForm ord hG f := by
  rfl

/-- Ideal membership criterion: `f ∈ I` iff its canonical Gröbner normal form vanishes. -/
theorem mem_ideal_iff_groebnerNormalForm_eq_zero {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G)
    (f : MvPolynomial (Fin n) K) :
    f ∈ I ↔ groebnerNormalForm ord hG f = 0 := by
  constructor
  · intro hfI
    exact groebnerNormalForm_eq_of_spec ord hG (by rw [sub_zero]; exact hfI)
      (isNormalRem_zero ord G)
  · intro h0
    have h := (groebnerNormalForm_spec ord hG f).left
    rw [h0, sub_zero] at h
    exact h

/-- Standard zero-remainder representation of `f` modulo `G` under `ord` (automatically satisfied
whenever multivariate division of `f` by `G` produces remainder `0`). -/
@[expose] def HasZeroRem {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (G : Finset (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin n) K) : Prop :=
  ∃ q : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K,
    f = (∑ g ∈ G, q g * g) ∧
      ∀ g ∈ G, q g * g ≠ 0 → ord.toSyn (ord.degree (q g * g)) ≤ ord.toSyn (ord.degree f)

private lemma exists_finset_sum_mul_of_mem_span {n : ℕ} {K : Type u} [Field K]
    {G : Finset (MvPolynomial (Fin n) K)} {f : MvPolynomial (Fin n) K}
    (hf : f ∈ Ideal.span (G : Set (MvPolynomial (Fin n) K))) :
    ∃ h : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K, f = ∑ g ∈ G, h g * g := by
  let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro g hg
    refine ⟨fun x => if x = g then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single g]
    · simp only [↓reduceIte, one_mul]
    · intro x _ hx
      simp only [hx, ↓reduceIte, zero_mul]
    · intro hnot
      exact False.elim (hnot hg)
  · exact ⟨fun _ => 0, by simp only [zero_mul, Finset.sum_const_zero]⟩
  · rintro _ _ _ _ ⟨h1, rfl⟩ ⟨h2, rfl⟩
    exact ⟨fun g => h1 g + h2 g, by simp only [add_mul, Finset.sum_add_distrib]⟩
  · rintro c _ _ ⟨h, rfl⟩
    exact ⟨fun g => c * h g, by sum_ring⟩

private lemma sPolynomial_mem_span {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) K)} {g₁ g₂ : MvPolynomial (Fin n) K}
    (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) :
    ord.sPolynomial g₁ g₂ ∈ Ideal.span (G : Set (MvPolynomial (Fin n) K)) := by
  unfold MonomialOrder.sPolynomial
  exact (Ideal.span _).sub_mem
    ((Ideal.span _).mul_mem_left _ (Ideal.subset_span hg₁))
    ((Ideal.span _).mul_mem_left _ (Ideal.subset_span hg₂))

/-- B. Buchberger's (1965/1970/1976) complete `S`-polynomial Gröbner basis criterion (`iff`) over
every field `[Field K]`: a finite set `G` of nonzero polynomials is a Gröbner basis of
`Ideal.span G` iff every pairwise `S`-polynomial `ord.sPolynomial g₁ g₂` admits a standard
zero-remainder representation `HasZeroRem ord G` modulo `G`. -/
theorem buchberger_sPoly_criterion_iff {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {G : Finset (MvPolynomial (Fin n) K)} (hG0 : ∀ g ∈ G, g ≠ 0) :
    IsGroebnerBasis ord (Ideal.span (G : Set (MvPolynomial (Fin n) K))) G ↔
      ∀ g₁ ∈ G, ∀ g₂ ∈ G, HasZeroRem ord G (ord.sPolynomial g₁ g₂) := by
  constructor
  · intro hG g₁ hg₁ g₂ hg₂
    have hs_mem := sPolynomial_mem_span ord hg₁ hg₂
    obtain ⟨q, r, hdec, hrem, hq_le, _⟩ := finset_division_of_div ord G (ord.sPolynomial g₁ g₂)
    have hr_mem : r ∈ Ideal.span (G : Set (MvPolynomial (Fin n) K)) := by
      have hsub : ord.sPolynomial g₁ g₂ - ∑ g ∈ G, q g * g = r := by
        rw [hdec]
        ring
      rw [← hsub]
      exact (Ideal.span _).sub_mem hs_mem (sum_mul_mem_ideal Ideal.subset_span q)
    have hr0 : r = 0 := eq_zero_of_mem_of_isNormalRem hG hr_mem hrem
    rw [hr0, add_zero] at hdec
    exact ⟨q, hdec, fun g hgG _ => hq_le g hgG⟩
  · intro hS
    refine ⟨Ideal.subset_span, hG0, ?_⟩
    intro f hfI hf0
    let RepLe : ord.syn → Prop := fun δ =>
      ∃ h : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K,
        f = ∑ g ∈ G, h g * g ∧
          ∀ g ∈ G, ord.toSyn (ord.degree (h g * g)) ≤ δ
    have hex_rep : ∃ δ : ord.syn, RepLe δ := by
      obtain ⟨h, hf_eq⟩ := exists_finset_sum_mul_of_mem_span hfI
      exact ⟨G.sup (fun g => ord.toSyn (ord.degree (h g * g))),
        h, hf_eq, fun g hg => Finset.le_sup (f := fun g => ord.toSyn (ord.degree (h g * g))) hg⟩
    let δ : ord.syn := wellFounded_lt.min {δ : ord.syn | RepLe δ} hex_rep
    have hδ_rep : RepLe δ := wellFounded_lt.min_mem {δ : ord.syn | RepLe δ} hex_rep
    have hδ_min : ∀ δ' : ord.syn, RepLe δ' → ¬ δ' < δ :=
      fun δ' h' => wellFounded_lt.not_lt_min {δ : ord.syn | RepLe δ} h'
    obtain ⟨h, hf_eq, hbound⟩ := hδ_rep
    have hf_le_δ : ord.toSyn (ord.degree f) ≤ δ := by
      rw [hf_eq]
      exact ord.degree_sum_le.trans (Finset.sup_le fun g hg => hbound g hg)
    rcases hf_le_δ.lt_or_eq with hlt_fδ | heq_fδ
    · exfalso
      have hδ_pos : (0 : ord.syn) < δ := lt_of_le_of_lt (ord.zero_le _) hlt_fδ
      let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
      let : DecidablePred (fun g : MvPolynomial (Fin n) K =>
          h g * g ≠ 0 ∧ ord.toSyn (ord.degree (h g * g)) = δ) := Classical.decPred _
      let T : Finset (MvPolynomial (Fin n) K) :=
        G.filter (fun g => h g * g ≠ 0 ∧ ord.toSyn (ord.degree (h g * g)) = δ)
      have h_notT : ∀ g ∈ G, g ∉ T → ord.toSyn (ord.degree (h g * g)) < δ := by
        intro g hgG hgnotT
        by_cases hne : h g * g = 0
        · rw [hne, ord.degree_zero, map_zero]
          exact hδ_pos
        · exact lt_of_le_of_ne (hbound g hgG) fun heq =>
            hgnotT (Finset.mem_filter.mpr ⟨hgG, hne, heq⟩)
      have htail_lt : ∀ g ∈ T,
          ord.toSyn (ord.degree ((h g - ord.leadingTerm (h g)) * g)) < δ := by
        intro g hgT
        have hgG : g ∈ G := (Finset.mem_filter.mp hgT).left
        have hgT' := (Finset.mem_filter.mp hgT).right
        by_cases hsub0 : h g - ord.leadingTerm (h g) = 0
        · rw [hsub0, zero_mul, ord.degree_zero, map_zero]
          exact hδ_pos
        · have hdeg_hg : ord.degree (h g) ≠ 0 :=
            ord.degree_ne_zero_of_sub_leadingTerm_ne_zero hsub0
          have hsub_lt : ord.degree (h g - ord.leadingTerm (h g)) ≺[ord] ord.degree (h g) :=
            ord.degree_sub_leadingTerm_lt_degree hdeg_hg
          have hhg0 : h g ≠ 0 := left_ne_zero_of_mul hgT'.left
          rw [ord.degree_mul hsub0 (hG0 g hgG), ← hgT'.right, ord.degree_mul hhg0 (hG0 g hgG),
            map_add, map_add]
          exact add_lt_add_left hsub_lt _
      have hT_deg : ∀ g ∈ T,
          ord.toSyn (ord.degree (ord.leadingTerm (h g) * g)) = δ ∨
            ord.leadingTerm (h g) * g = 0 := by
        intro g hgT
        left
        rw [ord.degree_leadingTerm_mul]
        exact (Finset.mem_filter.mp hgT).right.right
      have hsum_T_eq : (∑ g ∈ T, ord.leadingTerm (h g) * g) =
          f - ∑ g ∈ G, (if g ∈ T then h g - ord.leadingTerm (h g) else h g) * g := by
        have hsum_split : (∑ g ∈ G, (if g ∈ T then h g - ord.leadingTerm (h g) else h g) * g) +
            ∑ g ∈ T, ord.leadingTerm (h g) * g = ∑ g ∈ G, h g * g := by
          have hT_as_G : (∑ g ∈ T, ord.leadingTerm (h g) * g) =
              ∑ g ∈ G, if g ∈ T then ord.leadingTerm (h g) * g else 0 := by
            rw [← Finset.sum_filter]
            have hfilt : G.filter (fun g => g ∈ T) = T := by
              ext g
              simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun hgT => (Finset.mem_filter.mp hgT).left
            rw [hfilt]
          rw [hT_as_G, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs
          · ring
          · rw [add_zero]
        rw [hf_eq, ← hsum_split]
        ring
      have hrest_lt : ord.toSyn (ord.degree
          (∑ g ∈ G, (if g ∈ T then h g - ord.leadingTerm (h g) else h g) * g)) < δ := by
        refine ord.degree_sum_le.trans_lt ((Finset.sup_lt_iff hδ_pos).mpr fun g hgG => ?_)
        split_ifs with hgT
        · exact htail_lt g hgT
        · exact h_notT g hgG hgT
      have hsum_T_lt : ord.toSyn (ord.degree (∑ g ∈ T, ord.leadingTerm (h g) * g)) < δ := by
        rw [hsum_T_eq]
        exact ord.degree_sub_le.trans_lt (sup_lt_iff.mpr ⟨hlt_fδ, hrest_lt⟩)
      obtain ⟨c, hc⟩ := ord.sPolynomial_decomposition' (B := T)
        (fun g => ord.leadingTerm (h g) * g) hT_deg hsum_T_lt
      have hpair : ∀ g₁ ∈ T, ∀ g₂ ∈ T, ∃ q : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K,
          c g₁ g₂ • ord.sPolynomial (ord.leadingTerm (h g₁) * g₁) (ord.leadingTerm (h g₂) * g₂) =
            ∑ k ∈ G, q k * k ∧
          ∀ k ∈ G, ord.toSyn (ord.degree (q k * k)) < δ := by
        intro g₁ hg₁T g₂ hg₂T
        have hg₁G : g₁ ∈ G := (Finset.mem_filter.mp hg₁T).left
        have hg₂G : g₂ ∈ G := (Finset.mem_filter.mp hg₂T).left
        have hg₁' := (Finset.mem_filter.mp hg₁T).right
        have hg₂' := (Finset.mem_filter.mp hg₂T).right
        have hdeg1 : ord.degree (h g₁ * g₁) = ord.toSyn.symm δ :=
          ord.toSyn.injective (hg₁'.right.trans (ord.toSyn.apply_symm_apply δ).symm)
        have hdeg2 : ord.degree (h g₂ * g₂) = ord.toSyn.symm δ :=
          ord.toSyn.injective (hg₂'.right.trans (ord.toSyn.apply_symm_apply δ).symm)
        have hmul_sp := ord.sPolynomial_leadingTerm_mul' (h g₁) (h g₂) g₁ g₂
        rw [hdeg1, hdeg2, sup_idem] at hmul_sp
        let γ : Fin n →₀ ℕ := ord.degree g₁ ⊔ ord.degree g₂
        let β : Fin n →₀ ℕ := ord.toSyn.symm δ - γ
        have hγ_le : γ ≤ ord.toSyn.symm δ := by
          refine sup_le ?_ ?_
          · rw [← hdeg1, ord.degree_mul (left_ne_zero_of_mul hg₁'.left) (hG0 g₁ hg₁G)]
            exact le_add_self
          · rw [← hdeg2, ord.degree_mul (left_ne_zero_of_mul hg₂'.left) (hG0 g₂ hg₂G)]
            exact le_add_self
        have hβγ : β + γ = ord.toSyn.symm δ := tsub_add_cancel_of_le hγ_le
        let coeff : K := c g₁ g₂ * (ord.leadingCoeff (h g₁) * ord.leadingCoeff (h g₂))
        have hterm_eq :
            c g₁ g₂ • ord.sPolynomial (ord.leadingTerm (h g₁) * g₁) (ord.leadingTerm (h g₂) * g₂) =
              MvPolynomial.monomial β coeff * ord.sPolynomial g₁ g₂ := by
          rw [hmul_sp, ← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul]
        by_cases hsp0 : ord.sPolynomial g₁ g₂ = 0
        · refine ⟨fun _ => 0, ?_, fun k _ => by
            rw [zero_mul, ord.degree_zero, map_zero]; exact hδ_pos⟩
          rw [hterm_eq, hsp0, mul_zero]
          simp only [zero_mul, Finset.sum_const_zero]
        · obtain ⟨q0, hq0_eq, hq0_le⟩ := hS g₁ hg₁G g₂ hg₂G
          have hsp_lt : ord.degree (ord.sPolynomial g₁ g₂) ≺[ord] γ :=
            ord.degree_sPolynomial_lt_sup_degree hsp0
          refine ⟨fun k => MvPolynomial.monomial β coeff * q0 k, ?_, ?_⟩
          · rw [hterm_eq, hq0_eq]; sum_ring
          · intro k hkG
            rw [mul_assoc]
            by_cases hq0k0 : q0 k * k = 0
            · rw [hq0k0, mul_zero, ord.degree_zero, map_zero]
              exact hδ_pos
            · calc ord.toSyn (ord.degree (MvPolynomial.monomial β coeff * (q0 k * k)))
                  ≤ ord.toSyn (ord.degree (MvPolynomial.monomial β coeff) +
                      ord.degree (q0 k * k)) := ord.degree_mul_le
                _ = ord.toSyn (ord.degree (MvPolynomial.monomial β coeff)) +
                      ord.toSyn (ord.degree (q0 k * k)) := map_add _ _ _
                _ ≤ ord.toSyn β + ord.toSyn (ord.degree (ord.sPolynomial g₁ g₂)) :=
                    add_le_add (ord.degree_monomial_le coeff) (hq0_le k hkG hq0k0)
                _ < ord.toSyn β + ord.toSyn γ := add_lt_add_right hsp_lt _
                _ = δ := by rw [← map_add, hβγ, ord.toSyn.apply_symm_apply]
      let qpair : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K →
          MvPolynomial (Fin n) K → MvPolynomial (Fin n) K := fun g₁ g₂ =>
        if h1 : g₁ ∈ T then if h2 : g₂ ∈ T then Classical.choose (hpair g₁ h1 g₂ h2)
        else fun _ => 0 else fun _ => 0
      have hqpair_spec : ∀ g₁ ∈ T, ∀ g₂ ∈ T,
          c g₁ g₂ • ord.sPolynomial (ord.leadingTerm (h g₁) * g₁) (ord.leadingTerm (h g₂) * g₂) =
            (∑ k ∈ G, qpair g₁ g₂ k * k) ∧
          ∀ k ∈ G, ord.toSyn (ord.degree (qpair g₁ g₂ k * k)) < δ := by
        intro g₁ hg₁ g₂ hg₂
        dsimp only [qpair]
        simp only [hg₁, hg₂, ↓reduceDIte]
        exact Classical.choose_spec (hpair g₁ hg₁ g₂ hg₂)
      let h' : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K := fun k =>
        (if k ∈ T then h k - ord.leadingTerm (h k) else h k) +
          ∑ g₁ ∈ T, ∑ g₂ ∈ T, qpair g₁ g₂ k
      have hf_eq' : f = ∑ k ∈ G, h' k * k := by
        have hsum_q : (∑ k ∈ G, (∑ g₁ ∈ T, ∑ g₂ ∈ T, qpair g₁ g₂ k) * k) =
            ∑ g ∈ T, ord.leadingTerm (h g) * g := by
          rw [hc, show (∑ k ∈ G, (∑ g₁ ∈ T, ∑ g₂ ∈ T, qpair g₁ g₂ k) * k) =
              ∑ g₁ ∈ T, ∑ g₂ ∈ T, ∑ k ∈ G, qpair g₁ g₂ k * k by sum_ring]
          exact Finset.sum_congr rfl fun g₁ hg₁ =>
            Finset.sum_congr rfl fun g₂ hg₂ => (hqpair_spec g₁ hg₁ g₂ hg₂).left.symm
        rw [show f = (∑ g ∈ G, (if g ∈ T then h g - ord.leadingTerm (h g) else h g) * g) +
            ∑ g ∈ T, ord.leadingTerm (h g) * g by rw [hsum_T_eq]; ring, ← hsum_q]
        sum_ring [h', add_mul]
      have hlt_all : ∀ k ∈ G, ord.toSyn (ord.degree (h' k * k)) < δ := by
        intro k hkG
        dsimp only [h']
        rw [add_mul]
        refine ord.degree_add_le.trans_lt (sup_lt_iff.mpr ⟨?_, ?_⟩)
        · split_ifs with hkT
          · exact htail_lt k hkT
          · exact h_notT k hkG hkT
        · rw [Finset.sum_mul]
          refine ord.degree_sum_le.trans_lt ((Finset.sup_lt_iff hδ_pos).mpr fun g₁ hg₁ => ?_)
          rw [Finset.sum_mul]
          refine ord.degree_sum_le.trans_lt ((Finset.sup_lt_iff hδ_pos).mpr fun g₂ hg₂ => ?_)
          exact (hqpair_spec g₁ hg₁ g₂ hg₂).right k hkG
      let δ' : ord.syn := G.sup (fun k => ord.toSyn (ord.degree (h' k * k)))
      have hδ'_lt : δ' < δ := (Finset.sup_lt_iff hδ_pos).mpr hlt_all
      exact hδ_min δ' ⟨h', hf_eq', fun k hkG =>
        Finset.le_sup (f := fun k => ord.toSyn (ord.degree (h' k * k))) hkG⟩ hδ'_lt
    · have hf_coeff : (∑ g ∈ G, h g * g).coeff (ord.degree f) ≠ 0 := by
        rw [← hf_eq]
        exact ord.coeff_degree_ne_zero_iff.mpr hf0
      rw [MvPolynomial.coeff_sum] at hf_coeff
      obtain ⟨g, hgG, hg_coeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf_coeff
      have hne : h g * g ≠ 0 := fun h0 => hg_coeff (by
        rw [h0, AddMonoidAlgebra.coeff_zero, zero_apply])
      have hlm_ge : ord.degree f ≼[ord] ord.degree (h g * g) :=
        ord.le_degree (MvPolynomial.mem_support_iff.mpr hg_coeff)
      have hlm_eq : ord.degree (h g * g) = ord.degree f :=
        ord.toSyn.injective (le_antisymm ((hbound g hgG).trans heq_fδ.symm.le) hlm_ge)
      rw [ord.degree_mul (left_ne_zero_of_mul hne) (hG0 g hgG)] at hlm_eq
      exact ⟨g, hgG, hlm_eq ▸ le_add_self⟩

/-- Buchberger completion step and finite termination via Dickson's upper-set ACC:
every finite generating set `G₀` of nonzero polynomials extends by finitely many nonzero normal
division remainders of failing pairwise `S`-polynomials (recording the division decomposition and
quotient/remainder multidegree bounds at every step) to a Gröbner basis spanning the same ideal. -/
theorem buchberger_completion_correct {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (G₀ : Finset (MvPolynomial (Fin n) K))
    (hG₀ : ∀ g ∈ G₀, g ≠ 0) :
    ∃ (steps : ℕ) (chain : Fin (steps + 1) → Finset (MvPolynomial (Fin n) K)),
      chain 0 = G₀ ∧
        (∀ s : Fin steps,
          ∃ g₁ ∈ chain s.castSucc, ∃ g₂ ∈ chain s.castSucc,
            ∃ (q : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K)
              (r : MvPolynomial (Fin n) K),
              ¬ HasZeroRem ord (chain s.castSucc) (ord.sPolynomial g₁ g₂) ∧
                r ≠ 0 ∧
                ord.sPolynomial g₁ g₂ = (∑ g ∈ chain s.castSucc, q g * g) + r ∧
                IsNormalRem ord (chain s.castSucc) r ∧
                (∀ g ∈ chain s.castSucc, q g * g ≠ 0 →
                  ord.toSyn (ord.degree (q g * g)) ≤
                    ord.toSyn (ord.degree (ord.sPolynomial g₁ g₂))) ∧
                ord.toSyn (ord.degree r) ≤ ord.toSyn (ord.degree (ord.sPolynomial g₁ g₂)) ∧
                (∀ p : MvPolynomial (Fin n) K,
                  p ∈ chain s.succ ↔ p = r ∨ p ∈ chain s.castSucc)) ∧
        Ideal.span (chain (Fin.last steps) : Set (MvPolynomial (Fin n) K)) =
          Ideal.span (G₀ : Set (MvPolynomial (Fin n) K)) ∧
        IsGroebnerBasis ord (Ideal.span (G₀ : Set (MvPolynomial (Fin n) K)))
          (chain (Fin.last steps)) := by
  let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
  let StepWitness (G : Finset (MvPolynomial (Fin n) K)) (r : MvPolynomial (Fin n) K) : Prop :=
    ∃ g₁ ∈ G, ∃ g₂ ∈ G, ∃ q : MvPolynomial (Fin n) K → MvPolynomial (Fin n) K,
      ¬ HasZeroRem ord G (ord.sPolynomial g₁ g₂) ∧
        r ≠ 0 ∧
        ord.sPolynomial g₁ g₂ = (∑ g ∈ G, q g * g) + r ∧
        IsNormalRem ord G r ∧
        (∀ g ∈ G, q g * g ≠ 0 →
          ord.toSyn (ord.degree (q g * g)) ≤ ord.toSyn (ord.degree (ord.sPolynomial g₁ g₂))) ∧
        ord.toSyn (ord.degree r) ≤ ord.toSyn (ord.degree (ord.sPolynomial g₁ g₂))
  have hstep_ex : ∀ G : Finset (MvPolynomial (Fin n) K), (∀ g ∈ G, g ≠ 0) →
      ¬ IsGroebnerBasis ord (Ideal.span (G : Set _)) G →
      ∃ r : MvPolynomial (Fin n) K, StepWitness G r := by
    intro G hGnz hnotgb
    have hnotall : ¬ ∀ g₁ ∈ G, ∀ g₂ ∈ G, HasZeroRem ord G (ord.sPolynomial g₁ g₂) := by
      intro hall
      exact hnotgb ((buchberger_sPoly_criterion_iff ord hGnz).mpr hall)
    push Not at hnotall
    obtain ⟨g₁, hg₁, g₂, hg₂, hnoz⟩ := hnotall
    obtain ⟨q, r, hdec, hrem, hq_le, hr_le⟩ :=
      finset_division_of_div ord G (ord.sPolynomial g₁ g₂)
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hdec
      exact hnoz ⟨q, hdec, fun g hg _ => hq_le g hg⟩
    exact ⟨r, g₁, hg₁, g₂, hg₂, q, hnoz, hr0, hdec, hrem, fun g hg _ => hq_le g hg, hr_le⟩
  let State := {G : Finset (MvPolynomial (Fin n) K) // ∀ g ∈ G, g ≠ 0}
  let advance : State → State := fun S =>
    letI := Classical.dec (IsGroebnerBasis ord (Ideal.span (S.val : Set _)) S.val)
    if h : IsGroebnerBasis ord (Ideal.span (S.val : Set _)) S.val then S
    else
      let hex := hstep_ex S.val S.property h
      let r := Classical.choose hex
      have hr : r ≠ 0 := by
        obtain ⟨_, _, _, _, _, _, hr0, _, _, _, _⟩ := Classical.choose_spec hex
        exact hr0
      ⟨insert r S.val, fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hpS
        · exact hr
        · exact S.property p hpS⟩
  have hadv_pos : ∀ S : State,
      IsGroebnerBasis ord (Ideal.span (S.val : Set _)) S.val → advance S = S := by
    intro S h
    dsimp only [advance]
    split_ifs
    rfl
  have hadv_neg : ∀ S : State,
      ¬ IsGroebnerBasis ord (Ideal.span (S.val : Set _)) S.val →
      ∃ r : MvPolynomial (Fin n) K, StepWitness S.val r ∧ (advance S).val = insert r S.val := by
    intro S hnot
    dsimp only [advance]
    split_ifs
    exact ⟨Classical.choose (hstep_ex S.val S.property hnot),
      Classical.choose_spec (hstep_ex S.val S.property hnot), rfl⟩
  let seq : ℕ → State := Nat.rec ⟨G₀, hG₀⟩ (fun _ S => advance S)
  have hseq_succ : ∀ k : ℕ, seq (k + 1) = advance (seq k) := fun _ => rfl
  have hsub_seq : ∀ k : ℕ, (seq k).val ⊆ (seq (k + 1)).val := by
    intro k
    rw [hseq_succ k]
    by_cases h : IsGroebnerBasis ord (Ideal.span ((seq k).val : Set _)) (seq k).val
    · rw [hadv_pos _ h]
    · obtain ⟨r, _, heq⟩ := hadv_neg _ h
      rw [heq]
      exact Finset.subset_insert r _
  have hspan_seq : ∀ k : ℕ,
      Ideal.span ((seq k).val : Set (MvPolynomial (Fin n) K)) =
        Ideal.span (G₀ : Set (MvPolynomial (Fin n) K)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, hseq_succ k]
      by_cases h : IsGroebnerBasis ord (Ideal.span ((seq k).val : Set _)) (seq k).val
      · rw [hadv_pos _ h]
      · obtain ⟨r, ⟨g₁, hg₁, g₂, hg₂, q, _, _, hdec, _, _, _⟩, heq⟩ := hadv_neg _ h
        rw [heq]
        apply le_antisymm
        · rw [Finset.coe_insert, Ideal.span_le]
          rintro p (rfl | hp)
          · have hreq : p = ord.sPolynomial g₁ g₂ - ∑ g ∈ (seq k).val, q g * g := by
              rw [hdec]
              ring
            rw [hreq]
            exact (Ideal.span _).sub_mem (sPolynomial_mem_span ord hg₁ hg₂)
              (sum_mul_mem_ideal Ideal.subset_span q)
          · exact Ideal.subset_span hp
        · exact Ideal.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
  let M : ℕ → Set (Fin n →₀ ℕ) := fun k =>
    (upperClosure (((seq k).val.image ord.degree : Finset (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) :
      Set (Fin n →₀ ℕ))
  have hMmono : ∀ k : ℕ, IsUpperSet (M k) := fun k => UpperSet.upper _
  have hMchain : ∀ k : ℕ, M k ⊆ M (k + 1) := by
    rintro k β ⟨γ, hγ, hγβ⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hγ
    exact ⟨ord.degree g, Finset.mem_image_of_mem _ (hsub_seq k hg), hγβ⟩
  obtain ⟨N, hN⟩ := dickson_monoideal_acc M hMmono hMchain
  have hex_gb : ∃ k : ℕ, IsGroebnerBasis ord (Ideal.span ((seq k).val : Set _)) (seq k).val := by
    refine ⟨N, ?_⟩
    by_contra hnot
    have hMeq : M (N + 1) = M N := hN (N + 1) (Nat.le_succ N)
    obtain ⟨r, ⟨_, _, _, _, _, _, hr0, _, hrrem, _, _⟩, heq⟩ := hadv_neg (seq N) hnot
    have hr_mem_succ : r ∈ (seq (N + 1)).val := by
      rw [hseq_succ N, heq]
      exact Finset.mem_insert_self r _
    have hlm_in : ord.degree r ∈ M (N + 1) :=
      ⟨ord.degree r, Finset.mem_image_of_mem _ hr_mem_succ, le_rfl⟩
    rw [hMeq] at hlm_in
    obtain ⟨γ, hγ, hle⟩ := hlm_in
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hγ
    exact hrrem (ord.degree r) (ord.degree_mem_support hr0) g hg ((seq N).property g hg) hle
  let : DecidablePred (fun k : ℕ =>
      IsGroebnerBasis ord (Ideal.span ((seq k).val : Set _)) (seq k).val) := Classical.decPred _
  let steps : ℕ := Nat.find hex_gb
  let chain : Fin (steps + 1) → Finset (MvPolynomial (Fin n) K) := fun i => (seq i.val).val
  refine ⟨steps, chain, rfl, ?_, hspan_seq steps, ?_⟩
  · intro s
    have hnot : ¬ IsGroebnerBasis ord (Ideal.span ((seq s.val).val : Set _)) (seq s.val).val :=
      Nat.find_min hex_gb s.isLt
    obtain ⟨r, ⟨g₁, hg₁, g₂, hg₂, q, hnoz, hr0, hdec, hrrem, hq_le, hr_le⟩, heq⟩ :=
      hadv_neg (seq s.val) hnot
    refine ⟨g₁, hg₁, g₂, hg₂, q, r, hnoz, hr0, hdec, hrrem, hq_le, hr_le, fun p => ?_⟩
    have hsucc : chain s.succ = insert r (chain s.castSucc) := by
      change (seq (s.val + 1)).val = insert r (seq s.val).val
      rw [hseq_succ s.val, heq]
    rw [hsucc, Finset.mem_insert]
  · have hgb : IsGroebnerBasis ord (Ideal.span ((seq steps).val : Set _)) (seq steps).val :=
      Nat.find_spec hex_gb
    have hlast : chain (Fin.last steps) = (seq steps).val := rfl
    rw [hlast, ← hspan_seq steps]
    exact hgb

/-- `R` is a reduced Gröbner basis of `I` if it is a monic Gröbner basis in which no monomial in
the support of any `g ∈ R` is divisible by `ord.degree h` for any `h ∈ R` with `h ≠ g`. -/
@[expose] def IsReducedGroebnerBasis {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (R : Finset (MvPolynomial (Fin n) K)) : Prop :=
  IsGroebnerBasis ord I R ∧
    (∀ g ∈ R, ord.Monic g) ∧
    ∀ g ∈ R, ∀ h ∈ R, h ≠ g → ∀ α ∈ g.support, ¬ ord.degree h ≤ α

/-- B. Buchberger's (1976) unique reduced Gröbner basis theorem (`∃!`): every ideal `I` of
`MvPolynomial (Fin n) K` admits a unique finite reduced Gröbner basis with respect to `ord`
(`∅` for `⊥`, `{1}` for `⊤`). -/
theorem existsUnique_reducedGroebnerBasis {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) :
    ∃! R : Finset (MvPolynomial (Fin n) K), IsReducedGroebnerBasis ord I R := by
  let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
  obtain ⟨G₀, hG₀⟩ := (exists_isGroebnerBasis_and_span ord I).left
  obtain ⟨B, ⟨hBM, hBanti, hBgen⟩, hBuniq⟩ :=
    dickson_existsUnique_minimal_basis (leadMonoideal ord I)
  let mkElem : (Fin n →₀ ℕ) → MvPolynomial (Fin n) K := fun α =>
    MvPolynomial.monomial α (1 : K) - groebnerNormalForm ord hG₀ (MvPolynomial.monomial α 1)
  have hmk_spec : ∀ α ∈ B,
      mkElem α ∈ I ∧ mkElem α ≠ 0 ∧ ord.degree (mkElem α) = α ∧ ord.Monic (mkElem α) ∧
        ∀ β ∈ (mkElem α).support, β = α ∨ β ∉ leadMonoideal ord I := by
    intro α hαB
    have hnf := groebnerNormalForm_spec ord hG₀ (MvPolynomial.monomial α (1 : K))
    have hrem := (isNormalRem_iff_not_mem_leadMonoideal hG₀ _).mp hnf.right
    obtain ⟨f, hfI, hf0, hflm⟩ := hBM hαB
    have hlc_ne : ord.leadingCoeff f ≠ 0 := ord.leadingCoeff_ne_zero_iff.mpr hf0
    let fmon : MvPolynomial (Fin n) K := (ord.leadingCoeff f)⁻¹ • f
    have hfmon_deg : ord.degree fmon = α := by
      rw [ord.degree_smul_of_isRegular (IsUnit.isRegular (isUnit_iff_ne_zero.mpr
        (inv_ne_zero hlc_ne))), hflm]
    have hfmon_lc : ord.leadingCoeff fmon = 1 := by
      dsimp only [fmon]
      rw [MonomialOrder.leadingCoeff, hfmon_deg, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        ← hflm, ← MonomialOrder.leadingCoeff, inv_mul_cancel₀ hlc_ne]
    have hfmonI : fmon ∈ I := ideal_field_smul_mem _ hfI
    let tail : MvPolynomial (Fin n) K := MvPolynomial.monomial α (1 : K) - fmon
    obtain ⟨q, r', hdec, hr'rem, _, hr'le⟩ := finset_division_of_div ord G₀ tail
    have hr'_eq : r' = groebnerNormalForm ord hG₀ (MvPolynomial.monomial α 1) := by
      have htail_r' : tail - r' ∈ I := by
        have hsub : tail - r' = ∑ g ∈ G₀, q g * g := by rw [hdec]; ring
        rw [hsub]
        exact sum_mul_mem_ideal hG₀.left q
      have hmv_r' : MvPolynomial.monomial α (1 : K) - r' ∈ I := by
        have heq : MvPolynomial.monomial α (1 : K) - r' = (tail - r') + fmon := by
          dsimp only [tail]; ring
        rw [heq]
        exact I.add_mem htail_r' hfmonI
      exact (groebnerNormalForm_eq_of_spec ord hG₀ hmv_r' hr'rem).symm
    have hnf_lt : ∀ β ∈ (groebnerNormalForm ord hG₀ (MvPolynomial.monomial α (1 : K))).support,
        β ≺[ord] α := by
      intro β hβ
      rw [← hr'_eq] at hβ
      have hr'0 : r' ≠ 0 := by
        intro h0
        rw [h0, MvPolynomial.support_zero] at hβ
        exact Finset.notMem_empty β hβ
      have htail0 : tail ≠ 0 := by
        intro ht0
        have hsub : tail - r' ∈ I := by
          have hs : tail - r' = ∑ g ∈ G₀, q g * g := by rw [hdec]; ring
          rw [hs]
          exact sum_mul_mem_ideal hG₀.left q
        rw [ht0, zero_sub] at hsub
        have hr'I : r' ∈ I := neg_neg r' ▸ I.neg_mem hsub
        exact hr'0 (eq_zero_of_mem_of_isNormalRem hG₀ hr'I hr'rem)
      have htail_le : ord.degree tail ≼[ord] α := by
        refine ord.degree_sub_le.trans (sup_le ?_ ?_)
        · exact ord.degree_monomial_le 1
        · rw [hfmon_deg]
      have htail_ne : ord.degree tail ≠ α := by
        intro heq
        have hc := ord.coeff_degree_ne_zero_iff.mpr htail0
        rw [heq] at hc
        dsimp only [tail] at hc
        rw [AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_monomial, ite_eq_left rfl,
          ← hfmon_deg, ← MonomialOrder.leadingCoeff, hfmon_lc, sub_self] at hc
        exact hc rfl
      have htail_lt : ord.degree tail ≺[ord] α :=
        lt_of_le_of_ne htail_le (ord.toSyn.injective.ne htail_ne)
      exact (ord.le_degree hβ).trans_lt (hr'le.trans_lt htail_lt)
    have hnf_deg_lt :
        ord.degree (groebnerNormalForm ord hG₀ (MvPolynomial.monomial α (1 : K))) ≺[ord] α ∨
          groebnerNormalForm ord hG₀ (MvPolynomial.monomial α (1 : K)) = 0 := by
      by_cases h0 : groebnerNormalForm ord hG₀ (MvPolynomial.monomial α (1 : K)) = 0
      · exact Or.inr h0
      · exact Or.inl (hnf_lt _ (ord.degree_mem_support h0))
    have hm_deg : ord.degree (MvPolynomial.monomial α (1 : K)) = α := by
      classical
      rw [ord.degree_monomial, ite_eq_right one_ne_zero]
    have hmk_deg : ord.degree (mkElem α) = α := by
      dsimp only [mkElem]
      rcases hnf_deg_lt with hlt | h0
      · rw [ord.degree_sub_of_lt (hm_deg.symm ▸ hlt), hm_deg]
      · rw [h0, sub_zero, hm_deg]
    have hmk_monic : ord.Monic (mkElem α) := by
      dsimp only [mkElem]
      rcases hnf_deg_lt with hlt | h0
      · rw [MonomialOrder.Monic, ord.leadingCoeff_sub_of_lt (hm_deg.symm ▸ hlt),
          ord.leadingCoeff_monomial]
      · rw [h0, sub_zero]
        exact ord.monic_monomial_one
    refine ⟨hnf.left, hmk_monic.ne_zero, hmk_deg, hmk_monic, ?_⟩
    intro β hβ
    by_cases hβα : β = α
    · exact Or.inl hβα
    · right
      dsimp only [mkElem] at hβ
      have hcoeff := MvPolynomial.mem_support_iff.mp hβ
      rw [AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_monomial,
        ite_eq_right hβα, zero_sub, neg_ne_zero] at hcoeff
      exact hrem β (MvPolynomial.mem_support_iff.mpr hcoeff)
  refine ⟨B.image mkElem,
    ⟨isGroebnerBasis_of_image_gen ord hBgen mkElem fun α hαB =>
      ⟨(hmk_spec α hαB).left, (hmk_spec α hαB).right.left, (hmk_spec α hαB).right.right.left⟩,
    ?_, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨α, hαB, rfl⟩ := Finset.mem_image.mp hg
    exact (hmk_spec α hαB).right.right.right.left
  · intro g hg h hh hne γ hγ hle
    obtain ⟨α, hαB, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨β, hβB, rfl⟩ := Finset.mem_image.mp hh
    have hβα : β ≠ α := fun heq => hne (congrArg mkElem heq)
    rw [(hmk_spec β hβB).right.right.left] at hle
    rcases (hmk_spec α hαB).right.right.right.right γ hγ with hγα | hnotM
    · rw [hγα] at hle
      exact hβα (hBanti β hβB α hαB hle)
    · exact hnotM (isUpperSet_leadMonoideal ord I hle (hBM hβB))
  · rintro R ⟨hRgb, hRmonic, hRred⟩
    let B' : Finset (Fin n →₀ ℕ) := R.image ord.degree
    have hB'eq : B' = B := by
      refine hBuniq B' ⟨?_, ?_, ?_⟩
      · intro α hα
        obtain ⟨g, hgR, rfl⟩ := Finset.mem_image.mp hα
        exact ⟨g, hRgb.left hgR, hRgb.right.left g hgR, rfl⟩
      · intro α hα β hβ hle
        obtain ⟨g, hgR, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨h, hhR, rfl⟩ := Finset.mem_image.mp hβ
        by_cases hgh : g = h
        · rw [hgh]
        · exfalso
          exact hRred h hhR g hgR hgh (ord.degree h)
            (ord.degree_mem_support (hRgb.right.left h hhR)) hle
      · apply SetLike.ext
        intro γ
        simp only [mem_upperClosure, Finset.mem_coe, B', Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨g, hgR, rfl⟩, hαγ⟩
          exact ⟨ord.degree g, ⟨g, hRgb.left hgR, hRgb.right.left g hgR, rfl⟩, hαγ⟩
        · rintro ⟨_, ⟨f, hfI, hf0, rfl⟩, hαγ⟩
          obtain ⟨g, hgR, hle⟩ := hRgb.right.right f hfI hf0
          exact ⟨ord.degree g, ⟨g, hgR, rfl⟩, hle.trans hαγ⟩
    have hR_eq_mk : ∀ g ∈ R, g = mkElem (ord.degree g) := by
      intro g hgR
      let α := ord.degree g
      let r' := MvPolynomial.monomial α (1 : K) - g
      have hmv_r' : MvPolynomial.monomial α (1 : K) - r' ∈ I := by
        have heq : MvPolynomial.monomial α (1 : K) - r' = g := by dsimp only [r']; ring
        rw [heq]
        exact hRgb.left hgR
      have hr'_rem : IsNormalRem ord G₀ r' := by
        rw [isNormalRem_iff_not_mem_leadMonoideal hG₀]
        intro γ hγ hγM
        have hγc := MvPolynomial.mem_support_iff.mp hγ
        have hγα : γ ≠ α := by
          intro heq
          subst heq
          dsimp only [r'] at hγc
          rw [AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_monomial, ite_eq_left rfl,
            (hRmonic g hgR).coeff_degree, sub_self] at hγc
          exact hγc rfl
        have hgγ : γ ∈ g.support := by
          dsimp only [r'] at hγc
          rw [AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_monomial,
            ite_eq_right hγα, zero_sub, neg_ne_zero] at hγc
          exact MvPolynomial.mem_support_iff.mpr hγc
        obtain ⟨f, hfI, hf0, rfl⟩ := hγM
        obtain ⟨h, hhR, hle⟩ := hRgb.right.right f hfI hf0
        by_cases hhg : h = g
        · subst hhg
          have hlt : α ≺[ord] ord.degree f :=
            ord.toSyn_strictMono (lt_of_le_of_ne hle (Ne.symm hγα))
          exact (ord.le_degree hgγ).not_gt hlt
        · exact hRred g hgR h hhR hhg _ hgγ hle
      have hr'_eq : groebnerNormalForm ord hG₀ (MvPolynomial.monomial α 1) = r' :=
        groebnerNormalForm_eq_of_spec ord hG₀ hmv_r' hr'_rem
      dsimp only [mkElem]
      rw [hr'_eq]
      dsimp only [r']
      ring
    ext g
    rw [Finset.mem_image]
    constructor
    · intro hgR
      refine ⟨ord.degree g, ?_, (hR_eq_mk g hgR).symm⟩
      rw [← hB'eq]
      exact Finset.mem_image_of_mem _ hgR
    · rintro ⟨α, hαB, rfl⟩
      rw [← hB'eq] at hαB
      obtain ⟨g, hgR, rfl⟩ := Finset.mem_image.mp hαB
      rw [← hR_eq_mk g hgR]
      exact hgR

private noncomputable def liftFinsupp {k m : ℕ} (α : Fin m →₀ ℕ) : Fin (k + m) →₀ ℕ :=
  α.mapDomain (Fin.natAdd k)

private lemma liftFinsupp_castAdd {k m : ℕ} (α : Fin m →₀ ℕ) (i : Fin k) :
    liftFinsupp (k := k) α (Fin.castAdd m i) = 0 := by
  dsimp only [liftFinsupp]
  refine Finsupp.mapDomain_of_notMem_range α (Fin.castAdd m i) ?_
  rintro ⟨j, hj⟩
  have hval := congrArg Fin.val hj
  dsimp only [Fin.val_natAdd, Fin.val_castAdd] at hval
  omega

private lemma liftFinsupp_natAdd {k m : ℕ} (α : Fin m →₀ ℕ) (j : Fin m) :
    liftFinsupp (k := k) α (Fin.natAdd k j) = α j :=
  Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective m k) α j

private lemma liftFinsupp_le_iff {k m : ℕ} (α β : Fin m →₀ ℕ) :
    liftFinsupp (k := k) α ≤ liftFinsupp (k := k) β ↔ α ≤ β := by
  constructor
  · intro h j
    simpa only [liftFinsupp_natAdd] using h (Fin.natAdd k j)
  · intro h t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · rw [liftFinsupp_castAdd, liftFinsupp_castAdd]
    · rw [liftFinsupp_natAdd, liftFinsupp_natAdd]
      exact h j

private lemma liftFinsupp_lex_lt_iff {k m : ℕ} (α β : Fin m →₀ ℕ) :
    liftFinsupp (k := k) α ≺[MonomialOrder.lex] liftFinsupp (k := k) β ↔
      α ≺[MonomialOrder.lex] β := by
  rw [MonomialOrder.lex_lt_iff, MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff, Finsupp.Lex.lt_iff]
  constructor
  · rintro ⟨t, hprev, hlt⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t hprev hlt
    · intro _ hlt'
      change liftFinsupp (k := k) α (Fin.castAdd m i) < liftFinsupp (k := k) β (Fin.castAdd m i)
        at hlt'
      rw [liftFinsupp_castAdd, liftFinsupp_castAdd] at hlt'
      exact False.elim (Nat.lt_irrefl 0 hlt')
    · intro hprev' hlt'
      change liftFinsupp (k := k) α (Fin.natAdd k j) < liftFinsupp (k := k) β (Fin.natAdd k j)
        at hlt'
      rw [liftFinsupp_natAdd, liftFinsupp_natAdd] at hlt'
      refine ⟨j, fun j' hj' => ?_, hlt'⟩
      have hlt_nat : Fin.natAdd k j' < Fin.natAdd k j :=
        Fin.lt_def.mpr (by dsimp only [Fin.val_natAdd]; omega)
      have heq : liftFinsupp (k := k) α (Fin.natAdd k j') =
          liftFinsupp (k := k) β (Fin.natAdd k j') := hprev' (Fin.natAdd k j') hlt_nat
      rwa [liftFinsupp_natAdd, liftFinsupp_natAdd] at heq
  · rintro ⟨j, hprev, hlt⟩
    refine ⟨Fin.natAdd k j, fun t ht => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun j' => ?_) t ht
      · intro _
        change liftFinsupp (k := k) α (Fin.castAdd m i) = liftFinsupp (k := k) β (Fin.castAdd m i)
        rw [liftFinsupp_castAdd, liftFinsupp_castAdd]
      · intro ht'
        change liftFinsupp (k := k) α (Fin.natAdd k j') = liftFinsupp (k := k) β (Fin.natAdd k j')
        rw [liftFinsupp_natAdd, liftFinsupp_natAdd]
        have hlt_val : k + j'.val < k + j.val := ht'
        exact hprev j' (Fin.lt_def.mpr (by omega))
    · change liftFinsupp (k := k) α (Fin.natAdd k j) < liftFinsupp (k := k) β (Fin.natAdd k j)
      rw [liftFinsupp_natAdd, liftFinsupp_natAdd]
      exact hlt

private lemma coeff_rename_natAdd_lift {k m : ℕ} {K : Type u} [Field K]
    (p : MvPolynomial (Fin m) K) (α : Fin m →₀ ℕ) :
    (MvPolynomial.rename (Fin.natAdd k) p).coeff (liftFinsupp (k := k) α) = p.coeff α :=
  MvPolynomial.coeff_rename_mapDomain (Fin.natAdd k) (Fin.natAdd_injective m k) p α

private lemma coeff_rename_natAdd_eq_zero {k m : ℕ} {K : Type u} [Field K]
    (p : MvPolynomial (Fin m) K) {β : Fin (k + m) →₀ ℕ}
    (hβ : ∃ i : Fin k, β (Fin.castAdd m i) ≠ 0) :
    (MvPolynomial.rename (Fin.natAdd k) p).coeff β = 0 := by
  refine MvPolynomial.coeff_rename_eq_zero (Fin.natAdd k) p β fun α hα => ?_
  obtain ⟨i, hi⟩ := hβ
  exact False.elim (hi (hα ▸ liftFinsupp_castAdd α i))

private lemma degree_rename_natAdd {k m : ℕ} {K : Type u} [Field K]
    (p : MvPolynomial (Fin m) K) :
    MonomialOrder.lex.degree (MvPolynomial.rename (Fin.natAdd k) p) =
      liftFinsupp (k := k) (MonomialOrder.lex.degree p) ∧
    MonomialOrder.lex.leadingCoeff (MvPolynomial.rename (Fin.natAdd k) p) =
      MonomialOrder.lex.leadingCoeff p := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [map_zero, MonomialOrder.degree_zero, MonomialOrder.leadingCoeff_zero,
      liftFinsupp, Finsupp.mapDomain_zero, and_self]
  · have hcoeff_ne :
        (MvPolynomial.rename (Fin.natAdd k) p).coeff
          (liftFinsupp (k := k) (MonomialOrder.lex.degree p)) ≠ 0 := by
      rw [coeff_rename_natAdd_lift]
      exact MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr hp0
    have hle_all : MonomialOrder.lex.degree (MvPolynomial.rename (Fin.natAdd k) p) ≼[
        MonomialOrder.lex] liftFinsupp (k := k) (MonomialOrder.lex.degree p) := by
      rw [MonomialOrder.degree_le_iff]
      intro β hβ
      have hβ0 : ∀ i : Fin k, β (Fin.castAdd m i) = 0 := by
        by_contra hne
        push Not at hne
        exact MvPolynomial.mem_support_iff.mp hβ (coeff_rename_natAdd_eq_zero p hne)
      let α : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => β (Fin.natAdd k j))
      have hβ_eq : β = liftFinsupp (k := k) α := by
        ext t
        refine Fin.addCases (fun i => ?_) (fun j => ?_) t
        · rw [liftFinsupp_castAdd, hβ0 i]
        · rw [liftFinsupp_natAdd]
          rfl
      rw [hβ_eq] at hβ ⊢
      have hα_supp : α ∈ p.support := by
        rw [MvPolynomial.mem_support_iff, ← coeff_rename_natAdd_lift (k := k)]
        exact MvPolynomial.mem_support_iff.mp hβ
      rcases (MonomialOrder.lex.le_degree hα_supp).eq_or_lt with heq | hlt
      · rw [MonomialOrder.lex.toSyn.injective heq]
      · exact le_of_lt ((liftFinsupp_lex_lt_iff α _).mpr hlt)
    have hdeg_eq : MonomialOrder.lex.degree (MvPolynomial.rename (Fin.natAdd k) p) =
        liftFinsupp (k := k) (MonomialOrder.lex.degree p) :=
      MonomialOrder.lex.toSyn.injective (le_antisymm hle_all
        (MonomialOrder.lex.le_degree (MvPolynomial.mem_support_iff.mpr hcoeff_ne)))
    refine ⟨hdeg_eq, ?_⟩
    rw [MonomialOrder.leadingCoeff, hdeg_eq, coeff_rename_natAdd_lift]
    rfl

private lemma support_zero_of_degree_castAdd_zero {k m : ℕ} {K : Type u} [Field K]
    {g : MvPolynomial (Fin (k + m)) K}
    (h0 : ∀ i : Fin k, MonomialOrder.lex.degree g (Fin.castAdd m i) = 0)
    {β : Fin (k + m) →₀ ℕ} (hβ : β ∈ g.support) (i : Fin k) :
    β (Fin.castAdd m i) = 0 := by
  by_contra hne
  let S : Finset (Fin k) := Finset.univ.filter (fun j => β (Fin.castAdd m j) ≠ 0)
  have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
  let i₀ := S.min' hSne
  have hi₀_ne : β (Fin.castAdd m i₀) ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).right
  have hlt : MonomialOrder.lex.degree g ≺[MonomialOrder.lex] β := by
    rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    refine ⟨Fin.castAdd m i₀, fun t ht => ?_, ?_⟩
    · have htlt : t.val < k := Nat.lt_trans ht i₀.isLt
      let j : Fin k := ⟨t.val, htlt⟩
      have hteq : t = Fin.castAdd m j := Fin.ext rfl
      change MonomialOrder.lex.degree g t = β t
      rw [hteq, h0 j]
      by_contra hβj
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h => hβj h.symm⟩
      have hle : i₀ ≤ j := Finset.min'_le S j hjS
      have hlt_ji : j.val < i₀.val := ht
      omega
    · change MonomialOrder.lex.degree g (Fin.castAdd m i₀) < β (Fin.castAdd m i₀)
      rw [h0 i₀]
      exact Nat.pos_of_ne_zero hi₀_ne
  exact (MonomialOrder.lex.le_degree hβ).not_gt hlt

/-- Lexicographic elimination theorem (Trinks 1978; Cox–Little–O'Shea, Ch. 3 §1 Theorem 2): under
the embedding `MvPolynomial.rename (Fin.natAdd k)` of the last `m` variables into `Fin (k + m)`,
pulling back any `MonomialOrder.lex` Gröbner basis (resp. reduced Gröbner basis) `G` of `I` yields
a `MonomialOrder.lex` Gröbner basis (resp. the unique reduced Gröbner basis) of the `k`-th
elimination ideal `I.comap (MvPolynomial.rename (Fin.natAdd k))`. -/
theorem lex_elimination_groebnerBasis {k m : ℕ} {K : Type u} [Field K]
    (I : Ideal (MvPolynomial (Fin (k + m)) K))
    {G : Finset (MvPolynomial (Fin (k + m)) K)}
    (hG : IsGroebnerBasis MonomialOrder.lex I G) :
    let emb : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin (k + m)) K :=
      MvPolynomial.rename (Fin.natAdd k)
    ∃ G_elim : Finset (MvPolynomial (Fin m) K),
      (∀ p : MvPolynomial (Fin m) K, p ∈ G_elim ↔ emb p ∈ G) ∧
      (∀ g ∈ G, (∃ p ∈ G_elim, emb p = g) ↔
        ∀ i : Fin k, MonomialOrder.lex.degree g (Fin.castAdd m i) = 0) ∧
      IsGroebnerBasis MonomialOrder.lex (Ideal.comap emb.toRingHom I) G_elim ∧
      (IsReducedGroebnerBasis MonomialOrder.lex I G →
        IsReducedGroebnerBasis MonomialOrder.lex (Ideal.comap emb.toRingHom I) G_elim) := by
  intro emb
  let : DecidableEq (MvPolynomial (Fin m) K) := Classical.decEq _
  let : DecidablePred (fun g : MvPolynomial (Fin (k + m)) K =>
      ∀ i : Fin k, MonomialOrder.lex.degree g (Fin.castAdd m i) = 0) := Classical.decPred _
  let proj : (Fin (k + m) →₀ ℕ) → (Fin m →₀ ℕ) :=
    fun β => Finsupp.equivFunOnFinite.symm (fun j => β (Fin.natAdd k j))
  let pull : MvPolynomial (Fin (k + m)) K → MvPolynomial (Fin m) K := fun g =>
    ∑ β ∈ g.support, MvPolynomial.monomial (proj β) (g.coeff β)
  have hemb_pull : ∀ g : MvPolynomial (Fin (k + m)) K,
      (∀ i : Fin k, MonomialOrder.lex.degree g (Fin.castAdd m i) = 0) →
      emb (pull g) = g := by
    intro g h0
    dsimp only [pull, emb]
    rw [map_sum]
    conv_rhs => rw [g.as_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [MvPolynomial.rename_monomial]
    refine congrArg (fun d => MvPolynomial.monomial d (g.coeff β)) (Finsupp.ext fun t => ?_)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · change liftFinsupp (k := k) (proj β) (Fin.castAdd m i) = β (Fin.castAdd m i)
      rw [liftFinsupp_castAdd]
      exact (support_zero_of_degree_castAdd_zero h0 hβ i).symm
    · change liftFinsupp (k := k) (proj β) (Fin.natAdd k j) = β (Fin.natAdd k j)
      rw [liftFinsupp_natAdd]
      rfl
  have hpull_emb : ∀ p : MvPolynomial (Fin m) K, pull (emb p) = p := by
    intro p
    apply MvPolynomial.rename_injective (Fin.natAdd k) (Fin.natAdd_injective m k)
    refine hemb_pull (emb p) fun i => ?_
    rw [(degree_rename_natAdd p).left, liftFinsupp_castAdd]
  let G_sub : Finset (MvPolynomial (Fin (k + m)) K) :=
    G.filter (fun g => ∀ i : Fin k, MonomialOrder.lex.degree g (Fin.castAdd m i) = 0)
  let G_elim : Finset (MvPolynomial (Fin m) K) := G_sub.image pull
  have hmem_iff : ∀ p : MvPolynomial (Fin m) K, p ∈ G_elim ↔ emb p ∈ G := by
    intro p
    rw [Finset.mem_image]
    constructor
    · rintro ⟨g, hg_sub, rfl⟩
      have hg := Finset.mem_filter.mp hg_sub
      rw [hemb_pull g hg.right]
      exact hg.left
    · intro hpG
      refine ⟨emb p, Finset.mem_filter.mpr ⟨hpG, fun i => ?_⟩, hpull_emb p⟩
      rw [(degree_rename_natAdd p).left, liftFinsupp_castAdd]
  have hgb_elim : IsGroebnerBasis MonomialOrder.lex (Ideal.comap emb.toRingHom I) G_elim := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      exact hG.left ((hmem_iff p).mp hp)
    · intro p hp hp0
      have hne := hG.right.left (emb p) ((hmem_iff p).mp hp)
      rw [hp0, map_zero] at hne
      exact hne rfl
    · intro f hfI hf0
      have hembf0 : emb f ≠ 0 := fun h0 =>
        hf0 (MvPolynomial.rename_injective (Fin.natAdd k) (Fin.natAdd_injective m k)
          (h0.trans (map_zero emb).symm))
      obtain ⟨g, hgG, hle⟩ := hG.right.right (emb f) hfI hembf0
      rw [(degree_rename_natAdd f).left] at hle
      have hg0 : ∀ i : Fin k, MonomialOrder.lex.degree g (Fin.castAdd m i) = 0 := by
        intro i
        have hli := hle (Fin.castAdd m i)
        rw [liftFinsupp_castAdd] at hli
        exact Nat.le_zero.mp hli
      let p := pull g
      have hp_eq : emb p = g := hemb_pull g hg0
      have hp_mem : p ∈ G_elim := (hmem_iff p).mpr (hp_eq.symm ▸ hgG)
      refine ⟨p, hp_mem, ?_⟩
      rw [← liftFinsupp_le_iff (k := k), ← (degree_rename_natAdd p).left, hp_eq]
      exact hle
  refine ⟨G_elim, hmem_iff, ?_, hgb_elim, ?_⟩
  · intro g hgG
    constructor
    · rintro ⟨p, _, rfl⟩ i
      rw [(degree_rename_natAdd p).left, liftFinsupp_castAdd]
    · intro h0
      refine ⟨pull g, ?_, hemb_pull g h0⟩
      exact (hmem_iff (pull g)).mpr ((hemb_pull g h0).symm ▸ hgG)
  · rintro ⟨_, hGmonic, hGred⟩
    refine ⟨hgb_elim, ?_, ?_⟩
    · intro p hp
      rw [MonomialOrder.Monic, ← (degree_rename_natAdd p).right]
      exact hGmonic (emb p) ((hmem_iff p).mp hp)
    · intro p hp q hq hqp α hα hle
      have hne_emb : emb q ≠ emb p := fun heq =>
        hqp (MvPolynomial.rename_injective (Fin.natAdd k) (Fin.natAdd_injective m k) heq)
      have hα_emb : liftFinsupp (k := k) α ∈ (emb p).support := by
        rw [MvPolynomial.mem_support_iff, coeff_rename_natAdd_lift]
        exact MvPolynomial.mem_support_iff.mp hα
      have hle_emb : MonomialOrder.lex.degree (emb q) ≤ liftFinsupp (k := k) α := by
        rw [(degree_rename_natAdd q).left, liftFinsupp_le_iff]
        exact hle
      exact hGred (emb p) ((hmem_iff p).mp hp) (emb q) ((hmem_iff q).mp hq) hne_emb
        (liftFinsupp (k := k) α) hα_emb hle_emb

/-! ### 4. F. S. Macaulay's (1927) basis and D. Hilbert's (1890) Hilbert polynomial theorem -/

/-- Standard monomials of an ideal `I` under `ord` (exponent vectors outside `leadMonoideal`). -/
@[expose] def stdMonoms {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n →₀ ℕ) :=
  {α : Fin n →₀ ℕ | α ∉ leadMonoideal ord I}

/-- Explicit description of `stdMonoms ord I` from any Gröbner basis `G` of `I`. -/
theorem stdMonoms_eq_of_isGroebnerBasis {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    {G : Finset (MvPolynomial (Fin n) K)} (hG : IsGroebnerBasis ord I G) :
    stdMonoms ord I = {α : Fin n →₀ ℕ | ∀ g ∈ G, ¬ ord.degree g ≤ α} := by
  ext α
  change α ∉ leadMonoideal ord I ↔ ∀ g ∈ G, ¬ ord.degree g ≤ α
  constructor
  · intro hnot g hgG hle
    exact hnot (isUpperSet_leadMonoideal ord I hle ⟨g, hG.left hgG, hG.right.left g hgG, rfl⟩)
  · rintro hall ⟨f, hfI, hf0, rfl⟩
    obtain ⟨g, hgG, hle⟩ := hG.right.right f hfI hf0
    exact hall g hgG hle

private lemma stdMonoms_linearIndependent {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) :
    LinearIndependent K (fun α : stdMonoms ord I =>
      Ideal.Quotient.mk I (MvPolynomial.monomial α.val (1 : K))) := by
  rw [linearIndependent_iff']
  intro s c hsum α hαs
  let r : MvPolynomial (Fin n) K := ∑ β ∈ s, c β • MvPolynomial.monomial β.val (1 : K)
  have hmk : Ideal.Quotient.mk I r = 0 := by
    have hq : (Ideal.Quotient.mkₐ K I) r =
        ∑ β ∈ s, c β • Ideal.Quotient.mk I (MvPolynomial.monomial β.val (1 : K)) := by
      dsimp only [r]
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_smul]
      rfl
    exact hq.trans hsum
  have hrI : r ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hmk
  have hcoeff : ∀ γ : Fin n →₀ ℕ, r.coeff γ = ∑ β ∈ s, if β.val = γ then c β else 0 := by
    intro γ
    dsimp only [r]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_monomial, smul_eq_mul]
    simp only [mul_ite, mul_one, mul_zero]
    exact if_congr eq_comm rfl rfl
  have hr0 : r = 0 := by
    by_contra hne
    have hlm_mem : ord.degree r ∈ leadMonoideal ord I := ⟨r, hrI, hne, rfl⟩
    have hlc_ne : r.coeff (ord.degree r) ≠ 0 := ord.coeff_degree_ne_zero_iff.mpr hne
    rw [hcoeff] at hlc_ne
    obtain ⟨β, _, hβne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlc_ne
    by_cases heq : β.val = ord.degree r
    · exact β.property (heq ▸ hlm_mem)
    · simp only [heq, ↓reduceIte] at hβne
      exact hβne rfl
  have hα_coeff : r.coeff α.val = c α := by
    rw [hcoeff, Finset.sum_eq_single α]
    · simp only [↓reduceIte]
    · intro β _ hβα
      simp only [show ¬ β.val = α.val from fun heq => hβα (Subtype.ext heq), ↓reduceIte]
    · intro hnot
      exact False.elim (hnot hαs)
  rw [hr0, AddMonoidAlgebra.coeff_zero, zero_apply] at hα_coeff
  exact hα_coeff.symm

private lemma mk_eq_sum_support_monomial {n : ℕ} {K : Type u} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (r : MvPolynomial (Fin n) K) :
    Ideal.Quotient.mk I r =
      ∑ α ∈ r.support, r.coeff α • Ideal.Quotient.mk I (MvPolynomial.monomial α (1 : K)) := by
  conv_lhs => rw [r.as_sum]
  change (Ideal.Quotient.mkₐ K I) (∑ α ∈ r.support, MvPolynomial.monomial α (r.coeff α)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hsmul : MvPolynomial.monomial α (r.coeff α) =
      r.coeff α • MvPolynomial.monomial α (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul]
  rfl

private lemma stdMonoms_span_top {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) :
    ⊤ ≤ Submodule.span K (Set.range (fun α : stdMonoms ord I =>
      Ideal.Quotient.mk I (MvPolynomial.monomial α.val (1 : K)))) := by
  intro x _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨G, hG⟩ := (exists_isGroebnerBasis_and_span ord I).left
  let r := groebnerNormalForm ord hG f
  have hnf := groebnerNormalForm_spec ord hG f
  have hmk_eq : Ideal.Quotient.mk I f = Ideal.Quotient.mk I r := Ideal.Quotient.eq.mpr hnf.left
  have hrem := (isNormalRem_iff_not_mem_leadMonoideal hG r).mp hnf.right
  rw [hmk_eq, mk_eq_sum_support_monomial I r]
  refine Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨⟨α, hrem α hα⟩, rfl⟩

/-- F. S. Macaulay's (1927) standard-monomial quotient basis: the cosets `X^α mod I` for
`α ∈ stdMonoms ord I` form a `K`-basis of `MvPolynomial (Fin n) K ⧸ I`. -/
noncomputable def macaulayQuotientBasis {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) :
    Module.Basis (stdMonoms ord I) K (MvPolynomial (Fin n) K ⧸ I) :=
  Module.Basis.mk (stdMonoms_linearIndependent ord I) (stdMonoms_span_top ord I)

/-- Evaluation of `macaulayQuotientBasis` at a standard monomial `α`. -/
@[simp] theorem macaulayQuotientBasis_apply {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) (α : stdMonoms ord I) :
    macaulayQuotientBasis ord I α =
      Ideal.Quotient.mk I (MvPolynomial.monomial α.val (1 : K)) :=
  Module.Basis.mk_apply _ _ α

/-- Macaulay's zero-dimensionality pure-power criterion (`iff`) and exact quotient dimension:
`MvPolynomial (Fin n) K ⧸ I` is finite-dimensional over `K` iff `leadMonoideal ord I` contains a
pure power `Finsupp.single i d` for every variable `i : Fin n`, in which case its `K`-dimension
equals `(stdMonoms ord I).ncard`. -/
theorem macaulay_basis_and_finiteDimensional_iff {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) :
    (FiniteDimensional K (MvPolynomial (Fin n) K ⧸ I) ↔
      ∀ i : Fin n, ∃ d : ℕ, Finsupp.single i d ∈ leadMonoideal ord I) ∧
    (FiniteDimensional K (MvPolynomial (Fin n) K ⧸ I) →
      Module.finrank K (MvPolynomial (Fin n) K ⧸ I) = (stdMonoms ord I).ncard) := by
  constructor
  · constructor
    · intro hfd i
      have : Finite (stdMonoms ord I) :=
        Module.Finite.finite_basis (macaulayQuotientBasis ord I)
      have hfin : (stdMonoms ord I).Finite := Set.toFinite (stdMonoms ord I)
      by_contra hno
      push Not at hno
      let ray : ℕ → Fin n →₀ ℕ := fun d => Finsupp.single i d
      have hray_inj : Function.Injective ray := Finsupp.single_injective i
      have hray_sub : Set.range ray ⊆ stdMonoms ord I := by
        rintro _ ⟨d, rfl⟩
        exact hno d
      exact (Set.infinite_range_of_injective hray_inj) (hfin.subset hray_sub)
    · intro hpure
      let bound : Fin n → ℕ := fun i => Classical.choose (hpure i)
      have hbound : ∀ i : Fin n, Finsupp.single i (bound i) ∈ leadMonoideal ord I :=
        fun i => Classical.choose_spec (hpure i)
      let box : Finset (Fin n → ℕ) := Fintype.piFinset fun i => Finset.range (bound i)
      have hsub : stdMonoms ord I ⊆
          Finsupp.equivFunOnFinite.symm '' (box : Set (Fin n → ℕ)) := by
        intro α hα
        refine ⟨Finsupp.equivFunOnFinite α, ?_, Finsupp.equivFunOnFinite.symm_apply_apply α⟩
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        by_contra hge
        push Not at hge
        have hle : Finsupp.single i (bound i) ≤ α := by
          intro j
          by_cases hji : j = i
          · subst hji
            rw [Finsupp.single_eq_same]
            exact hge
          · rw [Finsupp.single_eq_of_ne hji]
            exact Nat.zero_le _
        exact hα (isUpperSet_leadMonoideal ord I hle (hbound i))
      have hfin : (stdMonoms ord I).Finite :=
        (box.finite_toSet.image Finsupp.equivFunOnFinite.symm).subset hsub
      have : Fintype (stdMonoms ord I) := hfin.fintype
      exact Module.Finite.of_basis (macaulayQuotientBasis ord I)
  · intro hfd
    have : Finite (stdMonoms ord I) :=
      Module.Finite.finite_basis (macaulayQuotientBasis ord I)
    have : Fintype (stdMonoms ord I) := Fintype.ofFinite (stdMonoms ord I)
    rw [Module.finrank_eq_card_basis (macaulayQuotientBasis ord I), Set.fintypeCard_eq_ncard]

/-- Monomial Hilbert function `hilbertMonoFunc M d = #{α : Fin n →₀ ℕ | α.degree = d ∧ α ∉ M}`. -/
@[expose] noncomputable def hilbertMonoFunc {n : ℕ} (M : Set (Fin n →₀ ℕ)) (d : ℕ) : ℕ :=
  Set.ncard {α : Fin n →₀ ℕ | α.degree = d ∧ α ∉ M}

/-- Computable Hilbert function for a finite monomial generator set `B : Finset (Fin n →₀ ℕ)`. -/
@[expose] def hilbertBasisFunc {n : ℕ} (B : Finset (Fin n →₀ ℕ)) (d : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter fun α =>
    (∑ i : Fin n, α i) = d ∧ ∀ β ∈ B, ¬ ∀ i : Fin n, β i ≤ α i).card

/-- Agreement of `hilbertMonoFunc` on `upperClosure B` with computable `hilbertBasisFunc B`. -/
theorem hilbertMonoFunc_upperClosure_eq_hilbertBasisFunc {n : ℕ}
    (B : Finset (Fin n →₀ ℕ)) (d : ℕ) :
    hilbertMonoFunc (upperClosure (B : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ)) d =
      hilbertBasisFunc B d := by
  unfold hilbertMonoFunc hilbertBasisFunc
  let F : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter fun α =>
      (∑ i : Fin n, α i) = d ∧ ∀ β ∈ B, ¬ ∀ i : Fin n, β i ≤ α i
  have hset :
      {α : Fin n →₀ ℕ | α.degree = d ∧ α ∉ (upperClosure (B : Set (Fin n →₀ ℕ)) : Set _)} =
        Finsupp.equivFunOnFinite.symm '' (F : Set (Fin n → ℕ)) := by
    ext α
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_upperClosure,
      Set.mem_image, F, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨hdeg, hnot⟩
      refine ⟨Finsupp.equivFunOnFinite α, ⟨fun i => ?_, ?_, fun β hβ hle => hnot ⟨β, hβ, hle⟩⟩,
        Finsupp.equivFunOnFinite.symm_apply_apply α⟩
      · have hle : Finsupp.equivFunOnFinite α i ≤ α.degree := Finsupp.le_degree i α
        omega
      · exact (Finsupp.degree_eq_sum α).symm.trans hdeg
    · rintro ⟨f, ⟨_, hsum, hall⟩, rfl⟩
      refine ⟨(Finsupp.degree_eq_sum _).trans hsum, ?_⟩
      rintro ⟨β, hβ, hle⟩
      exact hall β hβ hle
  rw [hset, Set.ncard_image_of_injective _ Finsupp.equivFunOnFinite.symm.injective,
    Set.ncard_coe_finset]

private lemma ncard_split_coord_zero_pos {n : ℕ} (P : (Fin n →₀ ℕ) → Prop) (i₀ : Fin n)
    (hfin : {γ : Fin n →₀ ℕ | P γ}.Finite) :
    Set.ncard {γ : Fin n →₀ ℕ | P γ} =
      Set.ncard {γ : Fin n →₀ ℕ | P γ ∧ γ i₀ = 0} +
        Set.ncard {γ : Fin n →₀ ℕ | P γ ∧ 1 ≤ γ i₀} := by
  have hunion : {γ : Fin n →₀ ℕ | P γ} =
      {γ : Fin n →₀ ℕ | P γ ∧ γ i₀ = 0} ∪ {γ : Fin n →₀ ℕ | P γ ∧ 1 ≤ γ i₀} := by
    ext γ
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases hz : γ i₀ = 0
      · exact Or.inl ⟨h, hz⟩
      · exact Or.inr ⟨h, Nat.pos_of_ne_zero hz⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint {γ : Fin n →₀ ℕ | P γ ∧ γ i₀ = 0} {γ : Fin n →₀ ℕ | P γ ∧ 1 ≤ γ i₀} := by
    rw [Set.disjoint_left]
    rintro γ ⟨_, h0⟩ ⟨_, h1⟩
    omega
  rw [hunion, Set.ncard_union_eq hdisj (hfin.subset fun _ h => h.left)
    (hfin.subset fun _ h => h.left)]

private lemma insertNthFinsupp_spec {n : ℕ} (i₀ : Fin (n + 1)) (β : Fin n →₀ ℕ) :
    let γ : Fin (n + 1) →₀ ℕ := β.mapDomain i₀.succAbove
    γ.degree = β.degree ∧ γ i₀ = 0 ∧ ∀ k : Fin n, γ (i₀.succAbove k) = β k := by
  intro γ
  refine ⟨Finsupp.degree_mapDomain _ β, ?_, fun k =>
    Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective β k⟩
  refine Finsupp.mapDomain_of_notMem_range β i₀ ?_
  rintro ⟨k, hk⟩
  exact Fin.succAbove_ne i₀ k hk

private lemma mapDomain_succAbove_of_apply_zero {n : ℕ} (i₀ : Fin (n + 1))
    {γ : Fin (n + 1) →₀ ℕ} (hzero : γ i₀ = 0) :
    Finsupp.mapDomain i₀.succAbove
      (Finsupp.equivFunOnFinite.symm fun k : Fin n => γ (i₀.succAbove k)) = γ := by
  ext j
  refine Fin.succAboveCases (α := fun j => _ = γ j) i₀ ?_ ?_ j
  · rw [(insertNthFinsupp_spec i₀ _).right.left, hzero]
  · intro k
    rw [(insertNthFinsupp_spec i₀ _).right.right k]
    rfl

private lemma finsupp_sub_single_add_single {n : ℕ} (i₀ : Fin n) {γ : Fin n →₀ ℕ}
    (hpos : 1 ≤ γ i₀) :
    (γ - Finsupp.single i₀ 1) + Finsupp.single i₀ 1 = γ := by
  ext j
  simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
  by_cases hj : j = i₀
  · subst hj
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne hj, Nat.sub_zero, add_zero]

private lemma stars_and_bars_ncard : ∀ (n d : ℕ),
    Set.ncard {α : Fin (n + 1) →₀ ℕ | α.degree = d} = Nat.choose (d + n) n
  | 0, d => by
    have hset : {α : Fin 1 →₀ ℕ | α.degree = d} = {Finsupp.single 0 d} := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        refine Finsupp.ext fun i => ?_
        rw [Fin.eq_zero i, Finsupp.single_eq_same, ← h, Finsupp.degree_eq_sum, Fin.sum_univ_one]
      · rintro rfl
        exact Finsupp.degree_single 0 d
    rw [hset, Set.ncard_singleton, Nat.choose_zero_right]
  | n + 1, 0 => by
    have hset : {α : Fin (n + 2) →₀ ℕ | α.degree = 0} = {0} := by
      ext α
      simp only [Set.mem_ofPred_eq, Finsupp.degree_eq_zero_iff, Set.mem_singleton_iff]
    rw [hset, Set.ncard_singleton, Nat.zero_add, Nat.choose_self]
  | n + 1, d + 1 => by
    let i₀ : Fin (n + 2) := Fin.last (n + 1)
    let ins : (Fin (n + 1) →₀ ℕ) → (Fin (n + 2) →₀ ℕ) := Finsupp.mapDomain i₀.succAbove
    let bump : (Fin (n + 2) →₀ ℕ) → (Fin (n + 2) →₀ ℕ) := fun γ => γ + Finsupp.single i₀ 1
    let S₀ : Set (Fin (n + 2) →₀ ℕ) := {α | α.degree = d + 1 ∧ α i₀ = 0}
    let S₁ : Set (Fin (n + 2) →₀ ℕ) := {α | α.degree = d + 1 ∧ 1 ≤ α i₀}
    have hS0_img : S₀ = ins '' {β : Fin (n + 1) →₀ ℕ | β.degree = d + 1} := by
      ext α
      simp only [S₀, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hdeg, hzero⟩
        let β : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun k => α (i₀.succAbove k))
        have hins_eq : ins β = α := mapDomain_succAbove_of_apply_zero i₀ hzero
        refine ⟨β, ?_, hins_eq⟩
        rw [← Finsupp.degree_mapDomain i₀.succAbove β]
        exact (congrArg Finsupp.degree hins_eq).trans hdeg
      · rintro ⟨β, hβ, rfl⟩
        exact ⟨(insertNthFinsupp_spec i₀ β).left.trans hβ, (insertNthFinsupp_spec i₀ β).right.left⟩
    have hS1_img : S₁ = bump '' {γ : Fin (n + 2) →₀ ℕ | γ.degree = d} := by
      ext α
      simp only [S₁, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hdeg, hpos⟩
        let γ : Fin (n + 2) →₀ ℕ := α - Finsupp.single i₀ 1
        have hbump_eq : bump γ = α := finsupp_sub_single_add_single i₀ hpos
        refine ⟨γ, ?_, hbump_eq⟩
        have hd : (bump γ).degree = γ.degree + 1 := by
          dsimp only [bump]
          rw [map_add, Finsupp.degree_single]
        rw [hbump_eq, hdeg] at hd
        omega
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨by dsimp only [bump]; rw [map_add, Finsupp.degree_single, hγ], ?_⟩
        dsimp only [bump]
        simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        omega
    have hcard : Set.ncard {α : Fin (n + 2) →₀ ℕ | α.degree = d + 1} = S₀.ncard + S₁.ncard :=
      ncard_split_coord_zero_pos (fun α => α.degree = d + 1) i₀ (Finsupp.finite_of_degree_eq _)
    rw [hS0_img, Set.ncard_image_of_injective _
        (Finsupp.mapDomain_injective Fin.succAbove_right_injective),
      hS1_img, Set.ncard_image_of_injective _ (add_left_injective _)] at hcard
    rw [hcard, stars_and_bars_ncard n (d + 1), stars_and_bars_ncard (n + 1) d]
    have h1 : d + 1 + n = d + n + 1 := by omega
    have h2 : d + (n + 1) = d + n + 1 := by omega
    have h3 : d + 1 + (n + 1) = d + n + 1 + 1 := by omega
    rw [h1, h2, h3]
    exact (Nat.choose_succ_succ (d + n + 1) n).symm

/-- Stars-and-bars Hilbert function of the empty monomial set in `n + 1` variables:
`hilbertMonoFunc ∅ d = C(d + n, n)`. -/
theorem hilbertMonoFunc_empty (n d : ℕ) :
    hilbertMonoFunc (∅ : Set (Fin (n + 1) →₀ ℕ)) d = Nat.choose (d + n) n := by
  unfold hilbertMonoFunc
  have hset : {α : Fin (n + 1) →₀ ℕ | α.degree = d ∧ α ∉ (∅ : Set _)} =
      {α : Fin (n + 1) →₀ ℕ | α.degree = d} := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, not_false_eq_true, and_true]
  rw [hset, stars_and_bars_ncard]

private lemma empty_hilbertPoly_exists (n : ℕ) :
    ∃ P : Polynomial ℚ, (P = 0 ∨ P.natDegree < n + 1) ∧
      ∀ d : ℕ, ((hilbertMonoFunc (∅ : Set (Fin (n + 1) →₀ ℕ)) d : ℕ) : ℚ) = P.eval (d : ℚ) := by
  let P : Polynomial ℚ := (Polynomial.binomPoly ℚ n).comp (Polynomial.X + Polynomial.C (n : ℚ))
  have hdeg : P.natDegree = n := by
    dsimp only [P]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_binomPoly,
      Polynomial.natDegree_X_add_C, mul_one]
  refine ⟨P, Or.inr (by rw [hdeg]; exact Nat.lt_succ_self n), fun d => ?_⟩
  rw [hilbertMonoFunc_empty]
  dsimp only [P]
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    ← Nat.cast_add, Polynomial.eval_binomPoly_natCast_of_charZero]

private lemma poly_unique_eventually_eq_nat (f : ℕ → ℚ) {P Q : Polynomial ℚ} {D₁ D₂ : ℕ}
    (hP : ∀ d : ℕ, D₁ ≤ d → f d = P.eval (d : ℚ))
    (hQ : ∀ d : ℕ, D₂ ≤ d → f d = Q.eval (d : ℚ)) : P = Q := by
  have hsub : P - Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    let D := max D₁ D₂
    let g : ℕ → ℚ := fun k => ((D + k : ℕ) : ℚ)
    have hginj : Function.Injective g := fun k₁ k₂ h => by
      have hnat : D + k₁ = D + k₂ := Nat.cast_injective h
      omega
    have hsub_roots : Set.range g ⊆ {x : ℚ | Polynomial.IsRoot (P - Q) x} := by
      rintro _ ⟨k, rfl⟩
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub]
      have h1 := hP (D + k) (le_trans (le_max_left D₁ D₂) (Nat.le_add_right D k))
      have h2 := hQ (D + k) (le_trans (le_max_right D₁ D₂) (Nat.le_add_right D k))
      rw [← h1, ← h2, sub_self]
    exact (Set.infinite_range_of_injective hginj).mono hsub_roots
  exact sub_eq_zero.mp hsub

private lemma monoideal_ssupset_wf (n : ℕ) :
    WellFounded (fun A B : {M : Set (Fin n →₀ ℕ) // IsUpperSet M} => B.val ⊂ A.val) := by
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  obtain ⟨N, hN⟩ := dickson_monoideal_acc (fun k => (f k).val) (fun k => (f k).property)
    fun k => (f.map_rel_iff.mpr (Nat.lt_succ_self k)).subset
  exact (f.map_rel_iff.mpr (Nat.lt_succ_self N)).ne (hN (N + 1) (Nat.le_succ N)).symm

private lemma hilbertMonoFunc_exists_poly : ∀ (n : ℕ) (M : Set (Fin n →₀ ℕ)), IsUpperSet M →
    ∃ P : Polynomial ℚ, (P = 0 ∨ P.natDegree < n) ∧
      ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d → ((hilbertMonoFunc M d : ℕ) : ℚ) = P.eval (d : ℚ)
  | 0, M, _ => by
    refine ⟨0, Or.inl rfl, 1, fun d hd => ?_⟩
    rw [Polynomial.eval_zero]
    have hempty : {α : Fin 0 →₀ ℕ | α.degree = d ∧ α ∉ M} = ∅ := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hdeg
      have h0 : α.degree = 0 := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.sum_empty
      omega
    unfold hilbertMonoFunc
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
  | n + 1, M, hM => by
    have ih_n := hilbertMonoFunc_exists_poly n
    suffices h : ∀ A : {S : Set (Fin (n + 1) →₀ ℕ) // IsUpperSet S},
        ∃ P : Polynomial ℚ, (P = 0 ∨ P.natDegree < n + 1) ∧
          ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d → ((hilbertMonoFunc A.val d : ℕ) : ℚ) = P.eval (d : ℚ) from
      h ⟨M, hM⟩
    intro A
    induction A using (monoideal_ssupset_wf (n + 1)).induction with
    | h A ih_M =>
      by_cases hAempty : A.val = ∅
      · obtain ⟨P, hdeg, heval⟩ := empty_hilbertPoly_exists n
        rw [hAempty]
        exact ⟨P, hdeg, 0, fun d _ => heval d⟩
      · by_cases h0 : (0 : Fin (n + 1) →₀ ℕ) ∈ A.val
        · refine ⟨0, Or.inl rfl, 0, fun d _ => ?_⟩
          rw [Polynomial.eval_zero]
          have hempty : {α : Fin (n + 1) →₀ ℕ | α.degree = d ∧ α ∉ A.val} = ∅ := by
            ext α
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
            intro _
            exact A.property zero_le h0
          unfold hilbertMonoFunc
          rw [hempty, Set.ncard_empty, Nat.cast_zero]
        · obtain ⟨α₀, hα₀⟩ := Set.ne_empty_iff_nonempty.mp hAempty
          obtain ⟨α, hαmin, _⟩ := exists_minElem_le A.val hα₀
          have hαne0 : α ≠ 0 := fun heq => h0 (heq ▸ hαmin.left)
          obtain ⟨i₀, hi₀_mem⟩ := Finsupp.support_nonempty_iff.mpr hαne0
          have hi₀ : 1 ≤ α i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀_mem)
          let ins : (Fin n →₀ ℕ) → (Fin (n + 1) →₀ ℕ) := Finsupp.mapDomain i₀.succAbove
          let M₀ : Set (Fin n →₀ ℕ) := {β : Fin n →₀ ℕ | ins β ∈ A.val}
          have hM₀ : IsUpperSet M₀ := fun β₁ β₂ hle h1 =>
            A.property (Finsupp.mapDomain_mono hle) h1
          let bump : (Fin (n + 1) →₀ ℕ) → (Fin (n + 1) →₀ ℕ) := fun γ => γ + Finsupp.single i₀ 1
          let M₁ : Set (Fin (n + 1) →₀ ℕ) := {γ : Fin (n + 1) →₀ ℕ | bump γ ∈ A.val}
          have hM₁ : IsUpperSet M₁ := fun γ₁ γ₂ hle h1 =>
            A.property (add_le_add_left hle _) h1
          have hssub : A.val ⊂ M₁ := by
            refine ⟨fun γ hγ => A.property le_self_add hγ, fun hsub => ?_⟩
            let α' : Fin (n + 1) →₀ ℕ := α - Finsupp.single i₀ 1
            have hα'_add : bump α' = α := finsupp_sub_single_add_single i₀ hi₀
            have hα'_A : α' ∈ A.val := hsub (show bump α' ∈ A.val by rw [hα'_add]; exact hαmin.left)
            have hα'_eq : α' = α := hαmin.right α' hα'_A tsub_le_self
            have hi_eq := congrArg (fun f : Fin (n + 1) →₀ ℕ => f i₀) hα'_eq
            dsimp only [α'] at hi_eq
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at hi_eq
            omega
          have hrec : ∀ d' : ℕ,
              hilbertMonoFunc A.val (d' + 1) =
                hilbertMonoFunc M₀ (d' + 1) + hilbertMonoFunc M₁ d' := by
            intro d'
            let S₀ : Set (Fin (n + 1) →₀ ℕ) :=
              {γ | (γ.degree = d' + 1 ∧ γ ∉ A.val) ∧ γ i₀ = 0}
            let S₁ : Set (Fin (n + 1) →₀ ℕ) :=
              {γ | (γ.degree = d' + 1 ∧ γ ∉ A.val) ∧ 1 ≤ γ i₀}
            have hS0_img : S₀ = ins '' {β : Fin n →₀ ℕ | β.degree = d' + 1 ∧ β ∉ M₀} := by
              ext γ
              simp only [S₀, M₀, Set.mem_image, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨⟨hdeg, hnotA⟩, hzi⟩
                let β : Fin n →₀ ℕ :=
                  Finsupp.equivFunOnFinite.symm (fun k => γ (i₀.succAbove k))
                have hins_eq : ins β = γ := mapDomain_succAbove_of_apply_zero i₀ hzi
                refine ⟨β, ⟨?_, fun hmem => hnotA (hins_eq ▸ hmem)⟩, hins_eq⟩
                rw [← Finsupp.degree_mapDomain i₀.succAbove β]
                exact (congrArg Finsupp.degree hins_eq).trans hdeg
              · rintro ⟨β, ⟨hβdeg, hβnot⟩, rfl⟩
                exact ⟨⟨(insertNthFinsupp_spec i₀ β).left.trans hβdeg, hβnot⟩,
                  (insertNthFinsupp_spec i₀ β).right.left⟩
            have hS1_img : S₁ = bump '' {γ : Fin (n + 1) →₀ ℕ | γ.degree = d' ∧ γ ∉ M₁} := by
              ext γ
              simp only [S₁, M₁, Set.mem_image, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨⟨hdeg, hnotA⟩, hpos⟩
                let γ' : Fin (n + 1) →₀ ℕ := γ - Finsupp.single i₀ 1
                have hbump_eq : bump γ' = γ := finsupp_sub_single_add_single i₀ hpos
                refine ⟨γ', ⟨?_, fun hmem => hnotA (hbump_eq ▸ hmem)⟩, hbump_eq⟩
                have hd : (bump γ').degree = γ'.degree + 1 := by
                  dsimp only [bump]
                  rw [map_add, Finsupp.degree_single]
                rw [hbump_eq, hdeg] at hd
                omega
              · rintro ⟨γ', ⟨hdeg', hnotM₁⟩, rfl⟩
                refine ⟨⟨by dsimp only [bump]; rw [map_add, Finsupp.degree_single, hdeg'], hnotM₁⟩,
                  ?_⟩
                dsimp only [bump]
                simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same]
                omega
            unfold hilbertMonoFunc
            have hfinS : {γ : Fin (n + 1) →₀ ℕ | γ.degree = d' + 1 ∧ γ ∉ A.val}.Finite :=
              (Finsupp.finite_of_degree_eq _).subset fun _ h => h.left
            rw [ncard_split_coord_zero_pos _ i₀ hfinS]
            change S₀.ncard + S₁.ncard = _
            rw [hS0_img, Set.ncard_image_of_injective _
                (Finsupp.mapDomain_injective Fin.succAbove_right_injective),
              hS1_img, Set.ncard_image_of_injective _ (add_left_injective _)]
          obtain ⟨P₀, hdeg₀, D₀, hD₀⟩ := ih_n M₀ hM₀
          obtain ⟨P₁, hdeg₁, D₁, hD₁⟩ := ih_M ⟨M₁, hM₁⟩ hssub
          let P : Polynomial ℚ := P₀ + P₁.comp (Polynomial.X - 1)
          have hdeg_comp : P₁.comp (Polynomial.X - 1) = 0 ∨
              (P₁.comp (Polynomial.X - 1)).natDegree < n + 1 := by
            rcases hdeg₁ with rfl | hlt1
            · exact Or.inl Polynomial.zero_comp
            · right
              have hle : (P₁.comp (Polynomial.X - 1)).natDegree ≤
                  P₁.natDegree * (Polynomial.X - 1 : Polynomial ℚ).natDegree :=
                Polynomial.natDegree_comp_le
              rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one] at hle
              exact lt_of_le_of_lt hle hlt1
          have hdeg_P : P = 0 ∨ P.natDegree < n + 1 := by
            rcases hdeg₀ with hP0 | hlt0
            · rw [show P = P₁.comp (Polynomial.X - 1) by dsimp only [P]; rw [hP0, zero_add]]
              exact hdeg_comp
            · rcases hdeg_comp with hP1c | hlt1c
              · rw [show P = P₀ by dsimp only [P]; rw [hP1c, add_zero]]
                exact Or.inr (Nat.lt_trans hlt0 (Nat.lt_succ_self n))
              · exact Or.inr (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
                  (max_lt (Nat.lt_trans hlt0 (Nat.lt_succ_self n)) hlt1c))
          refine ⟨P, hdeg_P, max D₀ (D₁ + 1), fun d hd => ?_⟩
          have hd1 : 1 ≤ d := le_trans (Nat.le_add_left 1 D₁) (le_trans (le_max_right D₀ _) hd)
          obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd1)
          have hd0 : D₀ ≤ d' + 1 := le_trans (le_max_left D₀ (D₁ + 1)) hd
          have hd1' : D₁ ≤ d' := by
            have := le_trans (le_max_right D₀ (D₁ + 1)) hd
            omega
          rw [hrec d', Nat.cast_add, hD₀ (d' + 1) hd0, hD₁ d' hd1']
          dsimp only [P]
          rw [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_one]
          congr 2
          push_cast
          ring

/-- D. Hilbert's (1890) monomial Hilbert polynomial theorem (`∃!`): for every monomial upper set
`M : Set (Fin n →₀ ℕ)`, there exists a unique polynomial `P : Polynomial ℚ` that eventually agrees
with `d ↦ (hilbertMonoFunc M d : ℚ)`, and `P` satisfies `P = 0 ∨ P.natDegree < n`. -/
theorem hilbert_monoideal_polynomial_existsUnique {n : ℕ} {M : Set (Fin n →₀ ℕ)}
    (hM : IsUpperSet M) :
    (∃! P : Polynomial ℚ,
      ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d → ((hilbertMonoFunc M d : ℕ) : ℚ) = P.eval (d : ℚ)) ∧
    ∀ (P : Polynomial ℚ) (D₀ : ℕ),
      (∀ d : ℕ, D₀ ≤ d → ((hilbertMonoFunc M d : ℕ) : ℚ) = P.eval (d : ℚ)) →
        P = 0 ∨ P.natDegree < n := by
  obtain ⟨P₀, hdeg₀, D₀, hD₀⟩ := hilbertMonoFunc_exists_poly n M hM
  refine ⟨⟨P₀, ⟨D₀, hD₀⟩, fun P ⟨D, hD⟩ =>
      poly_unique_eventually_eq_nat (fun d => ((hilbertMonoFunc M d : ℕ) : ℚ)) hD hD₀⟩, ?_⟩
  intro P D hD
  have hPeq : P = P₀ :=
    poly_unique_eventually_eq_nat (fun d => ((hilbertMonoFunc M d : ℕ) : ℚ)) hD hD₀
  rwa [hPeq]

/-- Degree-`d` graded piece of `MvPolynomial (Fin n) K ⧸ I` (image of homogeneous degree-`d`
polynomials under `Ideal.Quotient.mkₐ K I`). -/
@[expose] noncomputable def homogQuotPiece {n : ℕ} {K : Type u} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K ⧸ I) :=
  Submodule.map (Ideal.Quotient.mkₐ K I).toLinearMap
    (MvPolynomial.homogeneousSubmodule (Fin n) K d)

section GradedHilbert

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma finrank_homogQuotPiece_eq_hilbertMonoFunc {n : ℕ} {K : Type u} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (ord : MonomialOrder.{0, v} (Fin n)) (d : ℕ) :
    Module.finrank K (homogQuotPiece I d) = hilbertMonoFunc (leadMonoideal ord I) d := by
  let stdDeg : Set (Fin n →₀ ℕ) := {α : Fin n →₀ ℕ | α.degree = d ∧ α ∉ leadMonoideal ord I}
  have hfin : stdDeg.Finite := (Finsupp.finite_of_degree_eq d).subset fun _ h => h.left
  have : Fintype stdDeg := hfin.fintype
  let vec : stdDeg → homogQuotPiece I d := fun α =>
    ⟨Ideal.Quotient.mk I (MvPolynomial.monomial α.val (1 : K)),
      ⟨MvPolynomial.monomial α.val (1 : K),
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr
          (MvPolynomial.isHomogeneous_monomial 1 α.property.left),
        rfl⟩⟩
  have hli : LinearIndependent K vec := by
    rw [linearIndependent_iff']
    intro s c hsum α hαs
    have hval : (∑ β ∈ s, c β • Ideal.Quotient.mk I (MvPolynomial.monomial β.val (1 : K))) = 0 := by
      have hv := congrArg (homogQuotPiece I d).subtype hsum
      rw [map_sum, map_zero] at hv
      refine (Finset.sum_congr rfl fun β _ => ?_).symm.trans hv
      rw [map_smul]
      rfl
    let emb : stdDeg ↪ stdMonoms ord I :=
      ⟨fun β => ⟨β.val, β.property.right⟩,
        fun _ _ h => Subtype.ext (congrArg (Subtype.val : stdMonoms ord I → Fin n →₀ ℕ) h)⟩
    let : DecidableEq (stdMonoms ord I) := Classical.decEq _
    have hli_full := linearIndependent_iff'.mp (stdMonoms_linearIndependent ord I)
    let s' : Finset (stdMonoms ord I) := s.map emb
    let c' : stdMonoms ord I → K := fun γ =>
      if h : ∃ β : stdDeg, emb β = γ then c (Classical.choose h) else 0
    have hsum' :
        (∑ γ ∈ s', c' γ • Ideal.Quotient.mk I (MvPolynomial.monomial γ.val (1 : K))) = 0 := by
      rw [Finset.sum_map]
      refine (Finset.sum_congr rfl fun β _ => ?_).trans hval
      dsimp only [c']
      have hex : ∃ β' : stdDeg, emb β' = emb β := ⟨β, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hch : Classical.choose hex = β := emb.injective (Classical.choose_spec hex)
      rw [hch]
      rfl
    have h0 := hli_full s' c' hsum' (emb α) (Finset.mem_map.mpr ⟨α, hαs, rfl⟩)
    dsimp only [c'] at h0
    have hex : ∃ β' : stdDeg, emb β' = emb α := ⟨α, rfl⟩
    simp only [hex, ↓reduceDIte] at h0
    have hch : Classical.choose hex = α := emb.injective (Classical.choose_spec hex)
    rwa [hch] at h0
  have hspan : ⊤ ≤ Submodule.span K (Set.range vec) := by
    rintro ⟨y, ⟨f, hf_hom, rfl⟩⟩ _
    have hf_hom' : f.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d f).mp hf_hom
    obtain ⟨G, hG⟩ := (exists_isGroebnerBasis_and_span ord I).left
    let r := groebnerNormalForm ord hG f
    have hnf := groebnerNormalForm_spec ord hG f
    have hrem := (isNormalRem_iff_not_mem_leadMonoideal hG r).mp hnf.right
    let r_d := MvPolynomial.homogeneousComponent d r
    have hsubI : f - r_d ∈ I := by
      have hhc := MvPolynomial.homogeneousComponent_mem_of_mem hI hnf.left d
      rwa [map_sub, MvPolynomial.homogeneousComponent_eq_self hf_hom'] at hhc
    have hmk_eq : Ideal.Quotient.mk I f = Ideal.Quotient.mk I r_d := Ideal.Quotient.eq.mpr hsubI
    have hmem_deg : ∀ α ∈ r_d.support, α ∈ stdDeg := by
      intro α hα
      rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hα
      exact ⟨hα.right, hrem α hα.left⟩
    let : DecidablePred (· ∈ stdDeg) := Classical.decPred _
    have heq_sub : (⟨(Ideal.Quotient.mkₐ K I).toLinearMap f, ⟨f, hf_hom, rfl⟩⟩ :
        homogQuotPiece I d) =
        ∑ α ∈ r_d.support,
          if hα : α ∈ stdDeg then r_d.coeff α • vec ⟨α, hα⟩ else 0 := by
      apply Subtype.ext
      change Ideal.Quotient.mk I f = (homogQuotPiece I d).subtype
        (∑ α ∈ r_d.support,
          if hα : α ∈ stdDeg then r_d.coeff α • vec ⟨α, hα⟩ else 0)
      rw [map_sum]
      have hterm : ∀ α ∈ r_d.support,
          (homogQuotPiece I d).subtype
            (if hα : α ∈ stdDeg then r_d.coeff α • vec ⟨α, hα⟩ else 0) =
          r_d.coeff α • Ideal.Quotient.mk I (MvPolynomial.monomial α (1 : K)) := by
        intro α hα
        simp only [hmem_deg α hα, ↓reduceDIte]
        rfl
      rw [Finset.sum_congr rfl hterm, hmk_eq, mk_eq_sum_support_monomial I r_d]
    rw [heq_sub]
    refine Submodule.sum_mem _ fun α hα => ?_
    simp only [hmem_deg α hα, ↓reduceDIte]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α, hmem_deg α hα⟩, rfl⟩)
  let b : Module.Basis stdDeg K (homogQuotPiece I d) := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis b, Set.fintypeCard_eq_ncard]
  rfl

/-- Macaulay–Hilbert theorem for homogeneous ideals: for every homogeneous ideal `I`
(`I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K)`) and EVERY `MonomialOrder (Fin n)`
`ord` (including ungraded `MonomialOrder.lex`), the graded quotient dimension equals
`hilbertMonoFunc (leadMonoideal ord I) d` in every degree `d`, and hence agrees for all `d ≥ D₀`
with a unique order-independent Hilbert polynomial `P ∈ ℚ[X]` of degree `< n`. -/
theorem hilbert_homogeneous_ideal_polynomial {n : ℕ} {K : Type u} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K)) :
    (∀ (ord : MonomialOrder.{0, v} (Fin n)) (d : ℕ),
      Module.finrank K (homogQuotPiece I d) = hilbertMonoFunc (leadMonoideal ord I) d) ∧
    ∃! P : Polynomial ℚ,
      (P = 0 ∨ P.natDegree < n) ∧
        ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d →
          ((Module.finrank K (homogQuotPiece I d) : ℕ) : ℚ) = P.eval (d : ℚ) := by
  refine ⟨fun ord d => finrank_homogQuotPiece_eq_hilbertMonoFunc I hI ord d, ?_⟩
  have hlex : ∀ d : ℕ, Module.finrank K (homogQuotPiece I d) =
      hilbertMonoFunc (leadMonoideal MonomialOrder.lex I) d :=
    fun d => finrank_homogQuotPiece_eq_hilbertMonoFunc I hI MonomialOrder.lex d
  have hM : IsUpperSet (leadMonoideal MonomialOrder.lex I) :=
    isUpperSet_leadMonoideal MonomialOrder.lex I
  obtain ⟨⟨P₀, ⟨D₀, hD₀⟩, hP₀uniq⟩, hdeg_all⟩ := hilbert_monoideal_polynomial_existsUnique hM
  refine ⟨P₀, ⟨hdeg_all P₀ D₀ hD₀, D₀, fun d hd => by
      rw [hlex d]
      exact hD₀ d hd⟩, ?_⟩
  rintro P ⟨_, D, hD⟩
  refine hP₀uniq P ⟨D, fun d hd => ?_⟩
  rw [← hlex d]
  exact hD d hd

private lemma hasZeroRem_neg {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) K)} {f : MvPolynomial (Fin n) K}
    (h : HasZeroRem ord G f) : HasZeroRem ord G (-f) := by
  obtain ⟨q, hq_eq, hq_le⟩ := h
  refine ⟨fun g => -q g, ?_, ?_⟩
  · rw [hq_eq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun g _ => (neg_mul (q g) g).symm
  · intro g hg hne
    rw [neg_mul] at hne ⊢
    rw [ord.degree_neg, ord.degree_neg]
    exact hq_le g hg (neg_ne_zero.mp hne)

private lemma hasZeroRem_zero {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    (G : Finset (MvPolynomial (Fin n) K)) : HasZeroRem ord G 0 :=
  ⟨fun _ => 0, by simp only [zero_mul, Finset.sum_const_zero],
    fun g _ h => False.elim (h (zero_mul g))⟩

private lemma hasZeroRem_single_mul {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) K)} {g₀ : MvPolynomial (Fin n) K} (hg₀ : g₀ ∈ G)
    (c : MvPolynomial (Fin n) K) : HasZeroRem ord G (c * g₀) := by
  let : DecidableEq (MvPolynomial (Fin n) K) := Classical.decEq _
  refine ⟨fun g => if g = g₀ then c else 0, ?_, ?_⟩
  · rw [Finset.sum_eq_single g₀]
    · simp only [↓reduceIte]
    · intro g _ hne
      simp only [hne, ↓reduceIte, zero_mul]
    · intro hnot
      exact False.elim (hnot hg₀)
  · intro g _ hne
    by_cases hgg : g = g₀
    · subst hgg
      simp only [↓reduceIte, le_rfl]
    · simp only [hgg, ↓reduceIte, zero_mul] at hne
      exact False.elim (hne rfl)

private lemma degree_monomial_sub_monomial {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {α β : Fin n →₀ ℕ} (hlt : α ≺[ord] β) :
    MvPolynomial.monomial α (1 : K) - MvPolynomial.monomial β 1 ≠ 0 ∧
      ord.degree (MvPolynomial.monomial α (1 : K) - MvPolynomial.monomial β 1) = β ∧
      ord.leadingCoeff (MvPolynomial.monomial α (1 : K) - MvPolynomial.monomial β 1) = -1 := by
  classical
  have hα : ord.degree (MvPolynomial.monomial α (1 : K)) = α := by
    rw [ord.degree_monomial, ite_eq_right one_ne_zero]
  have hβ : ord.degree (MvPolynomial.monomial β (1 : K)) = β := by
    rw [ord.degree_monomial, ite_eq_right one_ne_zero]
  have hlt' : ord.degree (MvPolynomial.monomial α (1 : K)) ≺[ord]
      ord.degree (-MvPolynomial.monomial β (1 : K)) := by
    rw [ord.degree_neg, hα, hβ]
    exact hlt
  have hsub : MvPolynomial.monomial α (1 : K) - MvPolynomial.monomial β 1 =
      -MvPolynomial.monomial β 1 + MvPolynomial.monomial α 1 := by ring
  have hdeg : ord.degree (MvPolynomial.monomial α (1 : K) - MvPolynomial.monomial β 1) = β := by
    rw [hsub, ord.degree_add_of_lt hlt', ord.degree_neg, hβ]
  have hlc :
      ord.leadingCoeff (MvPolynomial.monomial α (1 : K) - MvPolynomial.monomial β 1) = -1 := by
    rw [hsub, ord.leadingCoeff_add_of_lt hlt', ord.leadingCoeff_neg, ord.leadingCoeff_monomial]
  have hne : MvPolynomial.monomial α (1 : K) - MvPolynomial.monomial β 1 ≠ 0 :=
    ord.leadingCoeff_ne_zero_iff.mp (by rw [hlc]; exact neg_ne_zero.mpr one_ne_zero)
  exact ⟨hne, hdeg, hlc⟩

private lemma sPolynomial_of_lc_neg_one {n : ℕ} {K : Type u} [Field K]
    (ord : MonomialOrder (Fin n)) {g₁ g₂ : MvPolynomial (Fin n) K} {m₁ m₂ d₁ d₂ : Fin n →₀ ℕ}
    (hm₁ : ord.degree g₁ = m₁) (hc₁ : ord.leadingCoeff g₁ = -1)
    (hm₂ : ord.degree g₂ = m₂) (hc₂ : ord.leadingCoeff g₂ = -1)
    (hd₁ : m₂ - m₁ = d₁) (hd₂ : m₁ - m₂ = d₂) :
    ord.sPolynomial g₁ g₂ =
      -(MvPolynomial.monomial d₁ (1 : K) * g₁) + MvPolynomial.monomial d₂ (1 : K) * g₂ := by
  unfold MonomialOrder.sPolynomial
  rw [hm₁, hc₁, hm₂, hc₂, hd₁, hd₂]
  have hneg : ∀ d : Fin n →₀ ℕ,
      MvPolynomial.monomial d (-1 : K) = -MvPolynomial.monomial d (1 : K) := fun d => by
    rw [← neg_one_smul K (MvPolynomial.monomial d (1 : K)), MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]
  rw [hneg d₁, hneg d₂, neg_mul, neg_mul, sub_neg_eq_add]

private lemma ne_of_degree_apply_ne {n : ℕ} {K : Type u} [Field K] (ord : MonomialOrder (Fin n))
    {f g : MvPolynomial (Fin n) K} (i : Fin n) (h : ord.degree f i ≠ ord.degree g i) :
    f ≠ g :=
  fun heq => h (congrArg (fun p => ord.degree p i) heq)

private noncomputable def mk4 (x y z w : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin 4 =>
    if i.val = 0 then x else if i.val = 1 then y else if i.val = 2 then z else w

private lemma mk4_apply (x y z w : ℕ) (i : Fin 4) :
    mk4 x y z w i =
      if i.val = 0 then x else if i.val = 1 then y else if i.val = 2 then z else w :=
  rfl

private lemma mk4_degree (x y z w : ℕ) : (mk4 x y z w).degree = x + y + z + w := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]
  rfl

private lemma monomial_one_eq_of_eq {n : ℕ} {K : Type u} [Field K]
    {a b : Fin n →₀ ℕ} (h : ∀ i : Fin n, a i = b i) :
    MvPolynomial.monomial a (1 : K) = MvPolynomial.monomial b (1 : K) :=
  congrArg (fun d => MvPolynomial.monomial d (1 : K)) (Finsupp.ext h)

private lemma mk4_add_single_eq {x y z w : ℕ} {i j : Fin 4}
    (h : ∀ t : Fin 4, (if i = t then 1 else 0) + (if j = t then 1 else 0) = mk4 x y z w t) :
    Finsupp.single i 1 + Finsupp.single j 1 = mk4 x y z w := by
  ext t
  simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
  simpa only [eq_comm (a := t)] using h t

/-- Exact Hilbert function and polynomial of the projective twisted cubic ideal
`⟨X Z - Y², Y W - Z², X W - Y Z⟩` in `MvPolynomial (Fin 4) K`: for every field `K` and every
degree `d : ℕ`, `Module.finrank K (homogQuotPiece I d) = 3 * d + 1`. -/
theorem finrank_homogQuotPiece_twistedCubic (K : Type u) [Field K] (d : ℕ) :
    let X : MvPolynomial (Fin 4) K := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 4) K := MvPolynomial.X 1
    let Z : MvPolynomial (Fin 4) K := MvPolynomial.X 2
    let W : MvPolynomial (Fin 4) K := MvPolynomial.X 3
    let I : Ideal (MvPolynomial (Fin 4) K) :=
      Ideal.span ({X * Z - Y ^ 2, Y * W - Z ^ 2, X * W - Y * Z} : Set (MvPolynomial (Fin 4) K))
    Module.finrank K (homogQuotPiece I d) = 3 * d + 1 := by
  intro X Y Z W I
  let ord := grevlex 4
  let a1 : Fin 4 →₀ ℕ := mk4 1 0 1 0
  let b1 : Fin 4 →₀ ℕ := mk4 0 2 0 0
  let a2 : Fin 4 →₀ ℕ := mk4 0 1 0 1
  let b2 : Fin 4 →₀ ℕ := mk4 0 0 2 0
  let a3 : Fin 4 →₀ ℕ := mk4 1 0 0 1
  let b3 : Fin 4 →₀ ℕ := mk4 0 1 1 0
  let g₁ : MvPolynomial (Fin 4) K := X * Z - Y ^ 2
  let g₂ : MvPolynomial (Fin 4) K := Y * W - Z ^ 2
  let g₃ : MvPolynomial (Fin 4) K := X * W - Y * Z
  have hX : X = MvPolynomial.monomial (Finsupp.single 0 1) (1 : K) := rfl
  have hY : Y = MvPolynomial.monomial (Finsupp.single 1 1) (1 : K) := rfl
  have hZ : Z = MvPolynomial.monomial (Finsupp.single 2 1) (1 : K) := rfl
  have hW : W = MvPolynomial.monomial (Finsupp.single 3 1) (1 : K) := rfl
  have ha1_eq : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 = a1 :=
    mk4_add_single_eq fun t => by fin_cases t <;> decide
  have hb1_eq : Finsupp.single (1 : Fin 4) 1 + Finsupp.single 1 1 = b1 :=
    mk4_add_single_eq fun t => by fin_cases t <;> decide
  have ha2_eq : Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1 = a2 :=
    mk4_add_single_eq fun t => by fin_cases t <;> decide
  have hb2_eq : Finsupp.single (2 : Fin 4) 1 + Finsupp.single 2 1 = b2 :=
    mk4_add_single_eq fun t => by fin_cases t <;> decide
  have ha3_eq : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1 = a3 :=
    mk4_add_single_eq fun t => by fin_cases t <;> decide
  have hb3_eq : Finsupp.single (1 : Fin 4) 1 + Finsupp.single 2 1 = b3 :=
    mk4_add_single_eq fun t => by fin_cases t <;> decide
  have hg1_eq : g₁ = MvPolynomial.monomial a1 1 - MvPolynomial.monomial b1 1 := by
    dsimp only [g₁]
    rw [hX, hY, hZ, sq, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      one_mul, ha1_eq, hb1_eq]
  have hg2_eq : g₂ = MvPolynomial.monomial a2 1 - MvPolynomial.monomial b2 1 := by
    dsimp only [g₂]
    rw [hY, hZ, hW, sq, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      one_mul, ha2_eq, hb2_eq]
  have hg3_eq : g₃ = MvPolynomial.monomial a3 1 - MvPolynomial.monomial b3 1 := by
    dsimp only [g₃]
    rw [hX, hY, hZ, hW, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      one_mul, ha3_eq, hb3_eq]
  have hlt1 : a1 ≺[ord] b1 := by
    rw [grevlex_lt_iff]
    refine Or.inr ⟨by rw [mk4_degree, mk4_degree], ⟨2, by decide⟩, fun j hj => ?_, by decide⟩
    have hj2 : 2 < j.val := hj
    have hj4 : j.val < 4 := j.isLt
    have hj3 : j = ⟨3, by decide⟩ := Fin.ext (by change j.val = 3; omega)
    rw [hj3]
    decide
  have hlt2 : a2 ≺[ord] b2 := grevlex_lt_of_last_lt (by rw [mk4_degree, mk4_degree]) (by decide)
  have hlt3 : a3 ≺[ord] b3 := grevlex_lt_of_last_lt (by rw [mk4_degree, mk4_degree]) (by decide)
  have hsp1 := degree_monomial_sub_monomial ord (K := K) hlt1
  have hsp2 := degree_monomial_sub_monomial ord (K := K) hlt2
  have hsp3 := degree_monomial_sub_monomial ord (K := K) hlt3
  rw [← hg1_eq] at hsp1
  rw [← hg2_eq] at hsp2
  rw [← hg3_eq] at hsp3
  have hhomI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 4) K) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro g (rfl | rfl | rfl)
    · refine ⟨2, (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr ?_⟩
      change g₁.IsHomogeneous 2
      rw [hg1_eq]
      exact (MvPolynomial.isHomogeneous_monomial 1 (mk4_degree 1 0 1 0)).sub
        (MvPolynomial.isHomogeneous_monomial 1 (mk4_degree 0 2 0 0))
    · refine ⟨2, (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr ?_⟩
      change g₂.IsHomogeneous 2
      rw [hg2_eq]
      exact (MvPolynomial.isHomogeneous_monomial 1 (mk4_degree 0 1 0 1)).sub
        (MvPolynomial.isHomogeneous_monomial 1 (mk4_degree 0 0 2 0))
    · refine ⟨2, (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr ?_⟩
      change g₃.IsHomogeneous 2
      rw [hg3_eq]
      exact (MvPolynomial.isHomogeneous_monomial 1 (mk4_degree 1 0 0 1)).sub
        (MvPolynomial.isHomogeneous_monomial 1 (mk4_degree 0 1 1 0))
  let : DecidableEq (MvPolynomial (Fin 4) K) := Classical.decEq _
  let G : Finset (MvPolynomial (Fin 4) K) := {g₁, g₂, g₃}
  have hGspan : Ideal.span (G : Set (MvPolynomial (Fin 4) K)) = I := by
    dsimp only [G, I, g₁, g₂, g₃]
    simp only [Finset.coe_insert, Finset.coe_singleton]
  have hG0 : ∀ g ∈ G, g ≠ 0 := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact hsp1.left
    · rcases Finset.mem_insert.mp hg' with rfl | hg''
      · exact hsp2.left
      · rw [Finset.mem_singleton.mp hg'']
        exact hsp3.left
  have h12_ne : g₁ ≠ g₂ :=
    ne_of_degree_apply_ne ord 1 (by rw [hsp1.right.left, hsp2.right.left]; decide)
  have h13_ne : g₁ ≠ g₃ :=
    ne_of_degree_apply_ne ord 1 (by rw [hsp1.right.left, hsp3.right.left]; decide)
  have h23_ne : g₂ ≠ g₃ :=
    ne_of_degree_apply_ne ord 1 (by rw [hsp2.right.left, hsp3.right.left]; decide)
  have hs13 : ord.sPolynomial g₁ g₃ = X * g₂ := by
    rw [sPolynomial_of_lc_neg_one ord hsp1.right.left hsp1.right.right
      hsp3.right.left hsp3.right.right (d₁ := Finsupp.single 2 1) (d₂ := Finsupp.single 1 1)
      (Finsupp.ext fun i => by
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, b3, b1, mk4_apply]
        fin_cases i <;> decide)
      (Finsupp.ext fun i => by
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, b3, b1, mk4_apply]
        fin_cases i <;> decide), ← hZ, ← hY]
    dsimp only [g₁, g₂, g₃]
    ring
  have hs23 : ord.sPolynomial g₂ g₃ = W * g₁ := by
    rw [sPolynomial_of_lc_neg_one ord hsp2.right.left hsp2.right.right
      hsp3.right.left hsp3.right.right (d₁ := Finsupp.single 1 1) (d₂ := Finsupp.single 2 1)
      (Finsupp.ext fun i => by
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, b3, b2, mk4_apply]
        fin_cases i <;> decide)
      (Finsupp.ext fun i => by
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, b3, b2, mk4_apply]
        fin_cases i <;> decide), ← hY, ← hZ]
    dsimp only [g₁, g₂, g₃]
    ring
  have hs12 : HasZeroRem ord G (ord.sPolynomial g₁ g₂) := by
    have hs12_eq : ord.sPolynomial g₁ g₂ = -(Y * W) * g₁ + (X * Z) * g₂ := by
      rw [sPolynomial_of_lc_neg_one ord hsp1.right.left hsp1.right.right
        hsp2.right.left hsp2.right.right (d₁ := b2) (d₂ := b1)
        (Finsupp.ext fun i => by
          simp only [Finsupp.coe_tsub, Pi.sub_apply, b2, b1, mk4_apply]; fin_cases i <;> decide)
        (Finsupp.ext fun i => by
          simp only [Finsupp.coe_tsub, Pi.sub_apply, b2, b1, mk4_apply]; fin_cases i <;> decide)]
      have hmb2 : MvPolynomial.monomial b2 (1 : K) = Z ^ 2 := by
        rw [hZ, sq, MvPolynomial.monomial_mul_monomial, one_mul, hb2_eq]
      have hmb1 : MvPolynomial.monomial b1 (1 : K) = Y ^ 2 := by
        rw [hY, sq, MvPolynomial.monomial_mul_monomial, one_mul, hb1_eq]
      rw [hmb2, hmb1]
      dsimp only [g₁, g₂]
      ring
    let c1 : Fin 4 →₀ ℕ := mk4 0 3 0 1
    let c2 : Fin 4 →₀ ℕ := mk4 1 0 3 0
    have hs12_mv : ord.sPolynomial g₁ g₂ =
        MvPolynomial.monomial c1 1 - MvPolynomial.monomial c2 1 := by
      rw [hs12_eq]
      have hpol : -(Y * W) * g₁ + (X * Z) * g₂ = Y ^ 3 * W - X * Z ^ 3 := by
        dsimp only [g₁, g₂]; ring
      rw [hpol, hX, hY, hZ, hW, pow_succ, sq, pow_succ, sq]
      repeat rw [MvPolynomial.monomial_mul_monomial, one_mul]
      exact congrArg₂ (· - ·)
        (monomial_one_eq_of_eq fun i => by
          simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply, c1, mk4_apply]
          fin_cases i <;> decide)
        (monomial_one_eq_of_eq fun i => by
          simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply, c2, mk4_apply]
          fin_cases i <;> decide)
    have hlt_c : c1 ≺[ord] c2 :=
      grevlex_lt_of_last_lt (by rw [mk4_degree, mk4_degree]) (by decide)
    have hsp_c := degree_monomial_sub_monomial ord (K := K) hlt_c
    rw [← hs12_mv] at hsp_c
    let q : MvPolynomial (Fin 4) K → MvPolynomial (Fin 4) K :=
      fun g => if g = g₁ then -(Y * W) else if g = g₂ then X * Z else 0
    refine ⟨q, ?_, ?_⟩
    · have h1 : g₁ ∉ ({g₂, g₃} : Finset _) := by
        intro hm
        rcases Finset.mem_insert.mp hm with heq | hm'
        · exact h12_ne heq
        · exact h13_ne (Finset.mem_singleton.mp hm')
      have h2 : g₂ ∉ ({g₃} : Finset _) := fun hm => h23_ne (Finset.mem_singleton.mp hm)
      dsimp only [G]
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      have hqg3 : q g₃ = 0 := by
        dsimp only [q]
        simp only [h13_ne.symm, h23_ne.symm, ↓reduceIte]
      rw [hqg3, zero_mul, add_zero]
      dsimp only [q]
      simp only [↓reduceIte, h12_ne.symm]
      exact hs12_eq
    · intro g _ hne
      dsimp only [q] at hne ⊢
      split_ifs at hne ⊢ with h1 h2
      · subst h1
        have hterm_eq : -(Y * W) = -MvPolynomial.monomial a2 (1 : K) := by
          rw [hY, hW, MvPolynomial.monomial_mul_monomial, one_mul, ha2_eq]
        have hlm_yw : ord.degree (-(Y * W)) = a2 := by
          classical
          rw [hterm_eq, ord.degree_neg, ord.degree_monomial, ite_eq_right one_ne_zero]
        have hlm_prod : ord.degree (-(Y * W) * g₁) = c1 := by
          rw [ord.degree_mul (left_ne_zero_of_mul hne) hsp1.left, hlm_yw, hsp1.right.left]
          exact Finsupp.ext fun i => by
            simp only [FunLike.coe_add, Pi.add_apply, a2, b1, c1, mk4_apply]
            fin_cases i <;> decide
        rw [hsp_c.right.left, hlm_prod]
        exact le_of_lt hlt_c
      · subst h2
        have hterm_eq : X * Z = MvPolynomial.monomial a1 (1 : K) := by
          rw [hX, hZ, MvPolynomial.monomial_mul_monomial, one_mul, ha1_eq]
        have hlm_xz : ord.degree (X * Z) = a1 := by
          classical
          rw [hterm_eq, ord.degree_monomial, ite_eq_right one_ne_zero]
        have hlm_prod : ord.degree (X * Z * g₂) = c2 := by
          rw [ord.degree_mul (left_ne_zero_of_mul hne) hsp2.left, hlm_xz, hsp2.right.left]
          exact Finsupp.ext fun i => by
            simp only [FunLike.coe_add, Pi.add_apply, a1, b2, c2, mk4_apply]
            fin_cases i <;> decide
        rw [hsp_c.right.left, hlm_prod]
      · rw [zero_mul] at hne
        exact False.elim (hne rfl)
  have hGgb : IsGroebnerBasis ord I G := by
    rw [← hGspan]
    refine (buchberger_sPoly_criterion_iff ord hG0).mpr fun p₁ hp₁ p₂ hp₂ => ?_
    have hg1G : g₁ ∈ G := Finset.mem_insert_self g₁ _
    have hg2G : g₂ ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self g₂ _)
    have h13 : HasZeroRem ord G (ord.sPolynomial g₁ g₃) :=
      hs13 ▸ hasZeroRem_single_mul ord hg2G X
    have h23 : HasZeroRem ord G (ord.sPolynomial g₂ g₃) :=
      hs23 ▸ hasZeroRem_single_mul ord hg1G W
    have hp1' : p₁ = g₁ ∨ p₁ = g₂ ∨ p₁ = g₃ := by
      simpa only [G, Finset.mem_insert, Finset.mem_singleton] using hp₁
    have hp2' : p₂ = g₁ ∨ p₂ = g₂ ∨ p₂ = g₃ := by
      simpa only [G, Finset.mem_insert, Finset.mem_singleton] using hp₂
    rcases hp1' with rfl | rfl | rfl <;> rcases hp2' with rfl | rfl | rfl
    · rw [ord.sPolynomial_self]; exact hasZeroRem_zero ord G
    · exact hs12
    · exact h13
    · rw [ord.sPolynomial_antisymm]; exact hasZeroRem_neg ord hs12
    · rw [ord.sPolynomial_self]; exact hasZeroRem_zero ord G
    · exact h23
    · rw [ord.sPolynomial_antisymm]; exact hasZeroRem_neg ord h13
    · rw [ord.sPolynomial_antisymm]; exact hasZeroRem_neg ord h23
    · rw [ord.sPolynomial_self]; exact hasZeroRem_zero ord G
  rw [(hilbert_homogeneous_ideal_polynomial I hhomI).left ord d]
  have hstd_iff : ∀ α : Fin 4 →₀ ℕ, α ∉ leadMonoideal ord I ↔ α 1 + α 2 ≤ 1 := by
    intro α
    have hgb_std := stdMonoms_eq_of_isGroebnerBasis ord hGgb
    have hmem : α ∉ leadMonoideal ord I ↔ ∀ g ∈ G, ¬ ord.degree g ≤ α := by
      change α ∈ stdMonoms ord I ↔ _
      rw [hgb_std]
      rfl
    rw [hmem]
    constructor
    · intro hall
      have h1 : ¬ b1 ≤ α := by
        rw [← hsp1.right.left]
        exact hall g₁ (Finset.mem_insert_self g₁ _)
      have h2 : ¬ b2 ≤ α := by
        rw [← hsp2.right.left]
        exact hall g₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self g₂ _))
      have h3 : ¬ b3 ≤ α := by
        rw [← hsp3.right.left]
        exact hall g₃ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self g₃)))
      have ha1 : α 1 < 2 := by
        by_contra hge
        apply h1
        intro i
        fin_cases i
        · exact Nat.zero_le _
        · change 2 ≤ α 1; omega
        · exact Nat.zero_le _
        · exact Nat.zero_le _
      have ha2 : α 2 < 2 := by
        by_contra hge
        apply h2
        intro i
        fin_cases i
        · exact Nat.zero_le _
        · exact Nat.zero_le _
        · change 2 ≤ α 2; omega
        · exact Nat.zero_le _
      have ha12 : ¬ (1 ≤ α 1 ∧ 1 ≤ α 2) := by
        rintro ⟨h1', h2'⟩
        apply h3
        intro i
        fin_cases i
        · exact Nat.zero_le _
        · change 1 ≤ α 1; omega
        · change 1 ≤ α 2; omega
        · exact Nat.zero_le _
      omega
    · intro hsum g hg hle
      have hg' : g = g₁ ∨ g = g₂ ∨ g = g₃ := by
        simpa only [G, Finset.mem_insert, Finset.mem_singleton] using hg
      rcases hg' with rfl | rfl | rfl
      · rw [hsp1.right.left] at hle
        have h1' : 2 ≤ α 1 := hle 1
        omega
      · rw [hsp2.right.left] at hle
        have h2' : 2 ≤ α 2 := hle 2
        omega
      · rw [hsp3.right.left] at hle
        have h1' : 1 ≤ α 1 := hle 1
        have h2' : 1 ≤ α 2 := hle 2
        omega
  let S : Set (Fin 4 →₀ ℕ) := {α : Fin 4 →₀ ℕ | α.degree = d ∧ α ∉ leadMonoideal ord I}
  let f : Fin (3 * d + 1) → Fin 4 →₀ ℕ := fun k =>
    if k.val ≤ d then mk4 k.val 0 0 (d - k.val)
    else if k.val ≤ 2 * d then mk4 (k.val - d - 1) 1 0 (2 * d - k.val)
    else mk4 (k.val - 2 * d - 1) 0 1 (3 * d - k.val)
  have hfinj : Function.Injective f := by
    intro k₁ k₂ h
    apply Fin.ext
    dsimp only [f] at h
    split_ifs at h with h1 h2 h3 h4 h5 h6
    · exact congrArg (fun p : Fin 4 →₀ ℕ => p 0) h
    · have h1' : (0 : ℕ) = 1 := congrArg (fun p : Fin 4 →₀ ℕ => p 1) h; omega
    · have h2' : (0 : ℕ) = 1 := congrArg (fun p : Fin 4 →₀ ℕ => p 2) h; omega
    · have h1' : (1 : ℕ) = 0 := congrArg (fun p : Fin 4 →₀ ℕ => p 1) h; omega
    · have h0 : k₁.val - d - 1 = k₂.val - d - 1 := congrArg (fun p : Fin 4 →₀ ℕ => p 0) h; omega
    · have h1' : (1 : ℕ) = 0 := congrArg (fun p : Fin 4 →₀ ℕ => p 1) h; omega
    · have h2' : (1 : ℕ) = 0 := congrArg (fun p : Fin 4 →₀ ℕ => p 2) h; omega
    · have h1' : (0 : ℕ) = 1 := congrArg (fun p : Fin 4 →₀ ℕ => p 1) h; omega
    · have h0 : k₁.val - 2 * d - 1 = k₂.val - 2 * d - 1 :=
        congrArg (fun p : Fin 4 →₀ ℕ => p 0) h; omega
  have hS_eq : S = Set.range f := by
    ext α
    simp only [S, Set.mem_ofPred_eq, hstd_iff, Set.mem_range]
    constructor
    · rintro ⟨hdeg, h12⟩
      have hsum4 : α 0 + α 1 + α 2 + α 3 = d := by
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hdeg
        exact hdeg
      by_cases h1 : α 1 = 0
      · by_cases h2 : α 2 = 0
        · refine ⟨⟨α 0, by omega⟩, ?_⟩
          dsimp only [f]
          simp only [show α 0 ≤ d by omega, ↓reduceIte]
          ext i; fin_cases i
          · rfl
          · exact h1.symm
          · exact h2.symm
          · change d - α 0 = α 3; omega
        · have h2eq : α 2 = 1 := by omega
          refine ⟨⟨2 * d + 1 + α 0, by omega⟩, ?_⟩
          dsimp only [f]
          simp only [show ¬ 2 * d + 1 + α 0 ≤ d by omega,
            show ¬ 2 * d + 1 + α 0 ≤ 2 * d by omega, ↓reduceIte]
          ext i; fin_cases i
          · change 2 * d + 1 + α 0 - 2 * d - 1 = α 0; omega
          · exact h1.symm
          · exact h2eq.symm
          · change 3 * d - (2 * d + 1 + α 0) = α 3; omega
      · have h1eq : α 1 = 1 := by omega
        have h2eq : α 2 = 0 := by omega
        refine ⟨⟨d + 1 + α 0, by omega⟩, ?_⟩
        dsimp only [f]
        simp only [show ¬ d + 1 + α 0 ≤ d by omega,
          show d + 1 + α 0 ≤ 2 * d by omega, ↓reduceIte]
        ext i; fin_cases i
        · change d + 1 + α 0 - d - 1 = α 0; omega
        · exact h1eq.symm
        · exact h2eq.symm
        · change 2 * d - (d + 1 + α 0) = α 3; omega
    · rintro ⟨k, rfl⟩
      have hk := k.isLt
      dsimp only [f]
      split_ifs with h1 h2
      · refine ⟨?_, ?_⟩
        · rw [mk4_degree]; omega
        · change 0 + 0 ≤ 1; omega
      · refine ⟨?_, ?_⟩
        · rw [mk4_degree]; omega
        · change 1 + 0 ≤ 1; omega
      · refine ⟨?_, ?_⟩
        · rw [mk4_degree]; omega
        · change 0 + 1 ≤ 1; omega
  unfold hilbertMonoFunc
  change S.ncard = 3 * d + 1
  rw [hS_eq, ← Set.image_univ, Set.ncard_image_of_injective Set.univ hfinj,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end GradedHilbert

end Cslib.RingTheory.BuchbergerGroebner
