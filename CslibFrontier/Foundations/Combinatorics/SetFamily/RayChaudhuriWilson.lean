/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.Combinatorics.SetFamily.FranklWilsonInclusion
import CslibFrontier.Foundations.Combinatorics.SmallSubsets

/-!
# Deza–Frankl–Singhi and Ray-Chaudhuri–Wilson bounds

Bounds on families of subsets of a finite set `κ`, `n = |κ|`, whose pairwise intersection sizes
are restricted to a set `L` of `s` values. A family `A : ι → Finset κ` is indexed; the hypotheses
force `A` to be injective, so the bounds are on the number of distinct sets.

For the nonuniform bound, following the multilinear polynomial method of Alon, Babai and Suzuki
[AlonBabaiSuzuki1991], we attach to each member `A i` the function `x ↦ ∏_{l ∈ L} (|A i ∩ X| - l)`
on the cube `κ → Bool`, where `X` is the set of coordinates of `x` that are true, with values in a
field `K`. It has degree at most `s` in the sense of `Cslib.BitString.lowDegree`, whose dimension
bound `Cslib.BitString.finrank_lowDegree_le` counts the sets of at most `s` coordinates. Evaluated
at the indicator vectors of the members, these functions form a diagonal matrix with nonzero
diagonal, so they are linearly independent and number at most `∑_{i ≤ s} C(n, i)`
(`Cslib.ForMathlib.Fintype.card_le_sum_choose_of_card_inter_mem`). Over `ZMod p` this nonuniform
form is due to Deza, Frankl and Singhi [DezaFranklSinghi1983].

For a `d`-uniform family, the general bound `C(n, s)` over an arbitrary field under `s ≤ d`
(`Cslib.ForMathlib.Fintype.card_le_choose_of_card_inter_mem`) and its modular Frankl–Wilson
specialization over `ZMod p` (`Cslib.ForMathlib.Fintype.card_le_choose_of_card_inter_mem_zmod`)
[FranklWilson1981] live in
`CslibFrontier.Foundations.Combinatorics.SetFamily.FranklWilsonInclusion`.
Specializing to `K = ℚ` yields the **Ray-Chaudhuri–Wilson theorem**
(`Cslib.ForMathlib.Fintype.card_le_choose_of_card_inter_mem_of_lt`): a `d`-uniform family whose
pairwise intersection sizes lie in a set `L` of `s` naturals below `d` has at most `C(n, s)`
members [RayChaudhuriWilson1975] [Jukna2011, Chapter 13].

## Main results

* `Cslib.ForMathlib.Fintype.card_le_sum_choose_of_card_inter_mem`: the nonuniform bound
  `∑_{i ≤ s} C(n, i)` over any field.
* `Cslib.ForMathlib.Fintype.card_le_choose_of_card_inter_mem_of_lt`: the Ray-Chaudhuri–Wilson
  theorem.

## References

* [N. Alon, L. Babai, H. Suzuki, *Multilinear polynomials and Frankl–Ray-Chaudhuri–Wilson type
  intersection theorems*][AlonBabaiSuzuki1991]
* [M. Deza, P. Frankl, N. M. Singhi, *On functions of strength t*][DezaFranklSinghi1983]
* [P. Frankl, R. M. Wilson, *Intersection theorems with geometric consequences*][FranklWilson1981]
* [S. Jukna, *Extremal Combinatorics*][Jukna2011]
* [D. K. Ray-Chaudhuri, R. M. Wilson, *On t-designs*][RayChaudhuriWilson1975]
-/

public section

open Finset Submodule Module

/-! The functions on the cube are those on `κ → Bool`, as in `Cslib.BitString.lowDegree`; a set
`X : Finset κ` is the point `ind X`. -/

section Polynomials

open Cslib.BitString

variable {K κ : Type*} [Field K]

/-- The indicator vector of `X`, a point of the cube. -/
private def ind [DecidableEq κ] (X : Finset κ) : κ → Bool := fun i => decide (i ∈ X)

private theorem monomial_ind_of_subset [DecidableEq κ] {I X : Finset κ} (h : I ⊆ X) :
    monomial K I (ind X) = 1 := by
  rw [monomial_apply]
  exact ite_eq_left fun i hi => decide_eq_true (h hi)

private theorem monomial_ind_of_not_subset [DecidableEq κ] {I X : Finset κ} (h : ¬ I ⊆ X) :
    monomial K I (ind X) = 0 := by
  rw [monomial_apply]
  exact ite_eq_right fun h' => h fun i hi => of_decide_eq_true (h' i hi)

/-- The function `x ↦ |A ∩ X| - c` at `x = ind X`: the sum of the bits of `A`, less `c`. -/
private def cardInterSub (A : Finset κ) (c : K) : (κ → Bool) → K :=
  (∑ i ∈ A, monomial K {i}) - fun _ => c

private theorem cardInterSub_ind [DecidableEq κ] (A X : Finset κ) (c : K) :
    cardInterSub A c (ind X) = (#(A ∩ X) : K) - c := by
  have h (i) : monomial K {i} (ind X) = if i ∈ X then 1 else 0 := by
    split_ifs with hi
    exacts [monomial_ind_of_subset (singleton_subset_iff.2 hi),
      monomial_ind_of_not_subset (mt singleton_subset_iff.1 hi)]
  simp only [cardInterSub, Pi.sub_apply, Finset.sum_apply, h, sum_boole, filter_mem_eq_inter]

private theorem cardInterSub_mem (A : Finset κ) (c : K) : cardInterSub A c ∈ lowDegree K κ 1 :=
  Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => monomial_mem_lowDegree (card_singleton i).le)
    (const_mem_lowDegree 1 c)

/-- `x ↦ ∏_{l ∈ L} (|A ∩ X| - l)` has degree at most `|L|`. -/
private theorem prod_cardInterSub_mem (A : Finset κ) (L : Finset K) :
    ∏ l ∈ L, cardInterSub A l ∈ lowDegree K κ #L := by
  simpa only [mul_one] using prod_mem_lowDegree L fun l _ => cardInterSub_mem (K := K) A l

private theorem prod_cardInterSub_ind [DecidableEq κ] (A X : Finset κ) (L : Finset K) :
    (∏ l ∈ L, cardInterSub A l) (ind X) = ∏ l ∈ L, ((#(A ∩ X) : K) - l) := by
  rw [Finset.prod_apply]
  exact prod_congr rfl fun l _ => cardInterSub_ind A X l

/-- A linearly independent family of functions of degree at most `s` has at most as many members
as there are sets of at most `s` coordinates (`Cslib.BitString.finrank_lowDegree_le`). -/
private theorem card_le_of_linearIndependent {ι : Type*} [Fintype ι] [Fintype κ] {s : ℕ}
    (f : ι → (κ → Bool) → K) (hmem : ∀ t, f t ∈ lowDegree K κ s)
    (hli : LinearIndependent K f) : Fintype.card ι ≤ #{S : Finset κ | #S ≤ s} := by
  have hli' : LinearIndependent K (fun t => (⟨f t, hmem t⟩ : lowDegree K κ s)) :=
    LinearIndependent.of_comp (lowDegree K κ s).subtype hli
  exact hli'.fintype_card_le_finrank.trans (finrank_lowDegree_le s)

end Polynomials

namespace Cslib.ForMathlib.Fintype

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **The nonuniform bound**: if no member size lies in `L ⊆ K` and every pairwise intersection
size of distinct members does, the family has at most `∑_{i ≤ |L|} C(|κ|, i)` members. Over
`ZMod p` this is the bound of Deza, Frankl and Singhi [DezaFranklSinghi1983]; the proof is the
multilinear polynomial method [AlonBabaiSuzuki1991]. -/
theorem card_le_sum_choose_of_card_inter_mem (A : ι → Finset κ) (L : Finset K)
    (hself : ∀ i, (#(A i) : K) ∉ L) (hinter : ∀ i j, i ≠ j → (#(A i ∩ A j) : K) ∈ L) :
    Fintype.card ι ≤ ∑ i ∈ range (#L + 1), (Fintype.card κ).choose i := by
  classical
  rw [← Finset.card_filter_card_le_eq_sum_choose]
  refine card_le_of_linearIndependent (fun i => ∏ l ∈ L, cardInterSub (A i) l)
    (fun i => prod_cardInterSub_mem (A i) L) (Fintype.linearIndependent_iff.2 fun g hg i => ?_)
  have h := congrFun hg (ind (A i))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    prod_cardInterSub_ind] at h
  rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [prod_eq_zero (hinter j i hj) (sub_self _), mul_zero])
    (fun h => absurd (mem_univ i) h), inter_self] at h
  exact (mul_eq_zero.1 h).resolve_right
    (prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 fun h => hself i (h ▸ hl))

/-- **Ray-Chaudhuri–Wilson**: a `d`-uniform family whose distinct members meet in a number of
points lying in a set `L` of naturals below `d` has at most `C(|κ|, |L|)` members
[RayChaudhuriWilson1975] [AlonBabaiSuzuki1991] [Jukna2011, Chapter 13]. -/
theorem card_le_choose_of_card_inter_mem_of_lt (A : ι → Finset κ) {d : ℕ} (L : Finset ℕ)
    (hcard : ∀ i, #(A i) = d) (hinter : ∀ i j, i ≠ j → #(A i ∩ A j) ∈ L)
    (hL : ∀ l ∈ L, l < d) :
    Fintype.card ι ≤ (Fintype.card κ).choose #L := by
  simpa only [Finset.card_map] using
    card_le_choose_of_card_inter_mem (K := ℚ) A (L.map Nat.castEmbedding) hcard
      (fun i j hij => mem_map_of_mem _ (hinter i j hij))
      (fun hd => by
        obtain ⟨l, hl, hld⟩ := mem_map.1 hd
        rw [Nat.castEmbedding_apply, Nat.cast_inj] at hld
        exact (hL l hl).ne hld)
      (by
        rw [Finset.card_map, ← Finset.card_range d]
        exact card_le_card fun l hl => mem_range.2 (hL l hl))

end Cslib.ForMathlib.Fintype

end
