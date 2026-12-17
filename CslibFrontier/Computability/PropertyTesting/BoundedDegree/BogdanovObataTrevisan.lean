/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.PFunctor.Basic
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.PFunctor.Free.Eval
public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CNF.XorCNF
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import CslibFrontier.Computability.DecisionTree.FreeM
import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bounded-Degree `3-LIN₂` and `3-CNF` Lower-Bound Stages (after Bogdanov–Obata–Trevisan)

Intermediate bounded-degree CSP property-testing lower-bound stages after
[Bogdanov, Obata, and Trevisan][BogdanovObataTrevisan2002] (unregistered pending primary-source
inspection and the final graph `3-Colorability` gadget reduction, tracked in `#13442`). The
module's public API is strictly free of `Real` and `Complex` (polymorphic over any strictly ordered
commutative ring `K`, verified by `assert_not_exists Real` / `assert_not_exists Complex` in its
`module` test client):

1. **Expansion-to-`r`-wise independence**
   (`Cslib.PropertyTesting.BoundedDegree.linearIndependent_and_solutions_of_leftExpander`) plus
   exact zero-TV adaptive polarity-gauge indistinguishability on equation-RHS queries
   (`Cslib.PropertyTesting.BoundedDegree.decisionTree_gauge_indistinguishable`) and degree-`Δ`
   port-incidence queries (`Cslib.PropertyTesting.BoundedDegree.incidence_gauge_indistinguishable`,
   building on upstream `(PFunctor.monomial Q A).FreeM` and `PFunctor.FreeM.eval` /
   `PFunctor.FreeM.countQueries`).
2. **Configuration-model existence of `12`-bounded-degree `(n / 2 ^ 40, 7 / 4)` expanders**
   (`Cslib.PropertyTesting.BoundedDegree.exists_boundedDegree_expander_unsat`) and unconditional
   `Ω(n)` adaptive two-sided lower-bound stages for `3-LIN₂`
   (`Cslib.PropertyTesting.BoundedDegree.bot_threeLin_adaptive_lower`) and `48`-bounded-degree
   exact `3-CNF` satisfiability (`Cslib.PropertyTesting.BoundedDegree.bot_threeCNF_adaptive_lower`,
   with non-vacuous length `12 * n ≤ φ_far.length ≤ 16 * n`) over every strictly ordered
   commutative ring `K`.

Reuses upstream `PFunctor.FreeM` (`CslibFrontier.Foundations.Data.PFunctor.Free.Eval`,
`CslibFrontier.Computability.DecisionTree.FreeM`) and canonical `Cslib.Logic.PL.xorCNF`
(`CslibFrontier.Logics.Propositional.CNF.XorCNF`).

## Main definitions

* `Cslib.PropertyTesting.BoundedDegree.IsStrictHalfExpander`: strict `(r, > k / 2)` left vertex
  expansion of a `k`-uniform hypergraph.
* `Cslib.PropertyTesting.BoundedDegree.IsSevenFourthsExpander`: `Δ`-bounded-degree `(r, 7 / 4)`
  `3`-uniform incidence expander.

## Main results

* `Cslib.PropertyTesting.BoundedDegree.linearIndependent_and_solutions_of_leftExpander`
* `Cslib.PropertyTesting.BoundedDegree.decisionTree_gauge_indistinguishable`
* `Cslib.PropertyTesting.BoundedDegree.incidence_gauge_indistinguishable`
* `Cslib.PropertyTesting.BoundedDegree.exists_boundedDegree_expander_unsat`
* `Cslib.PropertyTesting.BoundedDegree.bot_threeLin_adaptive_lower`
* `Cslib.PropertyTesting.BoundedDegree.bot_threeCNF_adaptive_lower`

## Scope and model-boundary mapping

This module is an intermediate formalization step (not the full cited `3-Colorability` theorem of
[BogdanovObataTrevisan2002], whose proceedings full text has not yet been checked firsthand). It
establishes the bounded-degree `3-LIN₂` (`E3LIN₂`) and `3-CNF` (`3-SAT`) adaptive two-sided
lower-bound engines; the remaining local gadget reduction to bounded-degree graph `3-Colorability`
and primary-source locator verification / registration are tracked in `#13442`.

* **`3-LIN₂` query model (`bot_threeLin_adaptive_lower`):** `DecisionTree (Fin m) Bool` queries the
  RHS bit `c e` of a *fixed* constraint hypergraph `H` (giving the tester strictly *more* access
  than unknown-`H` equation queries, so the lower bound implies the unknown-`H` bound). Variable-
  incidence queries against a port map `inc : Fin n → Fin Δ → Option (Fin m)` are proved
  indistinguishable by `incidence_gauge_indistinguishable`.
* **`3-CNF` query model (`bot_threeCNF_adaptive_lower`):** `(PFunctor.monomial (Fin φ_far.length)
  (Fin 3 → Logic.PL.Literal (Fin n))).FreeM Bool` queries *clause indices* `i` returning the 3
  literals of clause `i` (rather than variable-incidence ports `(j, p)` as in the Goldreich–Ron
  bounded-degree adjacency-list model; for fixed `H`, each port query reveals at most `Δ` incident
  equations and is bounded identically by `incidence_gauge_indistinguishable`).
* **Distance convention:** Soundness quantifies over formulas whose unsatisfiability fraction is
  `≥ 1 / 10` (`3-LIN₂`) / `≥ 1 / 40` (`3-CNF`). This equals the distance to satisfiability
  when each replaced constraint costs one edit and the denominator is the constraint count.
  Every constraint violated by a satisfying assignment of the repaired instance must change.
  Conversely flip the right-hand side of each violated equation or a literal sign in each
  violated clause under an optimal assignment. This preserves incidence and degree bounds.
* **Weights note:** Both lower-bound theorems hold for arbitrary weights `w : S → K` separating
  completeness `2 ≤ 3 * ∑ ...` from soundness `3 * ∑ ... ≤ 1` (in particular any probability
  distribution over adaptive query programs).

## References

* [A. Bogdanov, K. Obata, and L. Trevisan, *A Lower Bound for Testing 3-Colorability in
  Bounded-Degree Graphs*][BogdanovObataTrevisan2002]
-/

public section

namespace Cslib.PropertyTesting.BoundedDegree

open Finset
open scoped BigOperators

/-! ### 1. Hypergraph expansion predicates -/

/-- Strict `(r, > k / 2)` left vertex expansion of a `k`-uniform hypergraph `H`. -/
@[expose] def IsStrictHalfExpander {m n : ℕ} (H : Fin m → Finset (Fin n)) (k r : ℕ) : Prop :=
  (∀ e : Fin m, #(H e) = k) ∧
    ∀ S : Finset (Fin m), S.Nonempty → #S ≤ r → k * #S < 2 * #(S.biUnion H)

/-- `Δ`-bounded-degree `(r, 7 / 4)` `3`-uniform incidence expander. -/
@[expose] def IsSevenFourthsExpander {m n : ℕ} (H : Fin m → Finset (Fin n)) (r Δ : ℕ) : Prop :=
  (∀ e : Fin m, #(H e) = 3) ∧ (∀ j : Fin n, #{e : Fin m | j ∈ H e} ≤ Δ) ∧
    ∀ S : Finset (Fin m), S.Nonempty → #S ≤ r → 7 * #S ≤ 4 * #(S.biUnion H)

/-! ### 2. Unique neighbors, `𝔽₂`-linear independence, and `r`-wise solution counts -/

private lemma two_mul_biUnion_le_add_uniqueNeighbors {m n k : ℕ}
    {H : Fin m → Finset (Fin n)} (hk : ∀ e : Fin m, #(H e) = k) (S : Finset (Fin m)) :
    2 * #(S.biUnion H) ≤
      k * #S + #((S.biUnion H).filter fun j => #{e ∈ S | j ∈ H e} = 1) := by
  let G : Fin m → Fin n → Prop := fun e j => j ∈ H e
  have hG : Cslib.Bipartite.IsLeftBounded G k := fun e => by
    have : univ.bipartiteAbove G e = H e := by ext j; simp [G, Finset.mem_bipartiteAbove]
    rw [this, hk e]
  have hN : Cslib.Bipartite.neighbors G S = S.biUnion H := by
    ext j; simp [Cslib.Bipartite.neighbors, G, mem_biUnion]
  have hU : Cslib.Bipartite.uniqueNeighbors G S =
      (S.biUnion H).filter fun j => #{e ∈ S | j ∈ H e} = 1 := by
    ext j
    simp only [Cslib.Bipartite.mem_uniqueNeighbors, Finset.bipartiteBelow, G, mem_filter,
      mem_biUnion]
    exact ⟨fun h => ⟨by
        obtain ⟨e, he⟩ := card_eq_one.1 h
        have hm : e ∈ S.filter (fun e => j ∈ H e) := he ▸ mem_singleton_self e
        exact ⟨e, (mem_filter.1 hm).1, (mem_filter.1 hm).2⟩, h⟩, fun h => h.2⟩
  have hle := Cslib.Bipartite.two_mul_card_neighbors_le hG S
  rw [hN, hU] at hle
  omega

private lemma exists_uniqueNeighbor_of_strictHalfExpander {m n k r : ℕ}
    {H : Fin m → Finset (Fin n)} (hH : IsStrictHalfExpander H k r)
    {S : Finset (Fin m)} (hS : S.Nonempty) (hSr : #S ≤ r) :
    ∃ j : Fin n, ∃ e ∈ S, j ∈ H e ∧ ∀ e' ∈ S, j ∈ H e' → e' = e := by
  have h1 := hH.2 S hS hSr
  have h2 := two_mul_biUnion_le_add_uniqueNeighbors hH.1 S
  have hpos : 0 < #((S.biUnion H).filter fun j => #{e ∈ S | j ∈ H e} = 1) := by omega
  obtain ⟨j, hj⟩ := card_pos.1 hpos
  obtain ⟨_, hdeg⟩ := mem_filter.1 hj
  obtain ⟨e, he⟩ := card_eq_one.1 hdeg
  have hemem : e ∈ S.filter (fun e => j ∈ H e) := by rw [he]; exact mem_singleton_self e
  obtain ⟨heS, hje⟩ := mem_filter.1 hemem
  refine ⟨j, e, heS, hje, fun e' he'S hje' => ?_⟩
  have he'mem : e' ∈ S.filter (fun e => j ∈ H e) := mem_filter.2 ⟨he'S, hje'⟩
  rw [he, mem_singleton] at he'mem
  exact he'mem

private lemma isStrictHalfExpander_of_sevenFourths {m n r Δ : ℕ}
    {H : Fin m → Finset (Fin n)} (hH : IsSevenFourthsExpander H r Δ) :
    IsStrictHalfExpander H 3 r :=
  ⟨hH.1, fun S hS hSr => by
    have h := hH.2.2 S hS hSr
    have hpos : 0 < #S := card_pos.2 hS
    omega⟩

/-- Linear independence over `𝔽₂` for at most `r` equations of a strict `(r, > k / 2)` left
expander. -/
private lemma linearIndependent_of_strictHalfExpander {m n k r : ℕ}
    {H : Fin m → Finset (Fin n)} (hH : IsStrictHalfExpander H k r)
    (S : Finset (Fin m)) (hSr : #S ≤ r) :
    LinearIndependent (ZMod 2)
      (fun (e : S) (j : Fin n) => if j ∈ H e.val then (1 : ZMod 2) else 0) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let T : Finset (Fin m) := S.filter fun e => ∃ h : e ∈ S, c ⟨e, h⟩ ≠ 0
  have hTne : T.Nonempty := by
    obtain ⟨⟨e, he⟩, hce⟩ := hne
    exact ⟨e, mem_filter.2 ⟨he, he, hce⟩⟩
  obtain ⟨j, e₀, he₀T, hje₀, huniq⟩ := exists_uniqueNeighbor_of_strictHalfExpander hH hTne
    ((card_le_card (filter_subset _ _)).trans hSr)
  have hj0 := congrFun hc j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj0
  obtain ⟨he₀S, _, hce₀⟩ := mem_filter.1 he₀T
  have hsingle : (∑ e : S, c e * if j ∈ H e.val then (1 : ZMod 2) else 0) = c ⟨e₀, he₀S⟩ := by
    rw [sum_eq_single ⟨e₀, he₀S⟩]
    · simp only [hje₀, ↓reduceIte, mul_one]
    · intro ⟨e, heS⟩ _ hne_e
      by_cases hce : c ⟨e, heS⟩ = 0
      · simp only [hce, zero_mul]
      · by_cases hje : j ∈ H e
        · exact absurd (Subtype.ext (huniq e (mem_filter.2 ⟨heS, heS, hce⟩) hje)) hne_e
        · simp only [hje, ↓reduceIte, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  exact hce₀ (hsingle ▸ hj0)

/-- Hall-type cardinality bound `#S ≤ #(S.biUnion H)` for `≤ r` equations of a strict left
expander. -/
private lemma card_le_biUnion_of_strictHalfExpander {m n k r : ℕ}
    {H : Fin m → Finset (Fin n)} (hH : IsStrictHalfExpander H k r)
    (S : Finset (Fin m)) (hSr : #S ≤ r) : #S ≤ #(S.biUnion H) := by
  induction hcard : #S generalizing S with
  | zero => omega
  | succ s ih =>
    obtain ⟨j, e₀, he₀S, hje₀, huniq⟩ :=
      exists_uniqueNeighbor_of_strictHalfExpander hH (card_pos.1 (by omega)) hSr
    have hsub : (S.erase e₀).biUnion H ⊆ (S.biUnion H).erase j := by
      intro j' hj'
      obtain ⟨e', he', hj'e'⟩ := mem_biUnion.1 hj'
      obtain ⟨hne, he'S⟩ := mem_erase.1 he'
      exact mem_erase.2 ⟨fun h => hne (huniq e' he'S (h ▸ hj'e')),
        mem_biUnion.2 ⟨e', he'S, hj'e'⟩⟩
    have hjm : j ∈ S.biUnion H := mem_biUnion.2 ⟨e₀, he₀S, hje₀⟩
    have hih := ih (S.erase e₀) (by rw [card_erase_of_mem he₀S, hcard]; omega)
      (by rw [card_erase_of_mem he₀S, hcard]; omega)
    have hle := card_le_card hsub
    rw [card_erase_of_mem hjm] at hle
    have hpos : 0 < #(S.biUnion H) := card_pos.2 ⟨j, hjm⟩
    omega

/-- Exact `2 ^ (n - #S)` solution count for at most `r` parity equations of a strict left
expander. -/
private lemma card_solutions_eq_of_strictHalfExpander {m n k r : ℕ}
    {H : Fin m → Finset (Fin n)} (hH : IsStrictHalfExpander H k r)
    (S : Finset (Fin m)) (hSr : #S ≤ r) (b : Fin m → Bool) :
    #{x : Fin n → Bool | ∀ e ∈ S, parityOn (H e) x = b e} = 2 ^ (n - #S) := by
  induction hcard : #S generalizing S with
  | zero =>
    rw [card_eq_zero.1 hcard]
    simp only [notMem_empty, false_implies, implies_true, filter_true, card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.sub_zero]
  | succ s ih =>
    have hcard_le_n : #S ≤ n := (card_le_biUnion_of_strictHalfExpander hH S hSr).trans
      ((card_le_univ _).trans_eq (Fintype.card_fin n))
    obtain ⟨j, e₀, he₀S, hje₀, huniq⟩ :=
      exists_uniqueNeighbor_of_strictHalfExpander hH (card_pos.1 (by omega)) hSr
    let S' := S.erase e₀
    have hS'card : #S' = s := by rw [card_erase_of_mem he₀S, hcard]; omega
    have hih := ih S' (by omega) hS'card
    let A := univ.filter fun x : Fin n → Bool => ∀ e ∈ S', parityOn (H e) x = b e
    have hflipA : ∀ x ∈ A, Function.update x j (!x j) ∈ A := by
      intro x hx
      refine mem_filter.2 ⟨mem_univ _, fun e heS' => ?_⟩
      obtain ⟨hne, heS⟩ := mem_erase.1 heS'
      rw [parityOn_update_of_notMem fun hj => hne (huniq e heS hj)]
      exact (mem_filter.1 hx).2 e heS'
    have hA1_eq : (A.filter fun x => parityOn (H e₀) x = b e₀) =
        univ.filter fun x : Fin n → Bool => ∀ e ∈ S, parityOn (H e) x = b e := by
      ext x
      simp only [A, S', mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun ⟨h1, h2⟩ e he => if h : e = e₀ then h ▸ h2 else h1 e ⟨h, he⟩,
        fun h => ⟨fun e ⟨_, he⟩ => h e he, h e₀ he₀S⟩⟩
    have hbij : #(A.filter fun x => parityOn (H e₀) x = b e₀) =
        #(A.filter fun x => parityOn (H e₀) x ≠ b e₀) := by
      refine Finset.card_bij (fun x _ => Function.update x j (!x j))
        (fun x hx => mem_filter.2 ⟨hflipA x (mem_filter.1 hx).1, by
          rw [parityOn_update_not hje₀, (mem_filter.1 hx).2]; cases b e₀ <;> decide⟩)
        (fun x _ y _ hxy => by
          have := congrArg (fun f => Function.update f j (!f j)) hxy
          simpa only [Function.update_idem, Function.update_self, Bool.not_not,
            Function.update_eq_self] using this)
        (fun y hy => ⟨Function.update y j (!y j), mem_filter.2 ⟨hflipA y (mem_filter.1 hy).1, by
          have := (mem_filter.1 hy).2
          rw [parityOn_update_not hje₀]
          cases h1 : parityOn (H e₀) y <;> cases h2 : b e₀ <;> simp_all⟩, by
          simp only [Function.update_idem, Function.update_self, Bool.not_not,
            Function.update_eq_self]⟩)
    have hsum := card_filter_add_card_filter_not (s := A) (p := fun x => parityOn (H e₀) x = b e₀)
    have hexp : n - s = (n - (s + 1)) + 1 := by omega
    rw [← hA1_eq]
    rw [← hbij, show #A = 2 ^ (n - s) from hih, hexp, pow_succ, mul_two] at hsum
    omega

/-- **Expansion-to-`𝔽₂`-independence & `r`-wise uniformity**
(step after [BogdanovObataTrevisan2002]): if `H` is a strict `(r, > k / 2)` left expander, every
subset `S` of at most `r` parity equations is `𝔽₂`-linearly independent and admits exactly
`2 ^ (n - #S)` solutions for every right-hand side `b`. -/
theorem linearIndependent_and_solutions_of_leftExpander {m n k r : ℕ}
    {H : Fin m → Finset (Fin n)} (hH : IsStrictHalfExpander H k r)
    (S : Finset (Fin m)) (hSr : #S ≤ r) :
    LinearIndependent (ZMod 2)
      (fun (e : S) (j : Fin n) => if j ∈ H e.val then (1 : ZMod 2) else 0) ∧
    ∀ b : Fin m → Bool,
      #{x : Fin n → Bool | ∀ e ∈ S, parityOn (H e) x = b e} = 2 ^ (n - #S) :=
  ⟨linearIndependent_of_strictHalfExpander hH S hSr,
    card_solutions_eq_of_strictHalfExpander hH S hSr⟩

/-! ### 3. Zero-TV adaptive polarity-gauge indistinguishability -/

private lemma freeM_gauge_indistinguishable_aux {m n k r w : ℕ}
    {H : Fin m → Finset (Fin n)} (hH : IsStrictHalfExpander H k r) (b : Fin m → Bool)
    {Q A : Type*} (supp : Q → Finset (Fin m)) (hw : ∀ q, #(supp q) ≤ w)
    (resp : Q → (Fin m → Bool) → A)
    (hresp : ∀ q f g, (∀ e ∈ supp q, f e = g e) → resp q f = resp q g) :
    ∀ (T : (PFunctor.monomial Q A).FreeM Bool) (d : ℕ) (S : Finset (Fin m)) (val : Fin m → Bool),
      #S + w * d ≤ r →
      (∀ z : Fin n → Bool, (∀ e ∈ S, (b e ^^ parityOn (H e) z) = val e) →
        T.countQueries (fun q => resp q (fun e => b e ^^ parityOn (H e) z)) ≤ d) →
      (∀ z : Fin n → Bool, (∀ e ∈ S, parityOn (H e) z = val e) →
        T.countQueries (fun q => resp q (fun e => parityOn (H e) z)) ≤ d) →
      #{z : Fin n → Bool | (∀ e ∈ S, (b e ^^ parityOn (H e) z) = val e) ∧
          T.eval (fun q => resp q (fun e => b e ^^ parityOn (H e) z)) = true} =
        #{z : Fin n → Bool | (∀ e ∈ S, parityOn (H e) z = val e) ∧
          T.eval (fun q => resp q (fun e => parityOn (H e) z)) = true}
  | .pure out, d, S, val, hSr, _, _ => by
    cases out with
    | false =>
      simp only [PFunctor.FreeM.eval, Bool.false_eq_true, and_false, filter_false, card_empty]
    | true =>
      simp only [PFunctor.FreeM.eval, and_true]
      have h1 := card_solutions_eq_of_strictHalfExpander hH S (by omega)
      have hL : #{z : Fin n → Bool | ∀ e ∈ S, (b e ^^ parityOn (H e) z) = val e} =
          #{z : Fin n → Bool | ∀ e ∈ S, parityOn (H e) z = (b e ^^ val e)} := by
        congr 1
        ext z
        simp only [mem_filter, mem_univ, true_and]
        refine forall₂_congr fun e _ => ?_
        cases b e <;> cases parityOn (H e) z <;> cases val e <;> decide
      rw [hL, h1 (fun e => b e ^^ val e), h1 val]
  | .liftBind q next, d, S, val, hSr, hd1, hd2 => by
    have hne : (univ.filter fun z : Fin n → Bool => ∀ e ∈ S, parityOn (H e) z = val e).Nonempty :=
      card_pos.1 (by rw [card_solutions_eq_of_strictHalfExpander hH S (by omega) val]; positivity)
    obtain ⟨z₀, hz₀⟩ := hne
    have hd_pos : 1 ≤ d := by
      have hq0 := hd2 z₀ (mem_filter.1 hz₀).2
      simp only [PFunctor.FreeM.countQueries_liftBind] at hq0
      omega
    let S' := S ∪ supp q
    let D := S' \ S
    have hS'card : #S' ≤ #S + w := (card_union_le S (supp q)).trans (Nat.add_le_add_left (hw q) _)
    have hpart (shift : Fin m → Bool) :
        #{z : Fin n → Bool | (∀ e ∈ S, (shift e ^^ parityOn (H e) z) = val e) ∧
            (PFunctor.FreeM.liftBind (P := PFunctor.monomial Q A) q next).eval
              (fun q' => resp q' (fun e => shift e ^^ parityOn (H e) z)) = true} =
          ∑ u : D → Bool,
            let val' : Fin m → Bool := fun e => if h : e ∈ D then u ⟨e, h⟩ else val e
            #{z : Fin n → Bool | (∀ e ∈ S', (shift e ^^ parityOn (H e) z) = val' e) ∧
              (next (resp q val')).eval
                (fun q' => resp q' (fun e => shift e ^^ parityOn (H e) z)) = true} := by
      let f (z : Fin n → Bool) (e : Fin m) : Bool := shift e ^^ parityOn (H e) z
      rw [Finset.card_eq_sum_card_fiberwise (f := fun z (e : D) => f z e.val) (t := univ)
        (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun u _ => congrArg Finset.card <| Finset.ext fun z => ?_
      rw [mem_filter, mem_filter, mem_filter]
      simp only [mem_univ, true_and, PFunctor.FreeM.eval_liftBind]
      have hiff : (∀ e ∈ S', f z e = if h : e ∈ D then u ⟨e, h⟩ else val e) ↔
          (∀ e ∈ S, f z e = val e) ∧ (fun e : D => f z e.val) = u := by
        refine ⟨fun hS' => ⟨fun e heS => ?_, funext fun ⟨e, heD⟩ => ?_⟩, ?_⟩
        · simpa only [D, mem_sdiff, heS, not_true_eq_false, and_false, ↓reduceDIte] using
            hS' e (mem_union_left _ heS)
        · simpa only [heD, ↓reduceDIte] using hS' e (mem_sdiff.1 heD).1
        · rintro ⟨hS, rfl⟩ e heS'
          by_cases heD : e ∈ D
          · simp only [heD, ↓reduceDIte]
          · simp only [heD, ↓reduceDIte, hS e (by_contra fun h => heD (mem_sdiff.2 ⟨heS', h⟩))]
      rw [and_right_comm, ← hiff]
      exact and_congr_right fun hS'_z => by
        rw [hresp q (f z) _ fun e he => hS'_z e (mem_union_right S he)]
    have hL := hpart b
    have hR := hpart (fun _ => false)
    simp only [Bool.false_xor] at hR
    rw [hL, hR]
    refine sum_congr rfl fun u _ => ?_
    let val' : Fin m → Bool := fun e => if h : e ∈ D then u ⟨e, h⟩ else val e
    have hbound : #S' + w * (d - 1) ≤ r := by
      have hmul : w * (d - 1) + w = w * d := by
        conv_rhs => rw [show d = (d - 1) + 1 by omega]
        ring
      omega
    have hq_sub (shift : Fin m → Bool)
        (hd : ∀ z : Fin n → Bool, (∀ e ∈ S, (shift e ^^ parityOn (H e) z) = val e) →
          (PFunctor.FreeM.liftBind (P := PFunctor.monomial Q A) q next).countQueries
            (fun q' => resp q' (fun e => shift e ^^ parityOn (H e) z)) ≤ d)
        (z : Fin n → Bool) (hz : ∀ e ∈ S', (shift e ^^ parityOn (H e) z) = val' e) :
        (next (resp q val')).countQueries
          (fun q' => resp q' (fun e => shift e ^^ parityOn (H e) z)) ≤ d - 1 := by
      have hreq := hresp q _ _ fun e he => hz e (mem_union_right S he)
      have hq := hd z fun e he => by
        simpa only [val', D, mem_sdiff, he, not_true_eq_false, and_false, ↓reduceDIte] using
          hz e (mem_union_left _ he)
      rw [PFunctor.FreeM.countQueries_liftBind, hreq] at hq
      omega
    exact freeM_gauge_indistinguishable_aux hH b supp hw resp hresp
      (next (resp q val')) (d - 1) S' val' hbound (hq_sub b hd1)
      (by simpa only [Bool.false_xor] using
        hq_sub (fun _ => false) (by simpa only [Bool.false_xor] using hd2))

private lemma freeM_eval_toFreeM {Q β : Type*} (t : DecisionTree Q β) (O : Q → Bool) :
    t.toFreeM.eval O = t.eval O := by
  induction t with
  | leaf b => rfl
  | node q t₀ t₁ ih₀ ih₁ =>
    change PFunctor.FreeM.eval O (cond (O q) t₁.toFreeM t₀.toFreeM) =
      cond (O q) (t₁.eval O) (t₀.eval O)
    cases O q <;> [exact ih₀; exact ih₁]

private lemma freeM_countQueries_toFreeM_le {Q β : Type*} (t : DecisionTree Q β) (O : Q → Bool) :
    t.toFreeM.countQueries O ≤ t.depth := by
  induction t with
  | leaf _ => exact Nat.zero_le _
  | node q t₀ t₁ ih₀ ih₁ =>
    change 1 + PFunctor.FreeM.countQueries O (cond (O q) t₁.toFreeM t₀.toFreeM) ≤
      max t₀.depth t₁.depth + 1
    cases O q <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- **Exact zero-TV adaptive polarity-gauge indistinguishability for RHS queries**
(step after [BogdanovObataTrevisan2002]): any `DecisionTree` of depth `≤ r` querying equation
right-hand sides `c e` has the same acceptance count under the planted gauge `parityOn (H e) z`
and the shifted gauge `b e ^^ parityOn (H e) z`. -/
theorem decisionTree_gauge_indistinguishable {m n k r : ℕ}
    {H : Fin m → Finset (Fin n)} (hH : IsStrictHalfExpander H k r) (b : Fin m → Bool)
    (t : DecisionTree (Fin m) Bool) (ht : t.depth ≤ r) :
    #{z : Fin n → Bool | t.eval (fun e => b e ^^ parityOn (H e) z) = true} =
      #{z : Fin n → Bool | t.eval (fun e => parityOn (H e) z) = true} := by
  have haux := freeM_gauge_indistinguishable_aux hH b (w := 1)
    (fun e => {e}) (fun _ => by simp only [card_singleton, le_refl])
    (fun e f => f e) (fun e f g hfg => hfg e (mem_singleton_self e))
    t.toFreeM t.depth ∅ (fun _ => false)
    (by simp only [card_empty, zero_add, one_mul]; exact ht)
    (fun _ _ => freeM_countQueries_toFreeM_le t _)
    (fun _ _ => freeM_countQueries_toFreeM_le t _)
  simpa only [notMem_empty, false_implies, implies_true, true_and, freeM_eval_toFreeM] using haux

/-- **Exact zero-TV adaptive polarity-gauge indistinguishability for bounded-arity port queries**
(step after [BogdanovObataTrevisan2002], preparing the bounded-degree incidence-list model for the
remaining `3-Colorability` gadget reduction tracked in `#13442`): for any map
`inc : Fin n → Fin Δ → Option (Fin m)` assigning at most `Δ` equation slots per query vertex, any
adaptive `(PFunctor.monomial (Fin n) (Fin Δ → Option (Fin m × Bool))).FreeM Bool` program making
at most `d` queries with `Δ * d ≤ r` has identical acceptance counts under the planted and shifted
gauges. -/
theorem incidence_gauge_indistinguishable {m n k r Δ d : ℕ}
    {H : Fin m → Finset (Fin n)} (hH : IsStrictHalfExpander H k r) (b : Fin m → Bool)
    (T : (PFunctor.monomial (Fin n) (Fin Δ → Option (Fin m × Bool))).FreeM Bool)
    (hTd : ∀ O, T.countQueries O ≤ d) (hdr : Δ * d ≤ r)
    (inc : Fin n → Fin Δ → Option (Fin m)) :
    #{z : Fin n → Bool | T.eval (fun j p =>
        (inc j p).map fun e => (e, b e ^^ parityOn (H e) z)) = true} =
      #{z : Fin n → Bool | T.eval (fun j p =>
        (inc j p).map fun e => (e, parityOn (H e) z)) = true} := by
  let supp : Fin n → Finset (Fin m) := fun j => univ.biUnion fun p => (inc j p).toFinset
  have hsupp : ∀ j, #(supp j) ≤ Δ := fun j => by
    calc #(supp j) ≤ ∑ p : Fin Δ, #((inc j p).toFinset) := card_biUnion_le
      _ ≤ ∑ _ : Fin Δ, 1 := sum_le_sum fun p _ => by cases inc j p <;> simp
      _ = Δ := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have haux := freeM_gauge_indistinguishable_aux hH b (w := Δ) supp hsupp
    (fun j f p => (inc j p).map fun e => (e, f e))
    (fun j f g hfg => funext fun p => by
      cases hp : inc j p with
      | none => rfl
      | some e =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
        exact hfg e (mem_biUnion.2 ⟨p, mem_univ p, by simp [hp]⟩))
    T d ∅ (fun _ => false) (by simp only [card_empty, zero_add]; exact hdr)
    (fun _ _ => hTd _) (fun _ _ => hTd _)
  simpa only [notMem_empty, false_implies, implies_true, true_and] using haux

/-! ### 4. Canonical `3`-CNF encoding (`Logic.PL.xorCNF`) and configuration-model expanders -/

private lemma length_parityOnEq_three {n : ℕ} {B : Finset (Fin n)} (hB : #B = 3) (c : Bool) :
    (Logic.PL.CNF.parityOnEq B c).length = 4 := by
  rw [Logic.PL.CNF.length_parityOnEq (card_pos.1 (by omega)), hB]
  rfl

private lemma xorCNF_props {m n Δ : ℕ} {H : Fin m → Finset (Fin n)}
    (h3 : ∀ e : Fin m, #(H e) = 3) (hΔ : ∀ j : Fin n, #{e : Fin m | j ∈ H e} ≤ Δ)
    (b : Fin m → Bool) :
    (Logic.PL.xorCNF H b).length = 4 * m ∧
    (∀ c ∈ Logic.PL.xorCNF H b, c.length = 3) ∧
    (∀ j : Fin n, (Logic.PL.xorCNF H b).occurrences j ≤ 4 * Δ) ∧
    (∀ x : Fin n → Bool,
      #{e : Fin m | b e ≠ parityOn (H e) x} ≤ (Logic.PL.xorCNF H b).countUnsat x) := by
  have hlen : (Logic.PL.xorCNF H b).length = 4 * m := Logic.PL.length_xorCNF_eq_four_mul h3 b
  have hc3 : ∀ c ∈ Logic.PL.xorCNF H b, c.length = 3 :=
    fun _ hc => Logic.PL.length_of_mem_xorCNF h3 b hc
  have hocc : ∀ j : Fin n, (Logic.PL.xorCNF H b).occurrences j ≤ 4 * Δ := by
    intro j
    rw [Logic.PL.CNF.occurrences, Logic.PL.xorCNF, List.countP_flatMap]
    dsimp only [Function.comp_def]
    have hsum_le : ((List.finRange m).map fun e =>
        (Logic.PL.CNF.parityOnEq (H e) (b e)).countP fun c => decide (∃ l ∈ c, l.1 = j)).sum ≤
        ∑ e : Fin m, if j ∈ H e then 4 else 0 := by
      rw [← Fin.sum_univ_def]
      refine sum_le_sum fun e _ => ?_
      by_cases hj : j ∈ H e
      · simp only [hj, ↓reduceIte]
        exact (List.countP_le_length).trans_eq (length_parityOnEq_three (h3 e) (b e))
      · simp only [hj, ↓reduceIte]
        rw [Nat.le_zero, List.countP_eq_zero]
        intro c hc
        simp only [decide_eq_true_eq, not_exists, not_and]
        intro l hl hlj
        obtain ⟨y, rfl⟩ := Logic.PL.CNF.exists_eq_exclude_of_mem_parityOnEq hc
        exact hj (hlj ▸ (Logic.PL.Clause.mem_exclude.1 hl).1)
    calc ((List.finRange m).map fun e =>
            (Logic.PL.CNF.parityOnEq (H e) (b e)).countP fun c => decide (∃ l ∈ c, l.1 = j)).sum
        ≤ ∑ e : Fin m, if j ∈ H e then 4 else 0 := hsum_le
      _ = 4 * #{e : Fin m | j ∈ H e} := by
          rw [sum_ite, sum_const, sum_const_zero, add_zero, smul_eq_mul, mul_comm]
      _ ≤ 4 * Δ := Nat.mul_le_mul_left 4 (hΔ j)
  have hunsat : ∀ x : Fin n → Bool,
      #{e : Fin m | b e ≠ parityOn (H e) x} ≤ (Logic.PL.xorCNF H b).countUnsat x := by
    intro x
    rw [Logic.PL.CNF.countUnsat, Logic.PL.xorCNF, List.countP_flatMap]
    dsimp only [Function.comp_def]
    rw [← Fin.sum_univ_def, card_filter]
    refine sum_le_sum fun e _ => ?_
    split_ifs with hne
    · by_contra h0
      have hzero : (Logic.PL.CNF.parityOnEq (H e) (b e)).countUnsat x = 0 := by
        simpa only [Logic.PL.CNF.countUnsat] using Nat.eq_zero_of_not_pos (by omega)
      have hev := Logic.PL.CNF.countUnsat_eq_zero_iff.1 hzero
      exact hne ((Logic.PL.CNF.eval_parityOnEq_eq_true_iff (H e) (b e) x).1 hev).symm
    · exact Nat.zero_le _
  exact ⟨hlen, hc3, hocc, hunsat⟩

/-- Pure-`ℕ` strict inequality `2 ^ n * 10 ^ m < 2 ^ m * 9 ^ (m - k₀)` when `3 * n ≤ m` and
`10 * k₀ ≤ m`. -/
private lemma two_pow_mul_ten_pow_lt {m n k₀ : ℕ} (hm0 : 0 < m) (hmn : 3 * n ≤ m)
    (hk0 : 10 * k₀ ≤ m) : 2 ^ n * 10 ^ m < 2 ^ m * 9 ^ (m - k₀) := by
  have hpow10 : (10 ^ m) ^ 10 < (2 ^ (m - n) * 9 ^ (m - k₀)) ^ 10 := by
    have hbase : 10 ^ 10 < 32 * 9 ^ 9 := by norm_num
    calc (10 ^ m) ^ 10 = (10 ^ 10) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (32 * 9 ^ 9) ^ m := Nat.pow_lt_pow_left hbase (by omega)
      _ = 2 ^ (5 * m) * 9 ^ (9 * m) := by
          rw [mul_pow, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ (10 * (m - n)) * 9 ^ (10 * (m - k₀)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
            (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (2 ^ (m - n) * 9 ^ (m - k₀)) ^ 10 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (m - n) 10, mul_comm (m - k₀) 10]
  have hroot := lt_of_pow_lt_pow_left₀ 10 (Nat.zero_le _) hpow10
  calc 2 ^ n * 10 ^ m < 2 ^ n * (2 ^ (m - n) * 9 ^ (m - k₀)) :=
        Nat.mul_lt_mul_of_pos_left hroot (Nat.two_pow_pos n)
    _ = 2 ^ m * 9 ^ (m - k₀) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]

/-- Existence of a `(1 / 10)`-far right-hand side `b : Fin m → Bool` when `3 * n ≤ m`. -/
private lemma exists_far_rhs {m n : ℕ} (hm0 : 0 < m) (hmn : 3 * n ≤ m)
    (H : Fin m → Finset (Fin n)) :
    ∃ b : Fin m → Bool, ∀ x : Fin n → Bool, m ≤ 10 * #{e : Fin m | b e ≠ parityOn (H e) x} := by
  let k₀ := (m - 1) / 10
  let Bad : Finset (Fin m → Bool) := univ.filter fun b =>
    ∃ x : Fin n → Bool, #{e : Fin m | b e ≠ parityOn (H e) x} ≤ k₀
  have hball (c : Fin m → Bool) :
      #{b : Fin m → Bool | #{e : Fin m | b e ≠ c e} ≤ k₀} =
        ∑ j ∈ range (k₀ + 1), m.choose j := by
    have heq : (univ.filter fun b : Fin m → Bool => #{e : Fin m | b e ≠ c e} ≤ k₀) =
        univ.filter fun b : Fin m → Bool => hammingDist c b ≤ k₀ := by
      ext b
      simp only [mem_filter, mem_univ, true_and, hammingDist, ne_comm]
    rw [heq, Cslib.Code.card_filter_hammingDist_le_eq_sum]
    refine sum_congr rfl fun j _ => ?_
    simpa [Fintype.card_fin] using
      Cslib.Code.card_filter_hammingDist_eq_choose_mul_pow (q := 2) (fun _ => Fintype.card_bool) c j
  have hBad_le : #Bad ≤ ∑ x : Fin n → Bool,
      #{b : Fin m → Bool | #{e : Fin m | b e ≠ parityOn (H e) x} ≤ k₀} :=
    (card_le_card fun b hb => by
      obtain ⟨x, hx⟩ := (mem_filter.1 hb).2
      exact mem_biUnion.2 ⟨x, mem_univ x, mem_filter.2 ⟨mem_univ b, hx⟩⟩).trans card_biUnion_le
  have hsum9 : (∑ j ∈ range (k₀ + 1), m.choose j) * 9 ^ (m - k₀) ≤ 10 ^ m := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 9 ^ k₀)
    calc 9 ^ k₀ * ((∑ j ∈ range (k₀ + 1), m.choose j) * 9 ^ (m - k₀))
        = (∑ j ∈ range (k₀ + 1), m.choose j) * 9 ^ m := by
            rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega)]
      _ ≤ 9 ^ k₀ * 10 ^ m := by simpa using Cslib.sum_range_choose_mul_pow_le 9 m k₀
  have hmul : #Bad * 9 ^ (m - k₀) < 2 ^ m * 9 ^ (m - k₀) := by
    calc #Bad * 9 ^ (m - k₀)
        ≤ (2 ^ n * ∑ j ∈ range (k₀ + 1), m.choose j) * 9 ^ (m - k₀) := by
          refine Nat.mul_le_mul_right _ (hBad_le.trans ?_)
          simp only [hball, sum_const, card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_bool, smul_eq_mul, le_refl]
      _ = 2 ^ n * ((∑ j ∈ range (k₀ + 1), m.choose j) * 9 ^ (m - k₀)) := by ring
      _ ≤ 2 ^ n * 10 ^ m := Nat.mul_le_mul_left _ hsum9
      _ < 2 ^ m * 9 ^ (m - k₀) := two_pow_mul_ten_pow_lt hm0 hmn (by omega)
  have hBad_lt : #Bad < Fintype.card (Fin m → Bool) := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
      Nat.lt_of_mul_lt_mul_right hmul
  obtain ⟨b, hb⟩ : (univ \ Bad).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ Bad), card_univ]; omega
  refine ⟨b, fun x => ?_⟩
  have hnot := (mem_sdiff.1 hb).2
  simp only [Bad, mem_filter, mem_univ, true_and, not_exists, not_le] at hnot
  have := hnot x
  omega

/-- Half-edge slot index for equation `e : Fin (4 * n)` and position `t : Fin 3`. -/
private def configSlot {n : ℕ} (e : Fin (4 * n)) (t : Fin 3) : Fin (12 * n) :=
  ⟨3 * e.val + t.val, by have := e.isLt; have := t.isLt; omega⟩

/-- Vertex bucket assigned to half-edge `u : Fin (12 * n)`. -/
private def configVert {n : ℕ} (u : Fin (12 * n)) : Fin n :=
  ⟨u.val / 12, Nat.div_lt_of_lt_mul (by have := u.isLt; omega)⟩

/-- All `12` half-edges belonging to vertex `j : Fin n`. -/
private def configBucket {n : ℕ} (j : Fin n) : Finset (Fin (12 * n)) :=
  univ.filter fun u => configVert u = j

/-- Raw hyperedge induced by configuration-model matching `π`. -/
private def configRawH {n : ℕ} (π : Equiv.Perm (Fin (12 * n))) (e : Fin (4 * n)) :
    Finset (Fin n) :=
  (univ : Finset (Fin 3)).image fun t => configVert (π (configSlot e t))

private lemma configSlot_injective (n : ℕ) :
    Function.Injective (Function.uncurry (configSlot (n := n))) := by
  rintro ⟨e₁, t₁⟩ ⟨e₂, t₂⟩ h
  have hv : 3 * e₁.val + t₁.val = 3 * e₂.val + t₂.val := congrArg Fin.val h
  have ht1 := t₁.isLt; have ht2 := t₂.isLt
  have hhe : e₁.val = e₂.val := by omega
  have hht : t₁.val = t₂.val := by omega
  exact Prod.ext (Fin.ext hhe) (Fin.ext hht)

private lemma card_configBucket {n : ℕ} (j : Fin n) : #(configBucket j) = 12 := by
  have heq : configBucket j = (univ : Finset (Fin 12)).image fun r =>
      ⟨12 * j.val + r.val, by have := j.isLt; have := r.isLt; omega⟩ := by
    ext u
    simp only [configBucket, configVert, mem_filter, mem_univ, true_and, mem_image, Fin.ext_iff]
    exact ⟨fun hu => ⟨⟨u.val % 12, Nat.mod_lt _ (by decide)⟩, by
      change 12 * j.val + u.val % 12 = u.val; omega⟩,
      fun ⟨r, hr⟩ => by have := r.isLt; omega⟩
  rw [heq, card_image_of_injective _ fun r₁ r₂ h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only at this; omega), card_univ, Fintype.card_fin]

/-- Exact permutation count making two distinct half-edges share the same vertex bucket. -/
private lemma card_config_pair_collision {n : ℕ} (u₁ u₂ : Fin (12 * n)) (hne : u₁ ≠ u₂) :
    #{π : Equiv.Perm (Fin (12 * n)) | configVert (π u₁) = configVert (π u₂)} =
      132 * n * (12 * n - 2).factorial := by
  have hdisj : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun j => univ.filter fun π : Equiv.Perm (Fin (12 * n)) =>
        π u₁ ∈ configBucket j ∧ π u₂ ∈ configBucket j) := by
    intro j₁ _ j₂ _ hj12
    refine Finset.disjoint_left.2 fun π h1 h2 => hj12 ?_
    exact (mem_filter.1 (mem_filter.1 h1).2.1).2.symm.trans (mem_filter.1 (mem_filter.1 h2).2.1).2
  have hunion : (univ.filter fun π : Equiv.Perm (Fin (12 * n)) =>
      configVert (π u₁) = configVert (π u₂)) =
      univ.biUnion fun j : Fin n => univ.filter fun π : Equiv.Perm (Fin (12 * n)) =>
        π u₁ ∈ configBucket j ∧ π u₂ ∈ configBucket j := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, configBucket]
    exact ⟨fun h => ⟨configVert (π u₁), rfl, h.symm⟩, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
  rw [hunion, card_biUnion hdisj]
  have hj_card : ∀ j : Fin n,
      #{π : Equiv.Perm (Fin (12 * n)) | π u₁ ∈ configBucket j ∧ π u₂ ∈ configBucket j} =
        132 * (12 * n - 2).factorial := fun j => by
    have hperm := Equiv.Perm.card_filter_forall_mem_eq
      ({u₁, u₂} : Finset (Fin (12 * n))) (configBucket j)
    rw [card_configBucket j, card_pair hne, Fintype.card_fin] at hperm
    change _ = (12).descFactorial 2 * (12 * n - 2).factorial
    convert hperm using 2
    ext π; simp [mem_filter]
  simp only [hj_card, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Markov bound on the number of configuration-model permutations with `≥ 48` degenerate edges. -/
private lemma card_badDegen_bound {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    4 * #{π : Equiv.Perm (Fin (12 * n)) | 48 ≤ #{e : Fin (4 * n) | #(configRawH π e) < 3}} <
      (12 * n).factorial := by
  let BadDegen := univ.filter fun π : Equiv.Perm (Fin (12 * n)) =>
    48 ≤ #{e : Fin (4 * n) | #(configRawH π e) < 3}
  let pairs : Finset (Fin (4 * n) × Fin 3 × Fin 3) := univ.filter fun p => p.2.1 < p.2.2
  have hpairs_card : #pairs = 12 * n := by
    have h3 : #{q : Fin 3 × Fin 3 | q.1 < q.2} = 3 := by decide
    have heq : pairs = (univ : Finset (Fin (4 * n))) ×ˢ
        (univ.filter fun q : Fin 3 × Fin 3 => q.1 < q.2) := by
      ext ⟨e, q⟩
      simp [pairs]
    rw [heq, card_product, card_univ, Fintype.card_fin, h3]
    ring
  have hdeg_le (π : Equiv.Perm (Fin (12 * n))) :
      #{e : Fin (4 * n) | #(configRawH π e) < 3} ≤
        #{p ∈ pairs | configVert (π (configSlot p.1 p.2.1)) =
          configVert (π (configSlot p.1 p.2.2))} := by
    refine (card_le_card fun e he => ?_).trans (card_image_le (f := Prod.fst))
    rw [mem_image]
    have hcard := (mem_filter.1 he).2
    by_contra hno
    push Not at hno
    have hinj : Function.Injective fun t : Fin 3 => configVert (π (configSlot e t)) := by
      intro t₁ t₂ ht
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact hno (e, (t₁, t₂)) (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, ht⟩) rfl
      · exact hno (e, (t₂, t₁)) (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, ht.symm⟩) rfl
    have hc3 : #(configRawH π e) = 3 := by
      rw [configRawH, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    omega
  have h48 : 48 * #BadDegen ≤ 12 * n * (132 * n * (12 * n - 2).factorial) := by
    calc 48 * #BadDegen = ∑ _ ∈ BadDegen, 48 := by simp [mul_comm]
      _ ≤ ∑ π ∈ BadDegen, #{e : Fin (4 * n) | #(configRawH π e) < 3} :=
          sum_le_sum fun π hπ => (mem_filter.1 hπ).2
      _ ≤ ∑ π : Equiv.Perm (Fin (12 * n)), #{e : Fin (4 * n) | #(configRawH π e) < 3} :=
          sum_le_sum_of_subset (subset_univ _)
      _ ≤ ∑ π : Equiv.Perm (Fin (12 * n)), ∑ p ∈ pairs,
            if configVert (π (configSlot p.1 p.2.1)) =
              configVert (π (configSlot p.1 p.2.2)) then 1 else 0 :=
          sum_le_sum fun π _ => by simpa only [card_filter] using hdeg_le π
      _ = ∑ p ∈ pairs, #{π : Equiv.Perm (Fin (12 * n)) |
            configVert (π (configSlot p.1 p.2.1)) = configVert (π (configSlot p.1 p.2.2))} := by
          rw [sum_comm]
          simp only [card_filter]
      _ = 12 * n * (132 * n * (12 * n - 2).factorial) := by
          rw [sum_congr rfl fun p hp => card_config_pair_collision _ _ fun h =>
            (mem_filter.1 hp).2.ne (Prod.mk.inj (configSlot_injective n
              (a₁ := (p.1, p.2.1)) (a₂ := (p.1, p.2.2)) h)).2,
            sum_const, hpairs_card, smul_eq_mul]
  have hfact2 : (12 * n).factorial = 12 * n * (12 * n - 1) * (12 * n - 2).factorial := by
    have := Nat.factorial_mul_descFactorial (n := 12 * n) (k := 2) (by omega)
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at this
    rw [← this]
    ring
  refine Nat.lt_of_mul_lt_mul_left (a := 12 * (12 * n - 1)) ?_
  calc 12 * (12 * n - 1) * (4 * #BadDegen) = (12 * n - 1) * (48 * #BadDegen) := by ring
    _ ≤ (12 * n - 1) * (12 * n * (132 * n * (12 * n - 2).factorial)) :=
        Nat.mul_le_mul_left _ h48
    _ = 132 * n * (12 * n * (12 * n - 1) * (12 * n - 2).factorial) := by ring
    _ = 132 * n * (12 * n).factorial := by rw [← hfact2]
    _ < 12 * (12 * n - 1) * (12 * n).factorial :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)

/-- Union-bound cover cardinality for expansion-failing permutations at subset size `s`. -/
private lemma card_badExp_cover_bound {n s t : ℕ} (htn : t ≤ n) (ht_ge : 4 * (t + 1) ≥ 7 * s) :
    #{π : Equiv.Perm (Fin (12 * n)) |
        ∃ S : Finset (Fin (4 * n)), #S = s ∧ 4 * #(S.biUnion (configRawH π)) < 7 * s} ≤
      (4 * n).choose s * n.choose t * (12 * t).descFactorial (3 * s) *
        (12 * n - 3 * s).factorial := by
  let Sset := powersetCard s (univ : Finset (Fin (4 * n)))
  let Tset := powersetCard t (univ : Finset (Fin n))
  let cover := (Sset ×ˢ Tset).biUnion fun p =>
    univ.filter fun π : Equiv.Perm (Fin (12 * n)) =>
      ∀ x ∈ (p.1 ×ˢ (univ : Finset (Fin 3))).image (Function.uncurry configSlot),
        π x ∈ p.2.biUnion configBucket
  have hsub : (univ.filter fun π : Equiv.Perm (Fin (12 * n)) =>
      ∃ S : Finset (Fin (4 * n)), #S = s ∧ 4 * #(S.biUnion (configRawH π)) < 7 * s) ⊆ cover := by
    intro π hπ
    obtain ⟨S, hScard, hSlt⟩ := (mem_filter.1 hπ).2
    have hUle : #(S.biUnion (configRawH π)) ≤ t := by omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq (s := univ \ S.biUnion (configRawH π))
      (n := t - #(S.biUnion (configRawH π))) (by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)
    let T := S.biUnion (configRawH π) ∪ B
    have hUT : S.biUnion (configRawH π) ⊆ T := subset_union_left
    have hTcard' : #T = t := by
      have hdisj : Disjoint (S.biUnion (configRawH π)) B :=
        disjoint_sdiff_self_right.mono_right hBsub
      rw [card_union_of_disjoint hdisj, hBcard]; omega
    refine mem_biUnion.2 ⟨(S, T), mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hScard⟩,
      mem_powersetCard.2 ⟨subset_univ _, hTcard'⟩⟩, mem_filter.2 ⟨mem_univ _, fun x hx => ?_⟩⟩
    obtain ⟨⟨e, i⟩, hei, rfl⟩ := mem_image.1 hx
    have hvT : configVert (π (configSlot e i)) ∈ T :=
      hUT (mem_biUnion.2 ⟨e, (mem_product.1 hei).1, mem_image.2 ⟨i, mem_univ i, rfl⟩⟩)
    exact mem_biUnion.2 ⟨configVert (π (configSlot e i)), hvT, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  calc _ ≤ #cover := card_le_card hsub
    _ ≤ ∑ p ∈ Sset ×ˢ Tset,
          #{π : Equiv.Perm (Fin (12 * n)) |
            ∀ x ∈ (p.1 ×ˢ (univ : Finset (Fin 3))).image (Function.uncurry configSlot),
              π x ∈ p.2.biUnion configBucket} := card_biUnion_le
    _ = ∑ _ ∈ Sset ×ˢ Tset, (12 * t).descFactorial (3 * s) * (12 * n - 3 * s).factorial := by
        refine sum_congr rfl fun ⟨S, T⟩ hp => ?_
        obtain ⟨hS, hT⟩ := mem_product.1 hp
        have hAcard : #((S ×ˢ (univ : Finset (Fin 3))).image
            (Function.uncurry configSlot)) = 3 * s := by
          rw [card_image_of_injective _ (configSlot_injective n), card_product,
            (mem_powersetCard.1 hS).2, card_univ, Fintype.card_fin]; ring
        have hBcard : #(T.biUnion configBucket) = 12 * t := by
          rw [Finset.card_biUnion fun j₁ _ j₂ _ hne => Finset.disjoint_left.2 fun u h1 h2 =>
            hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)]
          simp only [card_configBucket, sum_const, (mem_powersetCard.1 hT).2, smul_eq_mul, mul_comm]
        have hperm := Equiv.Perm.card_filter_forall_mem_eq
          ((S ×ˢ (univ : Finset (Fin 3))).image (Function.uncurry configSlot))
          (T.biUnion configBucket)
        rw [hAcard, hBcard, Fintype.card_fin] at hperm
        convert hperm using 2; ext π; simp [mem_filter]
    _ = (4 * n).choose s * n.choose t * (12 * t).descFactorial (3 * s) *
          (12 * n - 3 * s).factorial := by
        rw [sum_const, card_product, card_powersetCard, card_powersetCard, card_univ,
          card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]; ring

/-- Lower bound `(11 * n) ^ (3 * s) * (12 * n - 3 * s)! ≤ (12 * n)!` when `3 * s ≤ n`. -/
private lemma eleven_pow_mul_factorial_le {n s : ℕ} (h3s : 3 * s ≤ n) :
    (11 * n) ^ (3 * s) * (12 * n - 3 * s).factorial ≤ (12 * n).factorial := by
  have hle_desc : ∀ c : ℕ, c ≤ n → (11 * n) ^ c ≤ (12 * n).descFactorial c := by
    intro c
    induction c with
    | zero => intro _; simp
    | succ c ih =>
      intro hc
      rw [pow_succ, Nat.descFactorial_succ, mul_comm (12 * n - c)]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  calc (11 * n) ^ (3 * s) * (12 * n - 3 * s).factorial
      ≤ (12 * n).descFactorial (3 * s) * (12 * n - 3 * s).factorial :=
        Nat.mul_le_mul_right _ (hle_desc (3 * s) h3s)
    _ = (12 * n).factorial := by
        rw [mul_comm, Nat.factorial_mul_descFactorial (by omega)]

/-- Numeric fourth-power inequality eliminating the configuration-model exponential constants. -/
private lemma badExp_const_ineq {s t : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t) (h4t : 4 * t ≤ 7 * s - 1) :
    2 ^ (s + 4) * (3 ^ (s + t) * 4 ^ s * 12 ^ (3 * s) * 7 ^ (3 * s - t)) ≤
      4 ^ (3 * s - t) * 11 ^ (3 * s) * (2 ^ 40) ^ (2 * s - t) := by
  let e := 2 * s - t
  have h4e : s + 1 ≤ 4 * e := by dsimp [e]; omega
  refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.zero_le _) ?_
  have h74 : 7 ^ (3 * s - t) * 4 ^ (2 * s) ≤ 4 ^ (3 * s - t) * 7 ^ (2 * s) := by
    have hts : 3 * s - t + (t - s) = 2 * s := by omega
    calc 7 ^ (3 * s - t) * 4 ^ (2 * s)
        = 7 ^ (3 * s - t) * 4 ^ (3 * s - t) * 4 ^ (t - s) := by rw [← hts, pow_add]; ring
      _ ≤ 7 ^ (3 * s - t) * 4 ^ (3 * s - t) * 7 ^ (t - s) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 4 ^ (3 * s - t) * 7 ^ (2 * s) := by rw [← hts, pow_add]; ring
  have h4_pos : 0 < (4 ^ (2 * s)) ^ 4 := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ h4_pos
  have hbase : 2 ^ 4 * 3 ^ 11 * 12 ^ 12 * 7 ^ 8 ≤ 4 ^ 4 * 11 ^ 12 * 2 ^ 40 := by norm_num
  calc (2 ^ (s + 4) * (3 ^ (s + t) * 4 ^ s * 12 ^ (3 * s) * 7 ^ (3 * s - t))) ^ 4 *
          (4 ^ (2 * s)) ^ 4
      = (2 ^ (s + 4) * 3 ^ (s + t) * 4 ^ s * 12 ^ (3 * s) *
          (7 ^ (3 * s - t) * 4 ^ (2 * s))) ^ 4 := by ring
    _ ≤ (2 ^ (s + 4) * 3 ^ (s + t) * 4 ^ s * 12 ^ (3 * s) *
          (4 ^ (3 * s - t) * 7 ^ (2 * s))) ^ 4 := by gcongr
    _ = 2 ^ 16 * 4 ^ (4 * s) * (2 ^ (4 * s) * 3 ^ (4 * (s + t)) * 12 ^ (12 * s) * 7 ^ (8 * s)) *
          (4 ^ (3 * s - t)) ^ 4 := by
        rw [pow_add 2 s 4]; simp only [mul_pow, ← pow_mul]
        rw [show 3 * s * 4 = 12 * s by ring, show 2 * s * 4 = 8 * s by ring,
          show (s + t) * 4 = 4 * (s + t) by ring, show s * 4 = 4 * s by ring]; ring
    _ ≤ 2 ^ 40 * 4 ^ (4 * s) * (2 ^ (4 * s) * 3 ^ (11 * s) * 12 ^ (12 * s) * 7 ^ (8 * s)) *
          (4 ^ (3 * s - t)) ^ 4 := by
        have h216 : (2 : ℕ) ^ 16 ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) (by decide)
        have h3st' : (3 : ℕ) ^ (4 * (s + t)) ≤ 3 ^ (11 * s) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        gcongr
    _ = 2 ^ 40 * 4 ^ (4 * s) * (2 ^ 4 * 3 ^ 11 * 12 ^ 12 * 7 ^ 8) ^ s *
          (4 ^ (3 * s - t)) ^ 4 := by simp only [mul_pow, ← pow_mul]
    _ ≤ 2 ^ 40 * 4 ^ (4 * s) * (4 ^ 4 * 11 ^ 12 * 2 ^ 40) ^ s *
          (4 ^ (3 * s - t)) ^ 4 := by gcongr
    _ = (4 ^ (3 * s - t)) ^ 4 * 11 ^ (12 * s) * 2 ^ (40 * (s + 1)) * 4 ^ (8 * s) := by
        simp only [mul_pow, ← pow_mul]
        rw [show 40 * (s + 1) = 40 * s + 40 by ring, pow_add,
          show 8 * s = 4 * s + 4 * s by ring, pow_add]; ring
    _ ≤ (4 ^ (3 * s - t)) ^ 4 * 11 ^ (12 * s) * 2 ^ (40 * (4 * e)) * 4 ^ (8 * s) := by
        have h2e : (2 : ℕ) ^ (40 * (s + 1)) ≤ 2 ^ (40 * (4 * e)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 40 h4e)
        gcongr
    _ = (4 ^ (3 * s - t) * 11 ^ (3 * s) * (2 ^ 40) ^ e) ^ 4 * (4 ^ (2 * s)) ^ 4 := by
        simp only [mul_pow, ← pow_mul]
        rw [show 3 * s * 4 = 12 * s by ring, show 40 * e * 4 = 40 * (4 * e) by ring,
          show 2 * s * 4 = 8 * s by ring]

/-- Per-size failure-count bound `2 ^ (s + 4) * #(BadExp s) ≤ (12 * n)!` for `1 ≤ s ≤ n / 2 ^ 40`.
-/
private lemma card_badExp_bound {n s : ℕ} (hs1 : 1 ≤ s) (hsr : s ≤ n / 2 ^ 40) :
    2 ^ (s + 4) * #{π : Equiv.Perm (Fin (12 * n)) |
        ∃ S : Finset (Fin (4 * n)), #S = s ∧ 4 * #(S.biUnion (configRawH π)) < 7 * s} ≤
      (12 * n).factorial := by
  let t := (7 * s - 1) / 4
  let e := 2 * s - t
  let m := #{π : Equiv.Perm (Fin (12 * n)) |
    ∃ S : Finset (Fin (4 * n)), #S = s ∧ 4 * #(S.biUnion (configRawH π)) < 7 * s}
  have hcover : m ≤ (4 * n).choose s * n.choose t * (12 * t).descFactorial (3 * s) *
      (12 * n - 3 * s).factorial := card_badExp_cover_bound (by omega) (by omega)
  have hchoose_le : ∀ a k : ℕ, a.choose k * k.factorial ≤ a ^ k := fun a k => by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
  have hst2 : m * s ^ s * t ^ t * (11 * n) ^ (3 * s) ≤
      3 ^ (s + t) * (4 * n) ^ s * n ^ t * (12 * t) ^ (3 * s) * (12 * n).factorial := by
    calc m * s ^ s * t ^ t * (11 * n) ^ (3 * s)
        ≤ m * (3 ^ s * s.factorial) * (3 ^ t * t.factorial) * (11 * n) ^ (3 * s) := by
          gcongr
          · exact Nat.pow_self_le_three_pow_mul_factorial s
          · exact Nat.pow_self_le_three_pow_mul_factorial t
      _ ≤ 3 ^ (s + t) * (((4 * n).choose s * s.factorial) * (n.choose t * t.factorial) *
            (12 * t).descFactorial (3 * s) *
            ((11 * n) ^ (3 * s) * (12 * n - 3 * s).factorial)) := by
          rw [pow_add]
          have hmul := Nat.mul_le_mul_right
            (3 ^ s * 3 ^ t * s.factorial * t.factorial * (11 * n) ^ (3 * s)) hcover
          linarith
      _ ≤ 3 ^ (s + t) * ((4 * n) ^ s * n ^ t * (12 * t) ^ (3 * s) * (12 * n).factorial) := by
          gcongr
          · exact hchoose_le (4 * n) s
          · exact hchoose_le n t
          · exact Nat.descFactorial_le_pow _ _
          · exact eleven_pow_mul_factorial_le (by omega)
      _ = _ := by ring
  have hst3 : m * s ^ s * 11 ^ (3 * s) * n ^ e ≤
      3 ^ (s + t) * 4 ^ s * 12 ^ (3 * s) * t ^ (3 * s - t) * (12 * n).factorial := by
    have hpos : 0 < n ^ (s + t) * t ^ t :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by dsimp [t]; omega))
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have hn3 : n ^ (s + t) * n ^ e = n ^ (3 * s) := by rw [← pow_add]; congr 1; omega
    have ht3 : t ^ t * t ^ (3 * s - t) = t ^ (3 * s) := by rw [← pow_add]; congr 1; omega
    calc n ^ (s + t) * t ^ t * (m * s ^ s * 11 ^ (3 * s) * n ^ e)
        = m * s ^ s * t ^ t * (11 ^ (3 * s) * (n ^ (s + t) * n ^ e)) := by ring
      _ = m * s ^ s * t ^ t * (11 * n) ^ (3 * s) := by rw [hn3, mul_pow]
      _ ≤ _ := hst2
      _ = n ^ (s + t) * t ^ t * (3 ^ (s + t) * 4 ^ s * 12 ^ (3 * s) * t ^ (3 * s - t) *
            (12 * n).factorial) := by
          rw [mul_pow 4 n s, mul_pow 12 t (3 * s), pow_add n s t, ← ht3]; ring
  have hst4 : m * 4 ^ (3 * s - t) * 11 ^ (3 * s) * (2 ^ 40) ^ e ≤
      3 ^ (s + t) * 4 ^ s * 12 ^ (3 * s) * 7 ^ (3 * s - t) * (12 * n).factorial := by
    have hpos : 0 < s ^ s * s ^ e := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have h240 : (2 ^ 40) ^ e * s ^ e ≤ n ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) e
    have h4t_pow : 4 ^ (3 * s - t) * t ^ (3 * s - t) ≤ 7 ^ (3 * s - t) * (s ^ s * s ^ e) := by
      rw [← mul_pow, ← pow_add, show s + e = 3 * s - t by omega, ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    calc s ^ s * s ^ e * (m * 4 ^ (3 * s - t) * 11 ^ (3 * s) * (2 ^ 40) ^ e)
        = 4 ^ (3 * s - t) * (m * s ^ s * 11 ^ (3 * s) * ((2 ^ 40) ^ e * s ^ e)) := by ring
      _ ≤ 4 ^ (3 * s - t) * (m * s ^ s * 11 ^ (3 * s) * n ^ e) := by gcongr
      _ ≤ 4 ^ (3 * s - t) * (3 ^ (s + t) * 4 ^ s * 12 ^ (3 * s) * t ^ (3 * s - t) *
            (12 * n).factorial) := by gcongr
      _ = 3 ^ (s + t) * 4 ^ s * 12 ^ (3 * s) * (4 ^ (3 * s - t) * t ^ (3 * s - t)) *
            (12 * n).factorial := by ring
      _ ≤ 3 ^ (s + t) * 4 ^ s * 12 ^ (3 * s) * (7 ^ (3 * s - t) * (s ^ s * s ^ e)) *
            (12 * n).factorial := by gcongr
      _ = _ := by ring
  have hpos_den : 0 < 4 ^ (3 * s - t) * 11 ^ (3 * s) * (2 ^ 40) ^ e := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos_den
  calc 2 ^ (s + 4) * m * (4 ^ (3 * s - t) * 11 ^ (3 * s) * (2 ^ 40) ^ e)
      = 2 ^ (s + 4) * (m * 4 ^ (3 * s - t) * 11 ^ (3 * s) * (2 ^ 40) ^ e) := by ring
    _ ≤ 2 ^ (s + 4) * (3 ^ (s + t) * 4 ^ s * 12 ^ (3 * s) * 7 ^ (3 * s - t)) *
          (12 * n).factorial := by
        simpa [mul_assoc] using Nat.mul_le_mul_left (2 ^ (s + 4)) hst4
    _ ≤ 4 ^ (3 * s - t) * 11 ^ (3 * s) * (2 ^ 40) ^ e * (12 * n).factorial :=
        Nat.mul_le_mul_right _ (badExp_const_ineq (s := s) (t := t) hs1 (by omega) (by omega))
    _ = _ := by ring

/-- Pure-`ℕ` geometric-sum bound `∑ s ∈ Icc 1 t, 2 ^ (t - s) < 2 ^ t`. -/
private lemma sum_two_pow_sub_lt (t : ℕ) : ∑ s ∈ Icc 1 t, 2 ^ (t - s) < 2 ^ t := by
  induction t with
  | zero => simp
  | succ t iht =>
    rw [show Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) by ext x; simp; omega,
      sum_insert (by simp), Nat.sub_self, pow_zero]
    have hsh : ∑ s ∈ Icc 1 t, 2 ^ (t + 1 - s) = 2 * ∑ s ∈ Icc 1 t, 2 ^ (t - s) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun s hs => ?_
      have := (mem_Icc.1 hs).2
      rw [show t + 1 - s = (t - s) + 1 by omega, pow_succ, mul_comm]
    rw [hsh, pow_succ, mul_two]; omega

/-- Pure-`ℕ` configuration-model existence of a permutation `π : Equiv.Perm (Fin (12 * n))` with
at most `47` degenerate equations and `(n / 2 ^ 40, 7 / 4)` left expansion on all subsets of
`Fin (4 * n)`. -/
private lemma exists_good_config_perm {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    ∃ π : Equiv.Perm (Fin (12 * n)),
      #{e : Fin (4 * n) | #(configRawH π e) < 3} ≤ 47 ∧
      ∀ S : Finset (Fin (4 * n)), S.Nonempty → #S ≤ n / 2 ^ 40 →
        7 * #S ≤ 4 * #(S.biUnion (configRawH π)) := by
  classical
  let r := n / 2 ^ 40
  let BadDegen : Finset (Equiv.Perm (Fin (12 * n))) :=
    univ.filter fun π => 48 ≤ #{e : Fin (4 * n) | #(configRawH π e) < 3}
  let BadExp (s : ℕ) : Finset (Equiv.Perm (Fin (12 * n))) :=
    univ.filter fun π =>
      ∃ S : Finset (Fin (4 * n)), #S = s ∧ 4 * #(S.biUnion (configRawH π)) < 7 * s
  have hdegen_bound : 4 * #BadDegen < (12 * n).factorial := card_badDegen_bound hn
  have hexp_sum : 16 * #((Icc 1 r).biUnion BadExp) ≤ (12 * n).factorial := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos r)
    calc 2 ^ r * (16 * #((Icc 1 r).biUnion BadExp))
        ≤ 2 ^ r * (16 * ∑ s ∈ Icc 1 r, #(BadExp s)) := by gcongr; exact card_biUnion_le
      _ = ∑ s ∈ Icc 1 r, 2 ^ (r - s) * (2 ^ (s + 4) * #(BadExp s)) := by
          rw [← mul_assoc, Finset.mul_sum]
          refine sum_congr rfl fun s hs => ?_
          have := (mem_Icc.1 hs).2
          rw [show 2 ^ r * 16 = 2 ^ (r - s) * 2 ^ (s + 4) by
            rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_add]; congr 1; omega, mul_assoc]
      _ ≤ ∑ s ∈ Icc 1 r, 2 ^ (r - s) * (12 * n).factorial :=
          sum_le_sum fun s hs => Nat.mul_le_mul_left _
            (card_badExp_bound (mem_Icc.1 hs).1 (mem_Icc.1 hs).2)
      _ = (∑ s ∈ Icc 1 r, 2 ^ (r - s)) * (12 * n).factorial := by rw [← sum_mul]
      _ ≤ 2 ^ r * (12 * n).factorial := Nat.mul_le_mul_right _ (sum_two_pow_sub_lt r).le
  let BadAll := BadDegen ∪ (Icc 1 r).biUnion BadExp
  have hBadAll_lt : #BadAll < Fintype.card (Equiv.Perm (Fin (12 * n))) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    have hu : #BadAll ≤ #BadDegen + #((Icc 1 r).biUnion BadExp) := card_union_le _ _
    have hfac_pos : 0 < (12 * n).factorial := Nat.factorial_pos (12 * n)
    omega
  obtain ⟨π, hπ⟩ : (univ \ BadAll).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ BadAll), card_univ]; omega
  have hnot := (mem_sdiff.1 hπ).2
  simp only [BadAll, mem_union, mem_biUnion, not_or, not_exists, not_and] at hnot
  refine ⟨π, ?_, fun S hSne hSr => ?_⟩
  · have hnd := hnot.1; simp only [BadDegen, mem_filter, mem_univ, true_and, not_le] at hnd; omega
  · have hne_s := hnot.2 (#S) (mem_Icc.2 ⟨card_pos.2 hSne, hSr⟩)
    simp only [BadExp, mem_filter, mem_univ, true_and, not_exists, not_and, not_lt] at hne_s
    exact hne_s S rfl

/-- Each vertex in the configuration-model hypergraph `configRawH π` has degree at most `12` in
any injective sub-family of hyperedges. -/
private lemma card_config_degree_le {n m : ℕ} (π : Equiv.Perm (Fin (12 * n)))
    (emb : Fin m → Fin (4 * n)) (hemb_inj : Function.Injective emb) (j : Fin n) :
    #{i : Fin m | j ∈ configRawH π (emb i)} ≤ 12 := by
  let slotEdge : Fin (12 * n) → Fin (4 * n) := fun u =>
    ⟨(π.symm u).val / 3, Nat.div_lt_of_lt_mul (by have := (π.symm u).isLt; omega)⟩
  calc #{i : Fin m | j ∈ configRawH π (emb i)}
      = #((univ.filter fun i : Fin m => j ∈ configRawH π (emb i)).image emb) :=
        (card_image_of_injective _ hemb_inj).symm
    _ ≤ #((configBucket (n := n) j).image slotEdge) := by
        refine card_le_card fun e he => ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he
        obtain ⟨t, _, ht⟩ := mem_image.1 (mem_filter.1 hi).2
        refine mem_image.2 ⟨π (configSlot (emb i) t), mem_filter.2 ⟨mem_univ _, ht⟩, Fin.ext ?_⟩
        simp only [slotEdge, Equiv.symm_apply_apply, configSlot]
        omega
    _ ≤ #(configBucket (n := n) j) := card_image_le
    _ = 12 := card_configBucket j

/-- **Pure-`ℕ` existence of `12`-bounded-degree `(n / 2 ^ 40, 7 / 4)` expanders and `(1 / 10)`-far
unsatisfiable `3-LIN₂` / `(1 / 40)`-far exact `3-CNF`** (`n ≥ 2 ^ 41`). -/
theorem exists_boundedDegree_expander_unsat {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    ∃ (m : ℕ) (H : Fin m → Finset (Fin n)) (b : Fin m → Bool),
      3 * n ≤ m ∧ m ≤ 4 * n ∧
      IsSevenFourthsExpander H (n / 2 ^ 40) 12 ∧
      (∀ S : Finset (Fin m), #S ≤ n / 2 ^ 40 →
        #S ≤ 2 * #((S.biUnion H).filter fun j => #{e ∈ S | j ∈ H e} = 1)) ∧
      (∀ x : Fin n → Bool, m ≤ 10 * #{e : Fin m | b e ≠ parityOn (H e) x}) ∧
      (Logic.PL.xorCNF H b).length = 4 * m ∧
      (∀ c ∈ Logic.PL.xorCNF H b, c.length = 3) ∧
      (∀ j : Fin n, (Logic.PL.xorCNF H b).occurrences j ≤ 48) ∧
      ∀ x : Fin n → Bool,
        (Logic.PL.xorCNF H b).length ≤ 40 * (Logic.PL.xorCNF H b).countUnsat x := by
  classical
  obtain ⟨π, hdegen, hexp⟩ := exists_good_config_perm hn
  let good : Finset (Fin (4 * n)) := univ.filter fun e => #(configRawH π e) = 3
  have hgood_card : 3 * n ≤ #good ∧ #good ≤ 4 * n := by
    have hsplit : #good + #{e : Fin (4 * n) | #(configRawH π e) < 3} = 4 * n := by
      have hcard_le (e : Fin (4 * n)) : #(configRawH π e) ≤ 3 := card_image_le.trans (by simp)
      have hcomp : univ.filter (fun e : Fin (4 * n) => #(configRawH π e) < 3) =
          univ.filter (fun e : Fin (4 * n) => ¬ #(configRawH π e) = 3) := by
        ext e
        simp only [mem_filter, mem_univ, true_and]
        have := hcard_le e
        omega
      rw [hcomp, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
    omega
  let m := #good
  let equiv : Fin m ≃ good :=
    (Equiv.cast (congrArg Fin (Fintype.card_coe good).symm)).trans (Fintype.equivFin good).symm
  let emb : Fin m → Fin (4 * n) := fun i => (equiv i).val
  have hemb_inj : Function.Injective emb := fun i₁ i₂ h => equiv.injective (Subtype.ext h)
  let H : Fin m → Finset (Fin n) := fun i => configRawH π (emb i)
  have hH3 : ∀ i : Fin m, #(H i) = 3 := fun i => (mem_filter.1 (equiv i).property).2
  have hHdeg : ∀ j : Fin n, #{i : Fin m | j ∈ H i} ≤ 12 :=
    fun j => card_config_degree_le π emb hemb_inj j
  have hHexp : IsSevenFourthsExpander H (n / 2 ^ 40) 12 := by
    refine ⟨hH3, hHdeg, fun S hSne hSr => ?_⟩
    have himg_card : #(S.image emb) = #S := card_image_of_injective S hemb_inj
    have hbiU : (S.image emb).biUnion (configRawH π) = S.biUnion H := by
      ext j
      simp only [mem_biUnion, mem_image, H]
      exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, hj⟩ => ⟨i, hi, hj⟩,
        fun ⟨i, hi, hj⟩ => ⟨emb i, ⟨i, hi, rfl⟩, hj⟩⟩
    rw [← himg_card, ← hbiU]
    exact hexp (S.image emb) (hSne.image emb) (himg_card.symm ▸ hSr)
  have huniq : ∀ S : Finset (Fin m), #S ≤ n / 2 ^ 40 →
      #S ≤ 2 * #((S.biUnion H).filter fun j => #{e ∈ S | j ∈ H e} = 1) := by
    intro S hSr
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · have h1 := hHexp.2.2 S hSne hSr
      have h2 := two_mul_biUnion_le_add_uniqueNeighbors hH3 S
      omega
  obtain ⟨b, hb⟩ := exists_far_rhs (m := m) (by omega) hgood_card.1 H
  obtain ⟨hlen, hc3, hocc, hunsat⟩ := xorCNF_props hH3 hHdeg b
  refine ⟨m, H, b, hgood_card.1, hgood_card.2, hHexp, huniq, hb, hlen, hc3, hocc, fun x => ?_⟩
  have h1 := hb x
  have h2 := hunsat x
  omega

/-! ### 5. Unconditional `Ω(n)` adaptive two-sided lower-bound stages for `3-LIN₂` and `3-CNF` -/

private lemma far_shift {m n : ℕ} {H : Fin m → Finset (Fin n)} {b : Fin m → Bool}
    (hb : ∀ x : Fin n → Bool, m ≤ 10 * #{e : Fin m | b e ≠ parityOn (H e) x})
    (z x : Fin n → Bool) :
    m ≤ 10 * #{e : Fin m | (b e ^^ parityOn (H e) z) ≠ parityOn (H e) x} := by
  have heq : #{e : Fin m | (b e ^^ parityOn (H e) z) ≠ parityOn (H e) x} =
      #{e : Fin m | b e ≠ parityOn (H e) (x + z)} := by
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, parityOn_add]
    cases b e <;> cases parityOn (H e) x <;> cases parityOn (H e) z <;> decide
  rw [heq]
  exact hb (x + z)

private lemma orderedRing_two_thirds_contradiction {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {S : Type*} (supp : Finset S) (w : S → K)
    (ev₁ ev₂ : S → (Fin n → Bool) → Bool)
    (heq : ∀ s ∈ supp, #{z : Fin n → Bool | ev₁ s z = true} = #{z : Fin n → Bool | ev₂ s z = true})
    (hyes : ∀ z : Fin n → Bool, (2 : K) ≤ 3 * ∑ s ∈ supp, if ev₁ s z = true then w s else 0)
    (hno : ∀ z : Fin n → Bool, 3 * (∑ s ∈ supp, if ev₂ s z = true then w s else 0) ≤ 1) :
    False := by
  have hsum1 : (2 : K) * ((2 ^ n : ℕ) : K) ≤
      3 * ∑ z : Fin n → Bool, ∑ s ∈ supp, if ev₁ s z = true then w s else 0 := by
    rw [Finset.mul_sum]
    calc (2 : K) * ((2 ^ n : ℕ) : K) = ∑ _ : Fin n → Bool, (2 : K) := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun z _ => hyes z
  have hsum2 : (3 * ∑ z : Fin n → Bool, ∑ s ∈ supp, if ev₂ s z = true then w s else 0) ≤
      ((2 ^ n : ℕ) : K) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _ : Fin n → Bool, (1 : K) := sum_le_sum fun z _ => hno z
      _ = ((2 ^ n : ℕ) : K) := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, mul_one]
  have hsame : ∑ z : Fin n → Bool, (∑ s ∈ supp, if ev₁ s z = true then w s else 0) =
      ∑ z : Fin n → Bool, (∑ s ∈ supp, if ev₂ s z = true then w s else 0) := by
    rw [sum_comm, sum_comm (s := univ)]
    refine sum_congr rfl fun s hs => ?_
    simp only [sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero, heq s hs]
  rw [hsame] at hsum1
  have hle : (2 : K) * ((2 ^ n : ℕ) : K) ≤ (1 : K) * ((2 ^ n : ℕ) : K) := by
    simpa only [one_mul] using hsum1.trans hsum2
  have hpos : (0 : K) < ((2 ^ n : ℕ) : K) := Nat.cast_pos.2 (Nat.two_pow_pos n)
  have h21 : (2 : K) ≤ 1 := le_of_mul_le_mul_right hle hpos
  linarith

/-- Clause `i` of `xorCNF H c` for a `3`-uniform hypergraph `H` depends only on the single
equation right-hand side `c (i / 4)`. -/
private lemma xorCNF_getElem_eq_of_eq {m n : ℕ} {H : Fin m → Finset (Fin n)}
    (hH3 : ∀ e, #(H e) = 3) (c₁ c₂ : Fin m → Bool) {i : ℕ}
    (hi1 : i < (Logic.PL.xorCNF H c₁).length) (hi2 : i < (Logic.PL.xorCNF H c₂).length)
    (hi4 : i < 4 * m) (heq : c₁ ⟨i / 4, by omega⟩ = c₂ ⟨i / 4, by omega⟩) :
    (Logic.PL.xorCNF H c₁)[i] = (Logic.PL.xorCNF H c₂)[i] := by
  have hget (c : Fin m → Bool) (hi : i < (Logic.PL.xorCNF H c).length) :
      (Logic.PL.xorCNF H c)[i] =
        (Logic.PL.CNF.parityOnEq (H ⟨i / 4, by omega⟩) (c ⟨i / 4, by omega⟩))[i % 4]'(by
          rw [length_parityOnEq_three (hH3 _)]; exact Nat.mod_lt _ (by decide)) := by
    have hq : i / 4 < (List.finRange m).length := by simp; omega
    have hpref : (((List.finRange m).take (i / 4)).flatMap
        (fun e => Logic.PL.CNF.parityOnEq (H e) (c e))).length = 4 * (i / 4) := by
      rw [List.length_flatMap_of_forall_length_eq (k := 4)
        (fun e _ => length_parityOnEq_three (hH3 e) (c e)), List.length_take_of_le (by simp; omega)]
      ring
    have hidx : (((List.finRange m).take (i / 4)).flatMap
        (fun e => Logic.PL.CNF.parityOnEq (H e) (c e))).length + i % 4 = i := by omega
    have hg := List.getElem_flatMap_prefix_add (List.finRange m)
      (fun e => Logic.PL.CNF.parityOnEq (H e) (c e)) hq
      (j := i % 4) (by rw [length_parityOnEq_three (hH3 _)]; exact Nat.mod_lt _ (by decide))
    simp only [List.getElem_finRange, Fin.cast_mk] at hg
    simpa only [Logic.PL.xorCNF, hidx] using hg
  rw [hget c₁ hi1, hget c₂ hi2]
  simp only [heq]

/-- **Unconditional `Ω(n)` adaptive two-sided lower-bound stage for bounded-degree `3-LIN₂`
(`E3LIN₂`)** (intermediate step after [BogdanovObataTrevisan2002], unregistered pending
primary-source verification and the `3-Colorability` gadget reduction in `#13442`): polymorphic
over any strictly ordered commutative ring `K`. For every `n ≥ 2 ^ 41`, there exists a
`12`-bounded-degree `(n / 2 ^ 40, 7 / 4)` expander `H` with `3 * n ≤ m ≤ 4 * n` equations and a
`(1 / 10)`-far RHS `b` such that every weighted family of `DecisionTree (Fin m) Bool` testers of
depth `≤ d` achieving two-sided error `≤ 1 / 3` (`≥ 2 / 3` completeness, `≤ 1 / 3` soundness) on
`H` satisfies the sharp lower bound `n < 2 ^ 40 * d` (equivalently `n / 2 ^ 40 < d`). -/
theorem bot_threeLin_adaptive_lower {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    ∃ (m : ℕ) (H : Fin m → Finset (Fin n)) (b : Fin m → Bool),
      3 * n ≤ m ∧ m ≤ 4 * n ∧
      IsSevenFourthsExpander H (n / 2 ^ 40) 12 ∧
      (∀ x : Fin n → Bool, m ≤ 10 * #{e : Fin m | b e ≠ parityOn (H e) x}) ∧
      ∀ (d : ℕ) {S : Type*} (supp : Finset S) (w : S → K) (t : S → DecisionTree (Fin m) Bool),
        (∀ s ∈ supp, (t s).depth ≤ d) →
        (∀ c : Fin m → Bool, (∃ x, ∀ e, parityOn (H e) x = c e) →
          (2 : K) ≤ 3 * ∑ s ∈ supp, if (t s).eval c = true then w s else 0) →
        (∀ c : Fin m → Bool, (∀ x, m ≤ 10 * #{e : Fin m | c e ≠ parityOn (H e) x}) →
          3 * (∑ s ∈ supp, if (t s).eval c = true then w s else 0) ≤ 1) →
        n < 2 ^ 40 * d := by
  obtain ⟨m, H, b, hm_lo, hm_hi, hH, _, hb, _, _, _, _⟩ :=
    exists_boundedDegree_expander_unsat hn
  refine ⟨m, H, b, hm_lo, hm_hi, hH, hb, fun d S supp w t hd hcomp hsound => ?_⟩
  by_contra hge
  push Not at hge
  have hdr : d ≤ n / 2 ^ 40 :=
    (Nat.le_div_iff_mul_le (by positivity)).2 (by rw [mul_comm]; exact hge)
  have hhalf := isStrictHalfExpander_of_sevenFourths hH
  exact orderedRing_two_thirds_contradiction supp w
    (fun s z => (t s).eval (fun e => parityOn (H e) z))
    (fun s z => (t s).eval (fun e => b e ^^ parityOn (H e) z))
    (fun s hs =>
      (decisionTree_gauge_indistinguishable hhalf b (t s) ((hd s hs).trans hdr)).symm)
    (fun z => hcomp _ ⟨z, fun _ => rfl⟩)
    (fun z => hsound _ (far_shift hb z))

/-- **Unconditional `Ω(n)` adaptive two-sided lower-bound stage for bounded-degree exact `3-CNF`**
(intermediate step after [BogdanovObataTrevisan2002], unregistered pending primary-source
verification and the `3-Colorability` gadget reduction in `#13442`): polymorphic over any strictly
ordered commutative ring `K`. For every `n ≥ 2 ^ 41`, there exists an explicit `48`-bounded-degree
exact `3-CNF` formula `φ_far : Logic.PL.CNF (Fin n)` with
**`12 * n ≤ φ_far.length ∧ φ_far.length ≤ 16 * n`** (ensuring `φ_far` is non-empty and YES/NO
classes are strictly disjoint) that is `(1 / 40)`-far from satisfiable, such that no weighted
family of `(PFunctor.monomial (Fin φ_far.length) (Fin 3 → Logic.PL.Literal (Fin n))).FreeM Bool`
testers making at most `d_q ≤ n / 2 ^ 40` adaptive clause queries distinguishes satisfiable
`3-CNF` formulas of the same clause count from `(1 / 40)`-far ones with two-sided error
`≤ 1 / 3`. -/
theorem bot_threeCNF_adaptive_lower {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (hn : 2 ^ 41 ≤ n) :
    ∃ (φ_far : Logic.PL.CNF (Fin n)),
      12 * n ≤ φ_far.length ∧ φ_far.length ≤ 16 * n ∧
      (∀ c ∈ φ_far, c.length = 3) ∧ (∀ j : Fin n, φ_far.occurrences j ≤ 48) ∧
      (∀ x : Fin n → Bool, φ_far.length ≤ 40 * φ_far.countUnsat x) ∧
      ∀ (d_q : ℕ), d_q ≤ n / 2 ^ 40 →
      ∀ {S : Type*} (supp : Finset S) (w : S → K)
        (t : S → (PFunctor.monomial (Fin φ_far.length)
          (Fin 3 → Logic.PL.Literal (Fin n))).FreeM Bool),
        (∀ s ∈ supp, ∀ O, (t s).countQueries O ≤ d_q) →
        ¬ ((∀ (ψ : Logic.PL.CNF (Fin n)) (hψlen : ψ.length = φ_far.length), ψ.Satisfiable →
              ∀ (hψ3 : ∀ c ∈ ψ, c.length = 3), (∀ j, ψ.occurrences j ≤ 48) →
              (2 : K) ≤ 3 * ∑ s ∈ supp, if (t s).eval (fun (i : Fin φ_far.length) (j : Fin 3) =>
                (ψ[i.val]'(i.isLt.trans_eq hψlen.symm))[j.val]'(j.isLt.trans_eq
                  (hψ3 (ψ[i.val]'(i.isLt.trans_eq hψlen.symm))
                    (List.getElem_mem (i.isLt.trans_eq hψlen.symm))).symm))
                = true then w s else 0) ∧
            (∀ (ψ : Logic.PL.CNF (Fin n)) (hψlen : ψ.length = φ_far.length)
              (hψ3 : ∀ c ∈ ψ, c.length = 3), (∀ j, ψ.occurrences j ≤ 48) →
              (∀ x, ψ.length ≤ 40 * ψ.countUnsat x) →
              3 * (∑ s ∈ supp, if (t s).eval (fun (i : Fin φ_far.length) (j : Fin 3) =>
                (ψ[i.val]'(i.isLt.trans_eq hψlen.symm))[j.val]'(j.isLt.trans_eq
                  (hψ3 (ψ[i.val]'(i.isLt.trans_eq hψlen.symm))
                    (List.getElem_mem (i.isLt.trans_eq hψlen.symm))).symm))
                = true then w s else 0) ≤ 1)) := by
  classical
  obtain ⟨m, H, b, hm_lo, hm_hi, hH, _, hb, hlen, hc3, hocc, hunsat⟩ :=
    exists_boundedDegree_expander_unsat hn
  refine ⟨Logic.PL.xorCNF H b, by omega, by omega, hc3, hocc, hunsat,
    fun d_q hdq S supp w t hd ⟨hcomp, hsound⟩ => ?_⟩
  have hhalf := isStrictHalfExpander_of_sevenFourths hH
  let oracle (c : Fin m → Bool) :
      Fin (Logic.PL.xorCNF H b).length → Fin 3 → Logic.PL.Literal (Fin n) :=
    fun i j =>
      let ψ := Logic.PL.xorCNF H c
      have hψlen : ψ.length = (Logic.PL.xorCNF H b).length := by
        rw [(xorCNF_props hH.1 hH.2.1 c).1, hlen]
      have hψ3 : ∀ cl ∈ ψ, cl.length = 3 := (xorCNF_props hH.1 hH.2.1 c).2.1
      (ψ[i.val]'(i.isLt.trans_eq hψlen.symm))[j.val]'(j.isLt.trans_eq
        (hψ3 (ψ[i.val]'(i.isLt.trans_eq hψlen.symm))
          (List.getElem_mem (i.isLt.trans_eq hψlen.symm))).symm)
  have horacle_local (i : Fin (Logic.PL.xorCNF H b).length) (c₁ c₂ : Fin m → Bool)
      (heq : c₁ ⟨i.val / 4, by have := i.isLt.trans_eq hlen; omega⟩ =
        c₂ ⟨i.val / 4, by have := i.isLt.trans_eq hlen; omega⟩) :
      oracle c₁ i = oracle c₂ i := by
    funext j
    dsimp only [oracle]
    have hi4 : i.val < 4 * m := i.isLt.trans_eq hlen
    have hclause_eq := xorCNF_getElem_eq_of_eq hH.1 c₁ c₂
      (hi4.trans_eq (xorCNF_props hH.1 hH.2.1 c₁).1.symm)
      (hi4.trans_eq (xorCNF_props hH.1 hH.2.1 c₂).1.symm) hi4 heq
    have hget : ∀ {l₁ l₂ : Logic.PL.Clause (Fin n)} (_ : l₁ = l₂) (k : ℕ) (hk₁ : k < l₁.length)
        (hk₂ : k < l₂.length), l₁[k] = l₂[k] := by
      rintro _ _ rfl _ _ _
      rfl
    exact hget hclause_eq j.val _ _
  have hind (s : S) (hs : s ∈ supp) :
      #{z : Fin n → Bool | (t s).eval (oracle (fun e => parityOn (H e) z)) = true} =
      #{z : Fin n → Bool | (t s).eval (oracle (fun e => b e ^^ parityOn (H e) z)) = true} := by
    have haux := freeM_gauge_indistinguishable_aux hhalf b (w := 1)
      (fun i : Fin (Logic.PL.xorCNF H b).length =>
        {⟨i.val / 4, by have := i.isLt.trans_eq hlen; omega⟩})
      (fun _ => by simp only [card_singleton, le_refl])
      (fun i c => oracle c i)
      (fun i c₁ c₂ h12 => horacle_local i c₁ c₂ (h12 _ (mem_singleton_self _)))
      (t s) d_q ∅ (fun _ => false)
      (by simp only [card_empty, zero_add, one_mul]; exact hdq)
      (fun _ _ => hd s hs _) (fun _ _ => hd s hs _)
    simpa only [notMem_empty, false_implies, implies_true, true_and] using haux.symm
  exact orderedRing_two_thirds_contradiction supp w
    (fun s z => (t s).eval (oracle (fun e => parityOn (H e) z)))
    (fun s z => (t s).eval (oracle (fun e => b e ^^ parityOn (H e) z)))
    hind
    (fun z => by
      let c := fun e => parityOn (H e) z
      obtain ⟨hlenc, hc3c, hoccc, _⟩ := xorCNF_props hH.1 hH.2.1 c
      have hsat : (Logic.PL.xorCNF H c).Satisfiable := by
        refine ⟨z, ?_⟩
        rw [Logic.PL.xorCNF, Logic.PL.CNF.eval_flatMap_eq_true_iff]
        intro e _
        exact (Logic.PL.CNF.eval_parityOnEq_eq_true_iff (H e) (c e) z).2 rfl
      exact hcomp (Logic.PL.xorCNF H c) (hlenc.trans hlen.symm) hsat hc3c hoccc)
    (fun z => by
      let c := fun e => b e ^^ parityOn (H e) z
      obtain ⟨hlenc, hc3c, hoccc, hunsatc⟩ := xorCNF_props hH.1 hH.2.1 c
      have hfar_c (x : Fin n → Bool) :
          (Logic.PL.xorCNF H c).length ≤ 40 * (Logic.PL.xorCNF H c).countUnsat x := by
        have h1 : m ≤ 10 * #{e : Fin m | c e ≠ parityOn (H e) x} := far_shift hb z x
        have h2 := hunsatc x
        rw [hlenc]
        omega
      exact hsound (Logic.PL.xorCNF H c) (hlenc.trans hlen.symm) hc3c hoccc hfar_c)

end Cslib.PropertyTesting.BoundedDegree
