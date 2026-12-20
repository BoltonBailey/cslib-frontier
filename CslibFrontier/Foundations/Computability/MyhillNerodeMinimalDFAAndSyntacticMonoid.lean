/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Finset.Prod

import CslibFrontier.Foundations.Order.FiniteFixedPoint
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Iterate

/-!
# Computable Moore–Myhill–Nerode Minimal DFAs and Syntactic Monoids

This module extends Mathlib's universe-polymorphic `DFA` and `Language`
(`Mathlib.Computability.DFA`, `Mathlib.Computability.MyhillNerode`) with a strictly zero-`Real`,
zero-`Complex`, zero-`noncomputable` formalization of E. F. Moore's (1956) tabulated
partition-refinement DFA minimization algorithm, the J. Myhill (1957) and A. Nerode (1958) unique
minimal automaton and finite-index right-congruence characterization, and computable right-action
syntactic transformation monoids.

## Cross-references and design

* Built directly on `Mathlib.Computability.DFA` (`DFA`, `Compl (DFA α Q)`, `DFA.union`, `DFA.inter`)
  and `Mathlib.Computability.MyhillNerode` (`Language.IsRegular`, `Language.leftQuotient`,
  `Language.toDFA`), connecting computable minimization directly to `Language.toDFA` and
  `Language.IsRegular` without duplicating automaton types or Boolean closure combinators.
* Complements `Cslib.Computability.Languages.MyhillNerode` and
  `Cslib.Computability.Languages.SyntacticMonoid` (which are restricted to `Type 0`, use
  noncomputable quotients `Language.NerodeQuotient` / `Language.SyntacticMonoid`, and transitively
  import `Real`), as well as `CslibFrontier.Logics.SecondOrder.WordMSO.Schutzenberger` and
  `CslibFrontier.Computability.Circuit.Boolean.BarringtonAperiodic`.
* Every public construction (`DFA.finsetClosure`, `DFA.reachFinset`, `DFA.distFinset`,
  `DFA.nerodeClass`, `DFA.MinState`, `DFA.minimize`, `DFA.transFinset`, `DFA.TransMonoid`,
  `DFA.wordToTrans`, and all `Fintype`, `DecidableEq`, `DecidablePred`, and `Monoid` instances) is
  `@[expose]` and completely computable (`0 noncomputable`): reachability, Moore distinguishability
  tabulation on `Finset (Q × Q)`, and transition-map generation share a single early-terminating
  fixed-point closure (`DFA.finsetClosure`), Nerode classes are represented as finite subsets of
  reachable states, and transitions are computed canonically via `Finset.biUnion` without choosing
  state representatives.

## Main definitions

* `DFA.IsReachable`, `DFA.IsReduced`: reachability of all states from `D.start` and distinctness of
  residual languages `D.acceptsFrom q`.
* `DFA.Iso`, `DFA.Iso.refl`, `DFA.Iso.symm`, `DFA.Iso.trans`: isomorphisms of DFAs over a common
  alphabet.
* `DFA.finsetClosure`, `DFA.reachFinset`, `DFA.distFinset`, `DFA.nerodeClass`: shared
  early-terminating fixed-point closure, reachable-state set, tabulated Moore distinguishability
  relation on `Q × Q`, and reachable Nerode equivalence classes.
* `DFA.MinState`, `DFA.instFintypeMinState`, `DFA.instDecidableEqMinState`, `DFA.minimize`,
  `DFA.instDecidableMemAcceptMinimize`: representative-free computable Moore minimization of a
  finite DFA with decidable acceptance ([Hopcroft2006, Section 4.4]).
* `DFA.transFinset`, `DFA.TransMonoid`, `DFA.instFintypeTransMonoid`,
  `DFA.instDecidableEqTransMonoid`, `DFA.instMonoidTransMonoid`, `DFA.wordToTrans`: computable
  finite right-action transition monoid of a DFA with word-order multiplication and its surjective
  word-evaluation map ([Holcombe1982, Section 5.3]).

## Main results

* `DFA.Iso.map_evalFrom`, `DFA.Iso.accepts_eq`: evaluation intertwining and language preservation
  for DFA isomorphisms.
* `DFA.finsetClosure_eq_iterate`, `DFA.mem_finsetClosure_step_iff`, `DFA.mem_reachFinset_iff`,
  `DFA.mem_distFinset_iff`, `DFA.mem_nerodeClass_iff`: correctness of the early-terminating
  fixed-point closures and Moore's `< |Q|`-round partition-refinement distinguishability table.
* `Cslib.ForMathlib.DFA.exists_mem_accepts_iff_reachFinset`,
  `Cslib.ForMathlib.DFA.instDecidableExistsMemAccepts`: reachability characterization and
  computable decidability of DFA language nonemptiness.
* `Cslib.ForMathlib.DFA.ReachesFrom`, `Cslib.ForMathlib.DFA.instDecidableReachesFrom`,
  `Cslib.ForMathlib.DFA.evalFrom_inter`: decidable reachability from an arbitrary state, and
  evaluation of product automata.
* `DFA.accepts_minimize`, `DFA.isReachable_minimize`, `DFA.isReduced_minimize`,
  `DFA.one_le_card_minState`, `DFA.card_minState_le`: language preservation, reachability,
  reducedness, and state-count bounds for `D.minimize` ([Hopcroft2006, Section 4.4]).
* `DFA.existsUnique_iso_of_accepts_eq`, `DFA.card_le_of_isReachable_isReduced`: unique canonical
  isomorphism (`∃!`) between any two reachable reduced DFAs recognizing the same language (over
  arbitrary possibly infinite state types) and universal state-count minimality.
* `Language.isReachable_toDFA`, `Language.isReduced_toDFA`, `DFA.existsUnique_iso_toDFA`,
  `Language.isRegular_iff_exists_fin_rightCongruence`: minimality of Mathlib's `Language.toDFA`,
  canonical unique isomorphism to `L.toDFA`, and the two-way finite-index right-congruence
  characterization of `Language.IsRegular` over arbitrary (possibly infinite) alphabets.
* `DFA.mem_transFinset_iff`, `DFA.wordToTrans_append`, `DFA.wordToTrans_surjective`,
  `DFA.card_transMonoid_le`, `DFA.wordToTrans_eq_iff_syntactic`,
  `DFA.existsUnique_transMonoid_mulEquiv`: word-order homomorphism, surjectivity, `|Q| ^ |Q|`
  cardinality bound, exact two-sided Myhill syntactic congruence on reachable reduced DFAs, and
  unique canonical `MulEquiv` invariance across minimal DFAs for the same language
  ([Holcombe1982, Section 5.3]).

## References

* E. F. Moore (1956), *Gedanken-experiments on sequential machines*, in C. E. Shannon and
  J. McCarthy (eds.), *Automata Studies*, Annals of Mathematics Studies, No. 34, Princeton
  University Press, pp. 129–153.
* J. Myhill (1957), *Finite automata and the representation of events*, WADC (also cited as WADD)
  Technical Report 57-624, pp. 112–137.
* A. Nerode (1958), *Linear automaton transformations*, *Proc. Amer. Math. Soc.* 9(4):541–544.
* [Hopcroft2006, Section 4.4] J. E. Hopcroft, R. Motwani, and J. D. Ullman, *Introduction to
  Automata Theory, Languages, and Computation* (3rd ed., 2006), Section 4.4 (Equivalence and
  Minimization of Automata).
* [Holcombe1982, Section 5.3] W. M. L. Holcombe, *Algebraic Automata Theory* (1982), Section 5.3
  (Syntactic Monoids).
-/

public section

assert_not_exists Real
assert_not_exists Complex

universe u v w x

namespace DFA

/-! ### 1. Reachability, reducedness, complement preservation, and DFA isomorphisms -/

/-- Every state of `D` is reachable from `D.start` by some finite input word. -/
@[expose] def IsReachable {α : Type u} {Q : Type v} (D : DFA α Q) : Prop :=
  ∀ q : Q, ∃ w : List α, D.eval w = q

/-- No two distinct states of `D` recognize the same residual language `D.acceptsFrom`. -/
@[expose] def IsReduced {α : Type u} {Q : Type v} (D : DFA α Q) : Prop :=
  ∀ q₁ q₂ : Q, D.acceptsFrom q₁ = D.acceptsFrom q₂ → q₁ = q₂

/-- Complementing a DFA preserves reachability identically. -/
@[simp] theorem isReachable_compl_iff {α : Type u} {Q : Type v} (D : DFA α Q) :
    Dᶜ.IsReachable ↔ D.IsReachable :=
  Iff.rfl

/-- Complementing a DFA preserves reducedness identically. -/
@[simp] theorem isReduced_compl_iff {α : Type u} {Q : Type v} (D : DFA α Q) :
    Dᶜ.IsReduced ↔ D.IsReduced := by
  constructor
  · intro hRed q₁ q₂ hEq
    apply hRed q₁ q₂
    rw [acceptsFrom_compl, acceptsFrom_compl, hEq]
  · intro hRed q₁ q₂ hEq
    apply hRed q₁ q₂
    rw [acceptsFrom_compl, acceptsFrom_compl] at hEq
    exact compl_injective hEq

/-- Isomorphism between two DFAs over a common alphabet `α`. -/
@[ext] structure Iso {α : Type u} {Q₁ : Type v} {Q₂ : Type w}
    (D₁ : DFA α Q₁) (D₂ : DFA α Q₂) where
  /-- Underlying state bijection. -/
  toEquiv : Q₁ ≃ Q₂
  /-- Preservation of the initial state. -/
  map_start : toEquiv D₁.start = D₂.start
  /-- Intertwining of single-letter transitions. -/
  map_step : ∀ (q : Q₁) (a : α), toEquiv (D₁.step q a) = D₂.step (toEquiv q) a
  /-- Preservation of accepting states. -/
  map_accept : ∀ q : Q₁, toEquiv q ∈ D₂.accept ↔ q ∈ D₁.accept

/-- Identity DFA isomorphism on `D`. -/
@[expose] def Iso.refl {α : Type u} {Q : Type v} (D : DFA α Q) : Iso D D where
  toEquiv := Equiv.refl Q
  map_start := rfl
  map_step _ _ := rfl
  map_accept _ := Iff.rfl

/-- Inverse of a DFA isomorphism. -/
@[expose] def Iso.symm {α : Type u} {Q₁ : Type v} {Q₂ : Type w}
    {D₁ : DFA α Q₁} {D₂ : DFA α Q₂} (e : Iso D₁ D₂) : Iso D₂ D₁ where
  toEquiv := e.toEquiv.symm
  map_start := by rw [← e.map_start, Equiv.symm_apply_apply]
  map_step q₂ a := by
    apply e.toEquiv.injective
    rw [Equiv.apply_symm_apply, e.map_step, Equiv.apply_symm_apply]
  map_accept q₂ := by
    simpa only [Equiv.apply_symm_apply] using (e.map_accept (e.toEquiv.symm q₂)).symm

/-- Composition of two DFA isomorphisms. -/
@[expose] def Iso.trans {α : Type u} {Q₁ : Type v} {Q₂ : Type w} {Q₃ : Type x}
    {D₁ : DFA α Q₁} {D₂ : DFA α Q₂} {D₃ : DFA α Q₃}
    (e₁ : Iso D₁ D₂) (e₂ : Iso D₂ D₃) : Iso D₁ D₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_start := by
    simp only [Equiv.trans_apply, e₁.map_start, e₂.map_start]
  map_step q a := by
    simp only [Equiv.trans_apply, e₁.map_step, e₂.map_step]
  map_accept q := by
    simp only [Equiv.trans_apply, e₂.map_accept, e₁.map_accept]

/-- A DFA isomorphism intertwines word evaluation from every state. -/
theorem Iso.map_evalFrom {α : Type u} {Q₁ : Type v} {Q₂ : Type w}
    {D₁ : DFA α Q₁} {D₂ : DFA α Q₂} (e : Iso D₁ D₂) (q : Q₁) (w : List α) :
    e.toEquiv (D₁.evalFrom q w) = D₂.evalFrom (e.toEquiv q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a ws ih =>
    rw [evalFrom_cons, evalFrom_cons, ih (D₁.step q a), e.map_step q a]

/-- Isomorphic DFAs accept the exact same language. -/
theorem Iso.accepts_eq {α : Type u} {Q₁ : Type v} {Q₂ : Type w}
    {D₁ : DFA α Q₁} {D₂ : DFA α Q₂} (e : Iso D₁ D₂) :
    D₁.accepts = D₂.accepts := by
  ext w
  rw [mem_accepts, mem_accepts, eval, eval, ← e.map_accept, e.map_evalFrom, e.map_start]

/-! ### 2. Shared early-terminating fixed-point closure and Moore partition refinement -/

/-- Applies a `Finset` expansion `f` for at most `n` rounds, terminating immediately once a fixed
point `f S = S` is reached. -/
@[expose] def finsetClosure {β : Type v} [DecidableEq β] (f : Finset β → Finset β) :
    ℕ → Finset β → Finset β
  | 0, S => S
  | n + 1, S =>
    let S' := f S
    if S' = S then S else finsetClosure f n S'

/-- Early-terminating fixed-point closure agrees extensionally with `n`-fold iteration `f^[n]`. -/
theorem finsetClosure_eq_iterate {β : Type v} [DecidableEq β]
    (f : Finset β → Finset β) (n : ℕ) (S : Finset β) :
    finsetClosure f n S = f^[n] S := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    simp only [finsetClosure]
    split_ifs with hfix
    · exact (Function.iterate_fixed hfix (n + 1)).symm
    · rw [ih (f S), ← Function.iterate_succ_apply]

/-- An element lies in the step-expansion `finsetClosure` from `{x₀}` with cardinality bound `n`
iff it is reached from `x₀` by folding `step` along some finite word `w : List α`. -/
theorem mem_finsetClosure_step_iff {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq β] (step : β → α → β) (x₀ : β) (n : ℕ)
    (hcard : ∀ S : Finset β, (∀ y ∈ S, ∃ w : List α, w.foldl step x₀ = y) → S.card ≤ n)
    (y : β) :
    y ∈ finsetClosure (fun S => S ∪ S.biUnion (fun x => Finset.univ.image (step x))) n {x₀} ↔
      ∃ w : List α, w.foldl step x₀ = y := by
  let stepFn : Finset β → Finset β :=
    fun S => S ∪ S.biUnion (fun x => Finset.univ.image (step x))
  have hExt : ∀ S, S ⊆ stepFn S := fun _ => Finset.subset_union_left
  have hEq : finsetClosure stepFn n {x₀} = stepFn^[n] {x₀} :=
    finsetClosure_eq_iterate stepFn n {x₀}
  have hSound : ∀ k z, z ∈ stepFn^[k] {x₀} → ∃ w : List α, w.foldl step x₀ = z := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hz
      exact ⟨[], hz.symm⟩
    | succ k ih =>
      intro z hz
      rw [Function.iterate_succ_apply'] at hz
      simp only [stepFn, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and] at hz
      rcases hz with hz | ⟨x, hx, a, rfl⟩
      · exact ih z hz
      · obtain ⟨w, rfl⟩ := ih x hx
        exact ⟨w ++ [a], by rw [List.foldl_append, List.foldl_cons, List.foldl_nil]⟩
  constructor
  · intro hy
    rw [hEq] at hy
    exact hSound n y hy
  · rintro ⟨w, rfl⟩
    have hFix : stepFn (finsetClosure stepFn n {x₀}) = finsetClosure stepFn n {x₀} := by
      rw [hEq]
      exact Finset.iterate_fixed_of_card_le hExt (hcard _ (hSound _))
    induction w using List.reverseRecOn with
    | nil =>
      rw [List.foldl_nil, hEq]
      exact Function.id_le_iterate_of_id_le hExt n {x₀} (Finset.mem_singleton_self x₀)
    | append_singleton u a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hFix]
      simp only [stepFn, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨u.foldl step x₀, ih, a, rfl⟩

/-- Computable finite set of states reachable from `D.start`, computed by early-terminating
fixed-point closure. -/
@[expose] def reachFinset {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) : Finset Q :=
  finsetClosure
    (fun S => S ∪ S.biUnion (fun q => Finset.univ.image (D.step q)))
    (Fintype.card Q) {D.start}

/-- A state lies in `D.reachFinset` iff it is reachable from `D.start` by some finite word. -/
theorem mem_reachFinset_iff {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) (q : Q) :
    q ∈ D.reachFinset ↔ ∃ w : List α, D.eval w = q :=
  mem_finsetClosure_step_iff D.step D.start (Fintype.card Q)
    (fun S _ => Finset.card_le_univ S) q

end DFA

namespace Cslib.ForMathlib.DFA

/-- A finite DFA accepts a word iff an accepting state is reachable. -/
theorem exists_mem_accepts_iff_reachFinset {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) :
    (∃ w, w ∈ D.accepts) ↔ ∃ q ∈ D.reachFinset, q ∈ D.accept := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨D.eval w, (D.mem_reachFinset_iff _).mpr ⟨w, rfl⟩, hw⟩
  · rintro ⟨q, hq, hacc⟩
    obtain ⟨w, rfl⟩ := (D.mem_reachFinset_iff q).mp hq
    exact ⟨w, hacc⟩

/-- Decide DFA language nonemptiness by testing the reachable states for acceptance. -/
instance instDecidableExistsMemAccepts {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] : Decidable (∃ w, w ∈ D.accepts) :=
  decidable_of_iff _ (exists_mem_accepts_iff_reachFinset D).symm

/-- Some word leads the automaton from `p` to a state satisfying `P`. -/
@[expose] def ReachesFrom {α : Type u} {Q : Type v} (D : DFA α Q) (p : Q) (P : Q → Prop) : Prop :=
  ∃ w : List α, P (D.evalFrom p w)

/-- Decide reachability by using `p` as the start state and `P` as the accepting set. -/
instance instDecidableReachesFrom {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) (p : Q) (P : Q → Prop)
    [DecidablePred P] : Decidable (ReachesFrom D p P) :=
  instDecidableExistsMemAccepts (DFA.mk D.step p {s | P s})

/-- The product automaton evaluates both automata on the same input word. -/
@[simp] theorem evalFrom_inter {α : Type u} {Q R : Type v} (D : DFA α Q) (E : DFA α R)
    (p : Q) (q : R) (w : List α) :
    (D.inter E).evalFrom (p, q) w = (D.evalFrom p w, E.evalFrom q w) := by
  induction w generalizing p q with
  | nil => rfl
  | cons a w ih => simp only [DFA.evalFrom_cons, DFA.inter_step, ih]

end Cslib.ForMathlib.DFA

namespace DFA

/-- Computable tabulated Moore distinguishability relation on `Q × Q`: pairs of states separated by
some suffix word, computed by early-terminating fixed-point partition refinement
([Hopcroft2006, Section 4.4]). -/
@[expose] def distFinset {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] : Finset (Q × Q) :=
  finsetClosure
    (fun S => S ∪ ((Finset.univ : Finset Q) ×ˢ (Finset.univ : Finset Q)).filter fun pq =>
      ∃ a : α, (D.step pq.fst a, D.step pq.snd a) ∈ S)
    (Fintype.card Q)
    (((Finset.univ : Finset Q) ×ˢ (Finset.univ : Finset Q)).filter fun pq =>
      decide (pq.fst ∈ D.accept) != decide (pq.snd ∈ D.accept))

private def distInit {α : Type u} {Q : Type v}
    [Fintype Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] : Finset (Q × Q) :=
  ((Finset.univ : Finset Q) ×ˢ (Finset.univ : Finset Q)).filter fun pq =>
    decide (pq.fst ∈ D.accept) != decide (pq.snd ∈ D.accept)

private def distStep {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    (S : Finset (Q × Q)) : Finset (Q × Q) :=
  S ∪ ((Finset.univ : Finset Q) ×ˢ (Finset.univ : Finset Q)).filter fun pq =>
    ∃ a : α, (D.step pq.fst a, D.step pq.snd a) ∈ S

private theorem mem_distStep_iter_iff {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] (k : ℕ) (p q : Q) :
    (p, q) ∈ (distStep D)^[k] (distInit D) ↔
      ∃ w : List α, w.length ≤ k ∧ ¬ (D.evalFrom p w ∈ D.accept ↔ D.evalFrom q w ∈ D.accept) := by
  induction k generalizing p q with
  | zero =>
    simp only [Function.iterate_zero_apply, distInit, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_self, true_and, bne_iff_ne, ne_eq, decide_eq_decide, Nat.le_zero,
      List.length_eq_zero_iff]
    constructor
    · intro hne
      exact ⟨[], rfl, hne⟩
    · rintro ⟨w, rfl, hne⟩
      exact hne
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [distStep, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_self, true_and]
    constructor
    · rintro (h | ⟨a, ha⟩)
      · obtain ⟨w, hwlen, hne⟩ := (ih p q).mp h
        exact ⟨w, Nat.le_succ_of_le hwlen, hne⟩
      · obtain ⟨w, hwlen, hne⟩ := (ih (D.step p a) (D.step q a)).mp ha
        exact ⟨a :: w, Nat.succ_le_succ hwlen, hne⟩
    · rintro ⟨w, hwlen, hne⟩
      cases w with
      | nil =>
        left
        exact (ih p q).mpr ⟨[], Nat.zero_le k, hne⟩
      | cons a ws =>
        right
        exact ⟨a, (ih (D.step p a) (D.step q a)).mpr ⟨ws, Nat.le_of_succ_le_succ hwlen, hne⟩⟩

private theorem distStep_iter_fixed {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] :
    distStep D ((distStep D)^[Fintype.card Q] (distInit D)) =
      (distStep D)^[Fintype.card Q] (distInit D) := by
  let S : ℕ → Finset (Q × Q) := fun k => (distStep D)^[k] (distInit D)
  let cls : ℕ → Q → Finset Q := fun k q => Finset.univ.filter fun r => (q, r) ∉ S k
  let part : ℕ → Finset (Finset Q) := fun k => Finset.univ.image (cls k)
  have hS_sub : ∀ k, S k ⊆ S (k + 1) := fun k => by
    simp only [S, Function.iterate_succ_apply']
    exact Finset.subset_union_left
  have hcls_self : ∀ k q, q ∈ cls k q := by
    intro k q
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hmem
    obtain ⟨w, _, hne⟩ := (mem_distStep_iter_iff D k q q).mp hmem
    exact hne Iff.rfl
  have hcls_eq_iff : ∀ k p q, cls k p = cls k q ↔ (p, q) ∉ S k := by
    intro k p q
    constructor
    · intro hEq
      have hq : q ∈ cls k p := hEq ▸ hcls_self k q
      exact (Finset.mem_filter.mp hq).right
    · intro hnot
      have hAgree : ∀ w : List α, w.length ≤ k →
          (D.evalFrom p w ∈ D.accept ↔ D.evalFrom q w ∈ D.accept) := by
        intro w hw
        by_contra hne
        exact hnot ((mem_distStep_iter_iff D k p q).mpr ⟨w, hw, hne⟩)
      ext r
      simp only [cls, S, Finset.mem_filter, Finset.mem_univ, true_and, mem_distStep_iter_iff]
      constructor
      · intro hpr ⟨w, hw, hne⟩
        exact hpr ⟨w, hw, by rwa [hAgree w hw]⟩
      · intro hqr ⟨w, hw, hne⟩
        exact hqr ⟨w, hw, by rwa [← hAgree w hw]⟩
  have hcoarsen : ∀ k q, (cls (k + 1) q).biUnion (cls k) = cls k q := by
    intro k q
    ext r
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨s, hs, hr⟩
      have hnot1 : (q, s) ∉ S (k + 1) := (Finset.mem_filter.mp hs).right
      have hnot0 : (q, s) ∉ S k := fun h => hnot1 (hS_sub k h)
      rw [← (hcls_eq_iff k q s).mpr hnot0] at hr
      exact hr
    · intro hr
      exact ⟨q, hcls_self (k + 1) q, hr⟩
  have hpart_lt : ∀ k, S (k + 1) ≠ S k → (part k).card < (part (k + 1)).card := by
    intro k hne
    have hssub : S k ⊂ S (k + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub k, hne.symm⟩
    obtain ⟨pq, hpq1, hpq0⟩ := Finset.exists_of_ssubset hssub
    let f : Finset Q → Finset Q := fun C => C.biUnion (cls k)
    have hEqImg : (part (k + 1)).image f = part k := by
      ext C
      simp only [part, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
        exact ⟨q, (hcoarsen k q).symm⟩
      · rintro ⟨q, rfl⟩
        exact ⟨cls (k + 1) q, ⟨q, rfl⟩, hcoarsen k q⟩
    have hSub : part k ⊆ ((part (k + 1)).erase (cls (k + 1) pq.snd)).image f := by
      rw [← hEqImg]
      intro C hC
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
      by_cases hBq : B = cls (k + 1) pq.snd
      · subst hBq
        refine Finset.mem_image.mpr ⟨cls (k + 1) pq.fst, ?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          intro hEq
          exact ((hcls_eq_iff (k + 1) pq.fst pq.snd).mp hEq) hpq1
        · simp only [f, hcoarsen]
          exact (hcls_eq_iff k pq.fst pq.snd).mpr hpq0
      · exact Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hBq, hB⟩)
    have hmem : cls (k + 1) pq.snd ∈ part (k + 1) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h1 : (part k).card ≤ ((part (k + 1)).erase (cls (k + 1) pq.snd)).card :=
      (Finset.card_le_card hSub).trans Finset.card_image_le
    have h2 : ((part (k + 1)).erase (cls (k + 1) pq.snd)).card < (part (k + 1)).card :=
      Finset.card_erase_lt_of_mem hmem
    exact Nat.lt_of_le_of_lt h1 h2
  by_contra hne
  have hne' : S (Fintype.card Q + 1) ≠ S (Fintype.card Q) := by
    simpa only [S, Function.iterate_succ_apply'] using hne
  have hstep : ∀ k ≤ Fintype.card Q, S (k + 1) ≠ S k := by
    intro k hk hfix
    have hfix' : distStep D (S k) = S k := by
      simpa only [S, Function.iterate_succ_apply'] using hfix
    have h1 : S (Fintype.card Q) = S k := by
      have hsub : Fintype.card Q = (Fintype.card Q - k) + k := by omega
      simp only [S]
      rw [hsub, Function.iterate_add_apply, Function.iterate_fixed hfix']
    exact hne (by rw [show (distStep D)^[Fintype.card Q] (distInit D) = S (Fintype.card Q) from rfl,
      h1, hfix'])
  have hgrow : ∀ k ≤ Fintype.card Q, k + 1 ≤ (part k).card := by
    intro k hk
    induction k with
    | zero =>
      exact Finset.one_le_card.mpr
        ⟨cls 0 D.start, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    | succ k ih =>
      have hlt := hpart_lt k (hstep k (by omega))
      have hih := ih (by omega)
      omega
  have hge := hgrow (Fintype.card Q) (le_refl _)
  have hle : (part (Fintype.card Q)).card ≤ Fintype.card Q := Finset.card_image_le
  omega

/-- Moore's distinguishability theorem: `(p, q) ∈ D.distFinset` iff states `p` and `q` recognize
different residual languages ([Hopcroft2006, Section 4.4]). -/
theorem mem_distFinset_iff {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] (p q : Q) :
    (p, q) ∈ D.distFinset ↔ D.acceptsFrom p ≠ D.acceptsFrom q := by
  have hEq : D.distFinset = (distStep D)^[Fintype.card Q] (distInit D) :=
    finsetClosure_eq_iterate (distStep D) (Fintype.card Q) (distInit D)
  rw [hEq]
  constructor
  · intro hmem hAcc
    obtain ⟨w, _, hne⟩ := (mem_distStep_iter_iff D (Fintype.card Q) p q).mp hmem
    have hw : w ∈ D.acceptsFrom p ↔ w ∈ D.acceptsFrom q := by rw [hAcc]
    exact hne hw
  · intro hne
    have hex : ∃ w : List α, ¬ (D.evalFrom p w ∈ D.accept ↔ D.evalFrom q w ∈ D.accept) := by
      by_contra hall
      apply hne
      ext w
      by_contra hiff
      exact hall ⟨w, hiff⟩
    obtain ⟨w, hw⟩ := hex
    have hmem : (p, q) ∈ (distStep D)^[w.length + Fintype.card Q] (distInit D) :=
      (mem_distStep_iter_iff D (w.length + Fintype.card Q) p q).mpr ⟨w, Nat.le_add_right _ _, hw⟩
    rw [Function.iterate_add_apply, Function.iterate_fixed (distStep_iter_fixed D)] at hmem
    exact hmem

/-- Computable Nerode equivalence class of state `q` restricted to the reachable states of `D`. -/
@[expose] def nerodeClass {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] (q : Q) : Finset Q :=
  D.reachFinset.filter fun r => (q, r) ∉ D.distFinset

/-- A state `r` belongs to `D.nerodeClass q` iff `r` is reachable and has the same residual
language as `q`. -/
theorem mem_nerodeClass_iff {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] (q r : Q) :
    r ∈ D.nerodeClass q ↔ r ∈ D.reachFinset ∧ D.acceptsFrom q = D.acceptsFrom r := by
  simp only [nerodeClass, Finset.mem_filter, mem_distFinset_iff, not_not]

private theorem nerodeClass_eq_of_acceptsFrom_eq {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] {p q : Q} (hEq : D.acceptsFrom p = D.acceptsFrom q) :
    D.nerodeClass p = D.nerodeClass q := by
  ext r
  simp only [mem_nerodeClass_iff, hEq]

private theorem biUnion_nerodeClass_step {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] {q₀ : Q} (hq₀ : q₀ ∈ D.reachFinset) (a : α) :
    (D.nerodeClass q₀).biUnion (fun q => D.nerodeClass (D.step q a)) =
      D.nerodeClass (D.step q₀ a) := by
  ext r
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hr⟩
    have hEq : D.acceptsFrom q₀ = D.acceptsFrom q := ((D.mem_nerodeClass_iff q₀ q).mp hq).right
    have hStep : D.acceptsFrom (D.step q₀ a) = D.acceptsFrom (D.step q a) := by
      ext w
      have hw : a :: w ∈ D.acceptsFrom q₀ ↔ a :: w ∈ D.acceptsFrom q := by rw [hEq]
      exact hw
    rw [← nerodeClass_eq_of_acceptsFrom_eq D hStep] at hr
    exact hr
  · intro hr
    exact ⟨q₀, (D.mem_nerodeClass_iff q₀ q₀).mpr ⟨hq₀, rfl⟩, hr⟩

/-! ### 3. Representative-free computable Moore minimization & Myhill–Nerode uniqueness -/

/-- Computable state type of the Moore-minimized DFA `D.minimize`: Nerode equivalence classes on
reachable states represented directly as finite subsets of `Q`. -/
@[expose] def MinState {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] : Type v :=
  {C : Finset Q // C ∈ D.reachFinset.image D.nerodeClass}

/-- Computable `Fintype` instance on `D.MinState`. -/
instance instFintypeMinState {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] : Fintype D.MinState :=
  show Fintype {C : Finset Q // C ∈ _} from Finset.fintypeCoeSort _

/-- Computable `DecidableEq` instance on `D.MinState`. -/
instance instDecidableEqMinState {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] : DecidableEq D.MinState :=
  show DecidableEq {C : Finset Q // C ∈ _} from inferInstance

/-- Representative-free computable Moore minimization of a finite DFA `D`
([Hopcroft2006, Section 4.4]). -/
@[expose] def minimize {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] : DFA α D.MinState where
  step C a :=
    ⟨C.val.biUnion (fun q => D.nerodeClass (D.step q a)), by
      rcases Finset.mem_image.mp C.property with ⟨q₀, hq₀, hC⟩
      have hbi : C.val.biUnion (fun q => D.nerodeClass (D.step q a)) =
          D.nerodeClass (D.step q₀ a) := by
        rw [← hC]
        ext r
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨q, hq, hr⟩
          have hEq : D.acceptsFrom q₀ = D.acceptsFrom q :=
            ((D.mem_nerodeClass_iff q₀ q).mp hq).right
          have hStep : D.acceptsFrom (D.step q₀ a) = D.acceptsFrom (D.step q a) := by
            ext w
            have hw : a :: w ∈ D.acceptsFrom q₀ ↔ a :: w ∈ D.acceptsFrom q := by rw [hEq]
            exact hw
          rw [D.mem_nerodeClass_iff] at hr ⊢
          exact ⟨hr.left, hStep.trans hr.right⟩
        · intro hr
          exact ⟨q₀, (D.mem_nerodeClass_iff q₀ q₀).mpr ⟨hq₀, rfl⟩, hr⟩
      rw [hbi]
      obtain ⟨w, rfl⟩ := (D.mem_reachFinset_iff q₀).mp hq₀
      exact Finset.mem_image_of_mem _
        ((D.mem_reachFinset_iff _).mpr ⟨w ++ [a], eval_append_singleton D w a⟩)⟩
  start :=
    ⟨D.nerodeClass D.start,
      Finset.mem_image_of_mem _ ((D.mem_reachFinset_iff D.start).mpr ⟨[], rfl⟩)⟩
  accept := {C | ∃ q ∈ C.val, q ∈ D.accept}

/-- Computable acceptance decidability for the minimized DFA `D.minimize`. -/
instance instDecidableMemAcceptMinimize {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] : DecidablePred (· ∈ D.minimize.accept) :=
  fun _ => Finset.decidableExistsAndFinset

private def toMinState {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] (q : Q) (hq : q ∈ D.reachFinset) : D.MinState :=
  ⟨D.nerodeClass q, Finset.mem_image_of_mem _ hq⟩

private theorem evalFrom_mem_reachFinset {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) {q : Q}
    (hq : q ∈ D.reachFinset) (w : List α) :
    D.evalFrom q w ∈ D.reachFinset := by
  obtain ⟨u, rfl⟩ := (D.mem_reachFinset_iff q).mp hq
  exact (D.mem_reachFinset_iff _).mpr ⟨u ++ w, evalFrom_of_append D D.start u w⟩

private theorem minimize_evalFrom_toMinState {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] (q : Q) (hq : q ∈ D.reachFinset) (w : List α) :
    D.minimize.evalFrom (toMinState D q hq) w =
      toMinState D (D.evalFrom q w) (evalFrom_mem_reachFinset D hq w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a ws ih =>
    have hstep : D.minimize.step (toMinState D q hq) a =
        toMinState D (D.step q a) (evalFrom_mem_reachFinset D hq [a]) := by
      apply Subtype.ext
      exact biUnion_nerodeClass_step D hq a
    rw [evalFrom_cons, hstep]
    exact ih (D.step q a) (evalFrom_mem_reachFinset D hq [a])

private theorem mem_accept_minimize_toMinState {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] (q : Q) (hq : q ∈ D.reachFinset) :
    toMinState D q hq ∈ D.minimize.accept ↔ q ∈ D.accept := by
  change (∃ r ∈ D.nerodeClass q, r ∈ D.accept) ↔ q ∈ D.accept
  constructor
  · rintro ⟨r, hr, hrAcc⟩
    have hEq := ((D.mem_nerodeClass_iff q r).mp hr).right
    have hNil : [] ∈ D.acceptsFrom q ↔ [] ∈ D.acceptsFrom r := by rw [hEq]
    exact hNil.mpr hrAcc
  · intro hqAcc
    exact ⟨q, (D.mem_nerodeClass_iff q q).mpr ⟨hq, rfl⟩, hqAcc⟩

/-- Moore minimization preserves the recognized language ([Hopcroft2006, Section 4.4]). -/
@[simp] theorem accepts_minimize {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] :
    D.minimize.accepts = D.accepts := by
  ext w
  have hstart : D.start ∈ D.reachFinset := (D.mem_reachFinset_iff D.start).mpr ⟨[], rfl⟩
  change D.minimize.evalFrom (toMinState D D.start hstart) w ∈ D.minimize.accept ↔
    D.evalFrom D.start w ∈ D.accept
  rw [minimize_evalFrom_toMinState]
  exact mem_accept_minimize_toMinState D _ _

/-- Every state of `D.minimize` is reachable from its initial state. -/
theorem isReachable_minimize {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] :
    D.minimize.IsReachable := by
  intro C
  rcases Finset.mem_image.mp C.property with ⟨q, hq, hC⟩
  obtain ⟨w, hw⟩ := (D.mem_reachFinset_iff q).mp hq
  have hstart : D.start ∈ D.reachFinset := (D.mem_reachFinset_iff D.start).mpr ⟨[], rfl⟩
  refine ⟨w, ?_⟩
  change D.minimize.evalFrom (toMinState D D.start hstart) w = C
  rw [minimize_evalFrom_toMinState]
  apply Subtype.ext
  change D.nerodeClass (D.eval w) = C.val
  rw [hw]
  exact hC

/-- Distinct states of `D.minimize` have distinct residual languages. -/
theorem isReduced_minimize {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] :
    D.minimize.IsReduced := by
  intro C₁ C₂ hEq
  rcases Finset.mem_image.mp C₁.property with ⟨q₁, hq₁, hC₁⟩
  rcases Finset.mem_image.mp C₂.property with ⟨q₂, hq₂, hC₂⟩
  have hC₁_eq : C₁ = toMinState D q₁ hq₁ := Subtype.ext hC₁.symm
  have hC₂_eq : C₂ = toMinState D q₂ hq₂ := Subtype.ext hC₂.symm
  have hAcc : D.acceptsFrom q₁ = D.acceptsFrom q₂ := by
    ext w
    have hw : w ∈ D.minimize.acceptsFrom C₁ ↔ w ∈ D.minimize.acceptsFrom C₂ := by rw [hEq]
    rw [hC₁_eq, hC₂_eq, mem_acceptsFrom, mem_acceptsFrom,
      minimize_evalFrom_toMinState, minimize_evalFrom_toMinState,
      mem_accept_minimize_toMinState, mem_accept_minimize_toMinState] at hw
    exact hw
  apply Subtype.ext
  rw [← hC₁, ← hC₂]
  exact nerodeClass_eq_of_acceptsFrom_eq D hAcc

/-- The minimized DFA has at least one state. -/
theorem one_le_card_minState {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] :
    1 ≤ Fintype.card D.MinState := by
  rw [show Fintype.card D.MinState = (D.reachFinset.image D.nerodeClass).card from
    Fintype.card_coe _]
  exact Finset.one_le_card.mpr
    ⟨D.nerodeClass D.start,
      Finset.mem_image_of_mem _ ((D.mem_reachFinset_iff D.start).mpr ⟨[], rfl⟩)⟩

/-- Minimization never increases the number of states. -/
theorem card_minState_le {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] :
    Fintype.card D.MinState ≤ Fintype.card Q := by
  rw [show Fintype.card D.MinState = (D.reachFinset.image D.nerodeClass).card from
    Fintype.card_coe _]
  exact Finset.card_image_le.trans (Finset.card_le_univ D.reachFinset)

private theorem eval_eq_of_accepts_eq {α : Type u} {Q₁ : Type v} {Q₂ : Type w}
    (D₁ : DFA α Q₁) (D₂ : DFA α Q₂)
    (hRed₂ : D₂.IsReduced) (hAcc : D₁.accepts = D₂.accepts)
    {u v : List α} (huv : D₁.eval u = D₁.eval v) :
    D₂.eval u = D₂.eval v := by
  apply hRed₂
  rw [← Language.leftQuotient_accepts_apply, ← Language.leftQuotient_accepts_apply, ← hAcc,
    Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply, huv]

/-- Myhill–Nerode canonical uniqueness: any two reachable reduced DFAs over arbitrary (possibly
infinite) state types that accept the same language admit a unique DFA isomorphism
([Hopcroft2006, Section 4.4]). -/
theorem existsUnique_iso_of_accepts_eq {α : Type u} {Q₁ : Type v} {Q₂ : Type w}
    (D₁ : DFA α Q₁) (D₂ : DFA α Q₂)
    (hR₁ : D₁.IsReachable) (hRed₁ : D₁.IsReduced)
    (hR₂ : D₂.IsReachable) (hRed₂ : D₂.IsReduced)
    (hAcc : D₁.accepts = D₂.accepts) :
    ∃! _e : Iso D₁ D₂, True := by
  let f : Q₁ → Q₂ := fun q₁ => D₂.eval (Classical.choose (hR₁ q₁))
  let g : Q₂ → Q₁ := fun q₂ => D₁.eval (Classical.choose (hR₂ q₂))
  have hf_eval : ∀ w : List α, f (D₁.eval w) = D₂.eval w :=
    fun w => eval_eq_of_accepts_eq D₁ D₂ hRed₂ hAcc (Classical.choose_spec (hR₁ (D₁.eval w)))
  have hg_eval : ∀ w : List α, g (D₂.eval w) = D₁.eval w :=
    fun w => eval_eq_of_accepts_eq D₂ D₁ hRed₁ hAcc.symm (Classical.choose_spec (hR₂ (D₂.eval w)))
  let iso : Iso D₁ D₂ :=
    { toEquiv :=
        { toFun := f
          invFun := g
          left_inv := fun q₁ => by
            obtain ⟨w, rfl⟩ := hR₁ q₁
            rw [hf_eval, hg_eval]
          right_inv := fun q₂ => by
            obtain ⟨w, rfl⟩ := hR₂ q₂
            rw [hg_eval, hf_eval] }
      map_start := hf_eval []
      map_step := fun q₁ a => by
        obtain ⟨w, rfl⟩ := hR₁ q₁
        change f (D₁.step (D₁.eval w) a) = D₂.step (f (D₁.eval w)) a
        rw [← eval_append_singleton, hf_eval (w ++ [a]), hf_eval w, eval_append_singleton]
      map_accept := fun q₁ => by
        obtain ⟨w, rfl⟩ := hR₁ q₁
        change f (D₁.eval w) ∈ D₂.accept ↔ D₁.eval w ∈ D₁.accept
        rw [hf_eval w, ← mem_accepts, ← mem_accepts, hAcc] }
  refine ⟨iso, trivial, ?_⟩
  intro e _
  ext q₁
  obtain ⟨w, rfl⟩ := hR₁ q₁
  rw [eval, e.map_evalFrom, e.map_start, iso.map_evalFrom, iso.map_start]

/-- Universal state-count minimality: a reachable reduced DFA has at most as many states as any
finite DFA recognizing the same language (over an arbitrary alphabet `α`). -/
theorem card_le_of_isReachable_isReduced {α : Type u} {Q₁ : Type v} {Q₂ : Type w}
    [Fintype Q₁] [Fintype Q₂] (D₁ : DFA α Q₁) (D₂ : DFA α Q₂)
    (hR₁ : D₁.IsReachable) (hRed₁ : D₁.IsReduced) (hAcc : D₁.accepts = D₂.accepts) :
    Fintype.card Q₁ ≤ Fintype.card Q₂ := by
  let φ : Q₁ → Q₂ := fun q₁ => D₂.eval (Classical.choose (hR₁ q₁))
  have hInj : Function.Injective φ := by
    intro q₁ q₁' hφ
    rw [← Classical.choose_spec (hR₁ q₁), ← Classical.choose_spec (hR₁ q₁')]
    exact eval_eq_of_accepts_eq D₂ D₁ hRed₁ hAcc.symm hφ
  exact Fintype.card_le_of_injective φ hInj

/-! ### 4. Computable right-action syntactic transition monoid -/

/-- Computable finite set of state-transition functions `q ↦ D.evalFrom q w` induced by finite
words `w : List α`, obtained by early-terminating fixed-point closure. -/
@[expose] def transFinset {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) : Finset (Q → Q) :=
  finsetClosure
    (fun S => S ∪ S.biUnion (fun f => Finset.univ.image (fun a q => D.step (f q) a)))
    (Fintype.card Q ^ Fintype.card Q) {id}

/-- A state map `f : Q → Q` belongs to `D.transFinset` iff it equals `q ↦ D.evalFrom q w` for some
input word `w`. -/
theorem mem_transFinset_iff {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) (f : Q → Q) :
    f ∈ D.transFinset ↔ ∃ w : List α, (fun q => D.evalFrom q w) = f := by
  have hfold : ∀ w : List α,
      w.foldl (fun (g : Q → Q) (a : α) (q : Q) => D.step (g q) a) id =
        fun q => D.evalFrom q w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton u a ih =>
      funext q
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, evalFrom_append_singleton]
  simpa only [transFinset, hfold] using
    mem_finsetClosure_step_iff (fun (g : Q → Q) (a : α) (q : Q) => D.step (g q) a) id
      (Fintype.card Q ^ Fintype.card Q)
      (fun S _ => (Finset.card_le_univ S).trans_eq Fintype.card_fun) f

/-- Computable right-action transition monoid of a finite DFA `D`: state maps
`q ↦ D.evalFrom q w` composed in word order ([Holcombe1982, Section 5.3]). -/
@[expose] def TransMonoid {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) : Type v :=
  {f : Q → Q // f ∈ D.transFinset}

/-- Computable `Fintype` instance on `D.TransMonoid`. -/
instance instFintypeTransMonoid {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) : Fintype D.TransMonoid :=
  show Fintype {f : Q → Q // f ∈ _} from Finset.fintypeCoeSort _

/-- Computable `DecidableEq` instance on `D.TransMonoid`. -/
instance instDecidableEqTransMonoid {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) : DecidableEq D.TransMonoid :=
  show DecidableEq {f : Q → Q // f ∈ _} from inferInstance

/-- Computable `Monoid` instance on `D.TransMonoid` with word-order multiplication
`(f * g).val q = g.val (f.val q)`. -/
instance instMonoidTransMonoid {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) : Monoid D.TransMonoid where
  one := ⟨id, (D.mem_transFinset_iff id).mpr ⟨[], rfl⟩⟩
  mul f g :=
    ⟨fun q => g.val (f.val q), by
      obtain ⟨u, hu⟩ := (D.mem_transFinset_iff f.val).mp f.property
      obtain ⟨v, hv⟩ := (D.mem_transFinset_iff g.val).mp g.property
      rw [D.mem_transFinset_iff]
      refine ⟨u ++ v, ?_⟩
      funext q
      have hfq : D.evalFrom q u = f.val q := congrFun hu q
      have hgv : D.evalFrom (f.val q) v = g.val (f.val q) := congrFun hv (f.val q)
      rw [evalFrom_of_append, hfq, hgv]⟩
  one_mul _ := Subtype.ext rfl
  mul_one _ := Subtype.ext rfl
  mul_assoc _ _ _ := Subtype.ext rfl

/-- Computable surjective transition map sending each word `w : List α` to its state map in
`D.TransMonoid`. -/
@[expose] def wordToTrans {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) (w : List α) : D.TransMonoid :=
  ⟨fun q => D.evalFrom q w, (D.mem_transFinset_iff _).mpr ⟨w, rfl⟩⟩

/-- State action of `D.wordToTrans w`. -/
@[simp] theorem wordToTrans_val {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) (w : List α) (q : Q) :
    (D.wordToTrans w).val q = D.evalFrom q w :=
  rfl

/-- Underlying state map of the identity element `1 : D.TransMonoid`. -/
@[simp] theorem transMonoid_one_val {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) :
    (1 : D.TransMonoid).val = id :=
  rfl

/-- Word-order composition law for multiplication in `D.TransMonoid`. -/
@[simp] theorem transMonoid_mul_val {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) (f g : D.TransMonoid) (q : Q) :
    (f * g).val q = g.val (f.val q) :=
  rfl

/-- Evaluating `D` from `D.start` agrees with acting by `D.wordToTrans w` on `D.start`. -/
theorem evalFrom_start_eq_wordToTrans {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) (w : List α) :
    D.evalFrom D.start w = (D.wordToTrans w).val D.start :=
  rfl

/-- Recognition of `D.accepts` through the transition monoid `D.TransMonoid`. -/
theorem mem_accepts_iff_wordToTrans {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) (w : List α) :
    w ∈ D.accepts ↔ (D.wordToTrans w).val D.start ∈ D.accept :=
  Iff.rfl

/-- The empty word maps to `1 : D.TransMonoid`. -/
@[simp] theorem wordToTrans_nil {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) :
    D.wordToTrans [] = 1 :=
  Subtype.ext rfl

/-- `D.wordToTrans` sends word concatenation to multiplication in `D.TransMonoid`. -/
@[simp] theorem wordToTrans_append {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) (u v : List α) :
    D.wordToTrans (u ++ v) = D.wordToTrans u * D.wordToTrans v := by
  apply Subtype.ext
  funext q
  exact evalFrom_of_append D q u v

/-- Every element of `D.TransMonoid` is realized by some finite input word. -/
theorem wordToTrans_surjective {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) :
    Function.Surjective D.wordToTrans := by
  intro f
  obtain ⟨w, hw⟩ := (D.mem_transFinset_iff f.val).mp f.property
  exact ⟨w, Subtype.ext hw⟩

/-- The transition monoid has size at most `|Q| ^ |Q|`. -/
theorem card_transMonoid_le {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q) :
    Fintype.card D.TransMonoid ≤ Fintype.card Q ^ Fintype.card Q := by
  rw [show Fintype.card D.TransMonoid = D.transFinset.card from Fintype.card_coe _,
    ← Fintype.card_fun]
  exact Finset.card_le_univ D.transFinset

/-- On a reachable reduced DFA, `D.wordToTrans` induces the exact two-sided Myhill syntactic
congruence of `D.accepts` ([Holcombe1982, Section 5.3]). -/
theorem wordToTrans_eq_iff_syntactic {α : Type u} {Q : Type v}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    (hReach : D.IsReachable) (hRed : D.IsReduced) (u v : List α) :
    D.wordToTrans u = D.wordToTrans v ↔
      ∀ x y : List α, x ++ u ++ y ∈ D.accepts ↔ x ++ v ++ y ∈ D.accepts := by
  constructor
  · intro huv x y
    have hfun : (fun q => D.evalFrom q u) = fun q => D.evalFrom q v := congrArg Subtype.val huv
    simp only [mem_accepts, eval, evalFrom_of_append]
    rw [congrFun hfun (D.evalFrom D.start x)]
  · intro hSyn
    apply Subtype.ext
    funext q
    obtain ⟨x, rfl⟩ := hReach q
    apply hRed
    ext y
    have hxy := hSyn x y
    simp only [mem_accepts, eval, evalFrom_of_append] at hxy
    exact hxy

private theorem conj_mem_transFinset {α : Type u} {Q₁ : Type v} {Q₂ : Type w}
    [Fintype α] [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    {D₁ : DFA α Q₁} {D₂ : DFA α Q₂} (iso : Iso D₁ D₂) (f : D₁.TransMonoid) :
    (fun q₂ => iso.toEquiv (f.val (iso.toEquiv.symm q₂))) ∈ D₂.transFinset := by
  obtain ⟨w, hw⟩ := (D₁.mem_transFinset_iff f.val).mp f.property
  rw [D₂.mem_transFinset_iff]
  refine ⟨w, ?_⟩
  funext q₂
  rw [← congrFun hw (iso.toEquiv.symm q₂), iso.map_evalFrom, iso.toEquiv.apply_symm_apply]

/-- Canonical syntactic monoid invariance: any two reachable reduced DFAs recognizing the same
language admit a unique monoid isomorphism `D₁.TransMonoid ≃* D₂.TransMonoid` commuting with
`wordToTrans` ([Holcombe1982, Section 5.3]). -/
theorem existsUnique_transMonoid_mulEquiv {α : Type u} {Q₁ : Type v} {Q₂ : Type w}
    [Fintype α] [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (D₁ : DFA α Q₁) (D₂ : DFA α Q₂)
    (hR₁ : D₁.IsReachable) (hRed₁ : D₁.IsReduced)
    (hR₂ : D₂.IsReachable) (hRed₂ : D₂.IsReduced)
    (hAcc : D₁.accepts = D₂.accepts) :
    ∃! e : D₁.TransMonoid ≃* D₂.TransMonoid,
      ∀ w : List α, e (D₁.wordToTrans w) = D₂.wordToTrans w := by
  obtain ⟨iso, _, _⟩ := existsUnique_iso_of_accepts_eq D₁ D₂ hR₁ hRed₁ hR₂ hRed₂ hAcc
  let e : D₁.TransMonoid ≃* D₂.TransMonoid :=
    { toFun := fun f =>
        ⟨fun q₂ => iso.toEquiv (f.val (iso.toEquiv.symm q₂)), conj_mem_transFinset iso f⟩
      invFun := fun g =>
        ⟨fun q₁ => iso.toEquiv.symm (g.val (iso.toEquiv q₁)), conj_mem_transFinset iso.symm g⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext q₁
        simp only [Equiv.symm_apply_apply]
      right_inv := fun g => by
        apply Subtype.ext
        funext q₂
        simp only [Equiv.apply_symm_apply]
      map_mul' := fun f g => by
        apply Subtype.ext
        funext q₂
        change iso.toEquiv (g.val (f.val (iso.toEquiv.symm q₂))) =
          iso.toEquiv (g.val (iso.toEquiv.symm (iso.toEquiv (f.val (iso.toEquiv.symm q₂)))))
        rw [iso.toEquiv.symm_apply_apply] }
  have he_comm : ∀ w : List α, e (D₁.wordToTrans w) = D₂.wordToTrans w := by
    intro w
    apply Subtype.ext
    funext q₂
    change iso.toEquiv (D₁.evalFrom (iso.toEquiv.symm q₂) w) = D₂.evalFrom q₂ w
    rw [iso.map_evalFrom, iso.toEquiv.apply_symm_apply]
  refine ⟨e, he_comm, ?_⟩
  intro e' he'
  ext f
  obtain ⟨w, rfl⟩ := D₁.wordToTrans_surjective f
  rw [he' w, he_comm w]

end DFA

/-! ### 5. Bridge to Mathlib's `Language.toDFA` and `Language.IsRegular` -/

namespace Language

private theorem evalFrom_toDFA {α : Type u} (L : Language α)
    (s : Set.range L.leftQuotient) (w : List α) :
    (L.toDFA.evalFrom s w).val = s.val.leftQuotient w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    rw [DFA.evalFrom_append_singleton, step_toDFA, ih, leftQuotient_append]

/-- Every state of Mathlib's left-quotient automaton `L.toDFA` is reachable. -/
theorem isReachable_toDFA {α : Type u} (L : Language α) : L.toDFA.IsReachable := by
  intro s
  obtain ⟨w, hw⟩ := s.property
  refine ⟨w, Subtype.ext ?_⟩
  rw [DFA.eval, evalFrom_toDFA, start_toDFA, hw]

/-- Mathlib's left-quotient automaton `L.toDFA` is reduced. -/
theorem isReduced_toDFA {α : Type u} (L : Language α) : L.toDFA.IsReduced := by
  intro s₁ s₂ hEq
  apply Subtype.ext
  ext w
  have hw : w ∈ L.toDFA.acceptsFrom s₁ ↔ w ∈ L.toDFA.acceptsFrom s₂ := by rw [hEq]
  simp only [DFA.mem_acceptsFrom, mem_accept_toDFA, evalFrom_toDFA, mem_leftQuotient,
    List.append_nil] at hw
  exact hw

/-- Myhill–Nerode finite-index right-congruence characterization of `Language.IsRegular` over an
arbitrary (possibly infinite) alphabet `α` ([Hopcroft2006, Section 4.4]). -/
theorem isRegular_iff_exists_fin_rightCongruence {α : Type u} (L : Language α) :
    L.IsRegular ↔
      ∃ (n : ℕ) (cls : List α → Fin n),
        ∀ u v : List α, cls u = cls v ↔ ∀ w : List α, u ++ w ∈ L ↔ v ++ w ∈ L := by
  rw [isRegular_iff_finite_range_leftQuotient]
  constructor
  · intro hFin
    have : Finite (Set.range L.leftQuotient) := hFin.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range L.leftQuotient)
    refine ⟨n, fun u => e ⟨L.leftQuotient u, ⟨u, rfl⟩⟩, ?_⟩
    intro u v
    constructor
    · intro huv w
      have hq : L.leftQuotient u = L.leftQuotient v := congrArg Subtype.val (e.injective huv)
      have hw : w ∈ L.leftQuotient u ↔ w ∈ L.leftQuotient v := by rw [hq]
      exact hw
    · intro hres
      apply congrArg e
      apply Subtype.ext
      ext w
      exact hres w
  · rintro ⟨n, cls, hcls⟩
    let φ : Set.range L.leftQuotient → Fin n := fun s => cls (Classical.choose s.property)
    have hInj : Function.Injective φ := by
      intro s₁ s₂ hφ
      apply Subtype.ext
      rw [← Classical.choose_spec s₁.property, ← Classical.choose_spec s₂.property]
      ext w
      exact (hcls _ _).mp hφ w
    exact Set.finite_coe_iff.mp (Finite.of_injective φ hInj)

end Language

namespace DFA

/-- Every reachable reduced DFA recognizing `L` (in particular `D.minimize`) is canonically
uniquely isomorphic to Mathlib's left-quotient automaton `L.toDFA`. -/
theorem existsUnique_iso_toDFA {α : Type u} {Q : Type v} {D : DFA α Q} {L : Language α}
    (hR : D.IsReachable) (hRed : D.IsReduced) (hAcc : D.accepts = L) :
    ∃! _e : Iso D L.toDFA, True :=
  existsUnique_iso_of_accepts_eq D L.toDFA hR hRed L.isReachable_toDFA L.isReduced_toDFA
    (hAcc.trans (Language.accepts_toDFA L).symm)

end DFA
