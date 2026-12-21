/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import CslibFrontier.Computability.Automata.Tree.Infinite
public import CslibFrontier.Init
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Computability.Automata.Omega.InfiniteParityGameDeterminacy
import CslibFrontier.Computability.Automata.Omega.PitermanDeterminization
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.List.FoldMax
import Mathlib.Basic.Finite.Sum

/-!
# Complementation of Parity, Rabin, and Muller Infinite-Tree Automata

Builds directly on `Cslib.Automata.Tree.InfTree`, `Cslib.Automata.Tree.ParityTreeAutomaton`, and
`Cslib.Automata.DA.Parity` / `DA.Muller.toParity` (`CslibFrontier.Computability.Automata.Omega.LAR`)
to prove **Rabin's Complementation Theorem** for parity, Rabin, and Muller automata on infinite
binary trees ([Rabin1969], [Thomas1997] §6.2, Theorem 6.3), together with effective closure under
complementation, union, intersection, and letter projection.

## Construction

Given a finite parity tree automaton `A : ParityTreeAutomaton (Fin n) α` with decidable `start` and
`Tr` over an arbitrary alphabet `α : Type u`, membership `t ∈ A.language` is equivalent to Player
Even winning the countably infinite bounded-priority **acceptance parity game** `acceptGame A t`
from `.init`. By uniform positional determinacy of bounded-priority parity games on arbitrary arenas
(`ParityGame.positional_determinacy_of_prio_le`), `t ∉ A.language` holds iff Player Odd has a
positional winning strategy in `acceptGame A t` from `.init`.

A positional Odd strategy on `t` assigns to each tree node `u : List Bool` a local direction choice
`f : Choice n := Fin n × Fin n × Fin n → Bool`. Such a choice tree `c : InfTree (Choice n)` is
Odd-winning iff every branch word `k ↦ (t (branchPrefix π k), c (branchPrefix π k), π k)` is
rejected by the computable path Büchi automaton `pathBuchi A`. Applying computable Piterman
determinization (`pitermanDetParity`) and deterministic parity complementation (`DA.Parity.compl`)
yields `D := (pitermanDetParity (pathBuchi A)).compl`, whose deterministic transitions lifted by
existential guessing of `f : Choice n` define the computable complement automaton `A.compl`.

## Main definitions

* `Cslib.Automata.Tree.ParityTreeAutomaton.reindex`, `bot`, `top`, `forallNode`, `interSafety`:
  basic combinators and computable decidability instances for `ParityTreeAutomaton`.
* `Cslib.Automata.Tree.ParityTreeAutomaton.compl`, `ParityTreeAutomaton.inter`: computable
  complementation and intersection on `ParityTreeAutomaton (Fin n) α`.
* `Cslib.Automata.Tree.RabinTreeAutomaton`, `Cslib.Automata.Tree.MullerTreeAutomaton`: top-down
  nondeterministic Rabin and Muller automata on infinite binary trees `InfTree α`.
* `Cslib.Automata.Tree.IsParityTreeRegular`, `Cslib.Automata.Tree.IsRabinTreeRegular`,
  `Cslib.Automata.Tree.IsMullerTreeRegular`: infinite-tree regularity predicates.

## Main results

* `Cslib.Automata.Tree.ParityTreeAutomaton.language_compl`: `A.compl.language = A.languageᶜ`
  ([Rabin1969], [Thomas1997] Theorem 6.3).
* `Cslib.Automata.Tree.ParityTreeAutomaton.language_inter`:
  `(A.inter B).language = A.language ∩ B.language`.
* `Cslib.Automata.Tree.isParityTreeRegular_iff_isRabinTreeRegular`,
  `Cslib.Automata.Tree.isParityTreeRegular_iff_isMullerTreeRegular`: equivalence of finite parity,
  Rabin, and Muller infinite-tree automata, reusing `DA.Muller.toParity_language_eq`
  ([GurevichHarrington1982], [Thomas1997] §6.1).
* `Cslib.Automata.Tree.IsParityTreeRegular.compl`, `IsRabinTreeRegular.compl`, and full Boolean and
  projection closure (`IsParityTreeRegular.{union, inter, map, empty, univ}`).

## References

* [Rabin1969]
* [GurevichHarrington1982]
* [Piterman2006]
* [Thomas1997]
-/

assert_not_exists Complex

public section

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Cslib.Automata.Omega
open Cslib.Automata.ωAcceptor

namespace Cslib.Automata.Tree

universe u

/-! ### Part 1: Basic combinators and computable `Decidable` instances on `ParityTreeAutomaton` -/

namespace ParityTreeAutomaton

/-- Reindex the state space of a parity tree automaton along an equivalence `e : Q₁ ≃ Q₂`. -/
@[expose] def reindex {Q₁ Q₂ α : Type*} (e : Q₁ ≃ Q₂) (A : ParityTreeAutomaton Q₁ α) :
    ParityTreeAutomaton Q₂ α where
  start := {q | e.symm q ∈ A.start}
  Tr q a qL qR := A.Tr (e.symm q) a (e.symm qL) (e.symm qR)
  prio q := A.prio (e.symm q)

instance instDecidablePredReindexStart {Q₁ Q₂ α : Type*} (e : Q₁ ≃ Q₂)
    (A : ParityTreeAutomaton Q₁ α) [DecidablePred (· ∈ A.start)] :
    DecidablePred (· ∈ (A.reindex e).start) := fun q =>
  inferInstanceAs (Decidable (e.symm q ∈ A.start))

instance instDecidableReindexTr {Q₁ Q₂ α : Type*} (e : Q₁ ≃ Q₂)
    (A : ParityTreeAutomaton Q₁ α) [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    ∀ q a qL qR, Decidable ((A.reindex e).Tr q a qL qR) := fun q a qL qR =>
  inferInstanceAs (Decidable (A.Tr (e.symm q) a (e.symm qL) (e.symm qR)))

/-- Reindexing states preserves the recognized infinite-tree language. -/
@[simp] theorem language_reindex {Q₁ Q₂ α : Type*} (e : Q₁ ≃ Q₂) (A : ParityTreeAutomaton Q₁ α) :
    (A.reindex e).language = A.language :=
  Set.ext fun _ => ⟨fun ⟨ρ, ⟨h0, htr⟩, hacc⟩ => ⟨e.symm ∘ ρ, ⟨h0, htr⟩, hacc⟩,
    fun ⟨ρ, ⟨h0, htr⟩, hacc⟩ => ⟨fun u => e (ρ u),
      ⟨by simpa only [reindex, Set.mem_ofPred_eq, Equiv.symm_apply_apply] using h0,
       fun u => by simpa only [reindex, Equiv.symm_apply_apply] using htr u⟩,
      fun π => by simpa only [AcceptsBranch, reindex, Equiv.symm_apply_apply] using hacc π⟩⟩

instance instDecidablePredUnionStart {Q₁ Q₂ α : Type*}
    (A : ParityTreeAutomaton Q₁ α) (B : ParityTreeAutomaton Q₂ α)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ B.start)] :
    DecidablePred (· ∈ (A.union B).start) := fun s =>
  match s with
  | .inl q => decidable_of_iff (q ∈ A.start) (by simp [ParityTreeAutomaton.union])
  | .inr q => decidable_of_iff (q ∈ B.start) (by simp [ParityTreeAutomaton.union])

instance instDecidableUnionTr {Q₁ Q₂ α : Type*}
    (A : ParityTreeAutomaton Q₁ α) (B : ParityTreeAutomaton Q₂ α)
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] :
    ∀ s a sL sR, Decidable ((A.union B).Tr s a sL sR)
  | .inl q, a, .inl qL, .inl qR => inferInstanceAs (Decidable (A.Tr q a qL qR))
  | .inr q, a, .inr qL, .inr qR => inferInstanceAs (Decidable (B.Tr q a qL qR))
  | .inl _, _, .inl _, .inr _ => isFalse id
  | .inl _, _, .inr _, _ => isFalse id
  | .inr _, _, .inl _, _ => isFalse id
  | .inr _, _, .inr _, .inl _ => isFalse id

/-- Empty 0-state parity tree automaton accepting no infinite binary trees. -/
@[expose] def bot {α : Type*} : ParityTreeAutomaton (Fin 0) α where
  start := ∅
  Tr q := q.elim0
  prio := Fin.elim0

instance instDecidablePredBotStart {α : Type*} : DecidablePred (· ∈ (bot (α := α)).start) :=
  fun q => q.elim0

instance instDecidableBotTr {α : Type*} : ∀ q a qL qR, Decidable ((bot (α := α)).Tr q a qL qR) :=
  fun q => q.elim0

/-- `ParityTreeAutomaton.bot` recognizes the empty infinite-tree language. -/
@[simp] theorem language_bot {α : Type*} : (bot (α := α)).language = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨ρ, _, _⟩ => (ρ []).elim0

/-- Universal 1-state parity tree automaton accepting every infinite binary tree. -/
@[expose] def top {α : Type*} : ParityTreeAutomaton (Fin 1) α where
  start := Set.univ
  Tr _ _ _ _ := True
  prio _ := 0

instance instDecidablePredTopStart {α : Type*} : DecidablePred (· ∈ (top (α := α)).start) :=
  fun _ => isTrue trivial

instance instDecidableTopTr {α : Type*} : ∀ q a qL qR, Decidable ((top (α := α)).Tr q a qL qR) :=
  fun _ _ _ _ => isTrue trivial

/-- `ParityTreeAutomaton.top` recognizes the universal infinite-tree language. -/
@[simp] theorem language_top {α : Type*} : (top (α := α)).language = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun _ => ⟨fun _ => 0, ⟨trivial, fun _ => trivial⟩, fun _ =>
    ⟨0, Even.zero, Frequently.of_forall fun _ => rfl, Eventually.of_forall fun _ => le_rfl⟩⟩

/-- 1-state safety parity tree automaton accepting trees whose every node satisfies `p`. -/
@[expose] def forallNode {α : Type*} (p : α → Bool) : ParityTreeAutomaton (Fin 1) α where
  start := Set.univ
  Tr _ a _ _ := p a = true
  prio _ := 0

instance instDecidablePredForallNodeStart {α : Type*} (p : α → Bool) :
    DecidablePred (· ∈ (forallNode p).start) := fun _ => isTrue trivial

instance instDecidableForallNodeTr {α : Type*} (p : α → Bool) :
    ∀ q a qL qR, Decidable ((forallNode p).Tr q a qL qR) := fun _ a _ _ =>
  inferInstanceAs (Decidable (p a = true))

/-- `forallNode p` recognizes `{t : InfTree α | ∀ u, p (t u) = true}`. -/
@[simp] theorem language_forallNode {α : Type*} (p : α → Bool) :
    (forallNode p).language = {t : InfTree α | ∀ u : List Bool, p (t u) = true} :=
  Set.ext fun _ => ⟨fun ⟨_, ⟨_, htr⟩, _⟩ => htr, fun h =>
    ⟨fun _ => 0, ⟨trivial, h⟩, fun _ =>
      ⟨0, Even.zero, Frequently.of_forall fun _ => rfl, Eventually.of_forall fun _ => le_rfl⟩⟩⟩

/-- Product intersection of `A` with a safety parity tree automaton `B` (all priorities `0`). -/
@[expose] def interSafety {Q₁ Q₂ α : Type*} (A : ParityTreeAutomaton Q₁ α)
    (B : ParityTreeAutomaton Q₂ α) : ParityTreeAutomaton (Q₁ × Q₂) α where
  start := A.start ×ˢ B.start
  Tr s a sL sR := A.Tr s.1 a sL.1 sR.1 ∧ B.Tr s.2 a sL.2 sR.2
  prio s := A.prio s.1

instance instDecidablePredInterSafetyStart {Q₁ Q₂ α : Type*}
    (A : ParityTreeAutomaton Q₁ α) (B : ParityTreeAutomaton Q₂ α)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ B.start)] :
    DecidablePred (· ∈ (A.interSafety B).start) := fun s =>
  inferInstanceAs (Decidable (s.1 ∈ A.start ∧ s.2 ∈ B.start))

instance instDecidableInterSafetyTr {Q₁ Q₂ α : Type*}
    (A : ParityTreeAutomaton Q₁ α) (B : ParityTreeAutomaton Q₂ α)
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] :
    ∀ s a sL sR, Decidable ((A.interSafety B).Tr s a sL sR) := fun s a sL sR =>
  inferInstanceAs (Decidable (A.Tr s.1 a sL.1 sR.1 ∧ B.Tr s.2 a sL.2 sR.2))

/-- When every state of `B` has priority `0`, `A.interSafety B` accepts
`A.language ∩ B.language`. -/
theorem language_interSafety {Q₁ Q₂ α : Type*} (A : ParityTreeAutomaton Q₁ α)
    (B : ParityTreeAutomaton Q₂ α) (hB : ∀ q, B.prio q = 0) :
    (A.interSafety B).language = A.language ∩ B.language :=
  Set.ext fun _ => ⟨fun ⟨ρ, ⟨⟨h0A, h0B⟩, htr⟩, hacc⟩ =>
    ⟨⟨Prod.fst ∘ ρ, ⟨h0A, fun u => (htr u).1⟩, hacc⟩,
     ⟨Prod.snd ∘ ρ, ⟨h0B, fun u => (htr u).2⟩, fun _ =>
       ⟨0, Even.zero, Frequently.of_forall fun _ => hB _,
         Eventually.of_forall fun _ => le_of_eq (hB _)⟩⟩⟩,
    fun ⟨⟨ρ₁, ⟨h0A, htrA⟩, haccA⟩, ⟨ρ₂, ⟨h0B, htrB⟩, _⟩⟩ =>
      ⟨fun u => (ρ₁ u, ρ₂ u), ⟨⟨h0A, h0B⟩, fun u => ⟨htrA u, htrB u⟩⟩, haccA⟩⟩

end ParityTreeAutomaton

/-! ### Part 2: Prefix-tracking tree walks, path Büchi automaton, and `ParityTreeAutomaton.compl` -/

private def stepWalkFrom {S : Type*} (step : List Bool → S → Bool → S) :
    List Bool → S → List Bool → S
  | _, q, [] => q
  | pref, q, b :: bs => stepWalkFrom step (pref ++ [b]) (step pref q b) bs

private theorem stepWalkFrom_append_singleton {S : Type*} (step : List Bool → S → Bool → S)
    (pref : List Bool) (q : S) (u : List Bool) (b : Bool) :
    stepWalkFrom step pref q (u ++ [b]) = step (pref ++ u) (stepWalkFrom step pref q u) b := by
  induction u generalizing pref q with
  | nil => simp [stepWalkFrom]
  | cons a u ih => simp [stepWalkFrom, ih]

private theorem stepWalkFrom_branchPrefix_eq_run {S β : Type*} (D : DA S β)
    (sym : List Bool → Bool → β) (d : ℕ → Bool) : ∀ k : ℕ,
    stepWalkFrom (fun u s b => D.tr s (sym u b)) [] D.start (branchPrefix d k) =
      D.run ⟨fun i => sym (branchPrefix d i) (d i)⟩ k
  | 0 => rfl
  | k + 1 => by
    rw [branchPrefix_succ, stepWalkFrom_append_singleton, List.nil_append,
      stepWalkFrom_branchPrefix_eq_run D sym d k, DA.run_succ]
    rfl

/-- Local Pathfinder (Player Odd) choice function at a single tree node for an `n`-state tree
automaton: given `(q, qL, qR)`, returns `false` for left child or `true` for right child. -/
private abbrev Choice (n : ℕ) : Type := Fin n × Fin n × Fin n → Bool

private def choiceEquivFin (n : ℕ) : Choice n ≃ Fin (2 ^ (n * (n * n))) :=
  (Equiv.arrowCongr
    ((Equiv.prodCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finProdFinEquiv)
    (Equiv.refl Bool)).trans (BitString.equivFin (n * (n * n)))

private def maxPrio {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α) : ℕ :=
  ((List.finRange n).map A.prio).foldl max 0

private theorem le_maxPrio {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α) (q : Fin n) :
    A.prio q ≤ maxPrio A :=
  List.mem_le_foldl_max (List.mem_map_of_mem (List.mem_finRange q))

private theorem acceptsBranch_of_twoStep {Q V α : Type*} {A : ParityTreeAutomaton Q α}
    {G : ParityGame V} {f : ℕ → V} {g : ℕ → Q}
    (h1 : ∀ k, G.prio (f (2 * k + 1)) = A.prio (g k))
    (h2 : ∀ k, G.prio (f (2 * k + 2)) = A.prio (g k)) :
    A.AcceptsBranch g ↔ G.EvenWinsPlay f :=
  (A.acceptsBranch_iff_evenWins_double (r := g) (π := fun k => f (1 + k)) fun k => by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · simpa only [Nat.add_comm 1, Nat.mul_div_right _ Nat.two_pos] using h1 m
    · simpa only [show 1 + (2 * m + 1) = 2 * m + 2 by omega,
        show (2 * m + 1) / 2 = m by omega] using h2 m).trans (G.evenWinsPlay_shift_iff f 1)

private def pathStep {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] (q : Fin n)
    (sym : α × Choice n × Bool) (q' : Fin n) : Bool :=
  (List.finRange n).any fun qL =>
    (List.finRange n).any fun qR =>
      decide (A.Tr q sym.1 qL qR) && (sym.2.1 (q, qL, qR) == sym.2.2) &&
        ((if sym.2.2 then qR else qL) == q')

private theorem pathStep_eq_true_iff {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] (q : Fin n)
    (sym : α × Choice n × Bool) (q' : Fin n) :
    pathStep A q sym q' = true ↔
      ∃ qL qR : Fin n,
        A.Tr q sym.1 qL qR ∧ sym.2.1 (q, qL, qR) = sym.2.2 ∧
          (if sym.2.2 then qR else qL) = q' := by
  simp only [pathStep, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, and_assoc]

private def pathBuchiEquiv {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α) :
    Fin n ⊕ (Fin n × Fin (maxPrio A / 2 + 1)) ≃ Fin (n + n * (maxPrio A / 2 + 1)) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv

private def pathBuchiProj {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    (s : Fin (n + n * (maxPrio A / 2 + 1))) : Fin n :=
  match (pathBuchiEquiv A).symm s with
  | .inl q => q
  | .inr (q, _) => q

private def pathBuchiStepBool {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] (s : Fin (n + n * (maxPrio A / 2 + 1)))
    (sym : α × Choice n × Bool) (s' : Fin (n + n * (maxPrio A / 2 + 1))) : Bool :=
  match (pathBuchiEquiv A).symm s, (pathBuchiEquiv A).symm s' with
  | .inl q, .inl q' => pathStep A q sym q'
  | .inl q, .inr (q', e) => pathStep A q sym q' && decide (A.prio q' ≤ 2 * e.val)
  | .inr (q, e), .inr (q', e') =>
    (e == e') && pathStep A q sym q' && decide (A.prio q' ≤ 2 * e.val)
  | .inr _, .inl _ => false

/-- Computable Büchi ω-word automaton over `α × Choice n × Bool` accepting exactly those branch
words along which Player Even has an accepting parity run consistent with the local Odd choices. -/
private def pathBuchi {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    NA.Buchi (Fin (n + n * (maxPrio A / 2 + 1))) (α × Choice n × Bool) where
  start := {s | (match (pathBuchiEquiv A).symm s with
    | .inl q => decide (q ∈ A.start) | .inr _ => false) = true}
  accept := {s | (match (pathBuchiEquiv A).symm s with
    | .inl _ => false | .inr (q, e) => A.prio q == 2 * e.val) = true}
  Tr s sym s' := pathBuchiStepBool A s sym s' = true

private local instance instDecidablePathBuchiStart {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) [DecidablePred (· ∈ A.start)]
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    DecidablePred (· ∈ (pathBuchi A).start) := fun _ => inferInstanceAs (Decidable (_ = true))

private local instance instDecidablePathBuchiAccept {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) [DecidablePred (· ∈ A.start)]
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    DecidablePred (· ∈ (pathBuchi A).accept) := fun _ => inferInstanceAs (Decidable (_ = true))

private local instance instDecidablePathBuchiTr {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) [DecidablePred (· ∈ A.start)]
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    ∀ s sym, DecidablePred ((pathBuchi A).Tr s sym) := fun _ _ _ =>
  inferInstanceAs (Decidable (_ = true))

private theorem pathBuchi_start_iff {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    (s : Fin (n + n * (maxPrio A / 2 + 1))) :
    s ∈ (pathBuchi A).start ↔ ∃ q ∈ A.start, (pathBuchiEquiv A).symm s = .inl q := by
  rcases h : (pathBuchiEquiv A).symm s with _ | _ <;> simp [pathBuchi, h]

private theorem pathBuchi_accept_iff {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    (s : Fin (n + n * (maxPrio A / 2 + 1))) :
    s ∈ (pathBuchi A).accept ↔
      ∃ q e, (pathBuchiEquiv A).symm s = .inr (q, e) ∧ A.prio q = 2 * e.val := by
  rcases h : (pathBuchiEquiv A).symm s with _ | ⟨_, _⟩ <;> simp [pathBuchi, h]

private theorem mem_pathBuchi_iff {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    (w : ωSequence (α × Choice n × Bool)) :
    w ∈ ωAcceptor.language (pathBuchi A) ↔
      ∃ r : ℕ → Fin n,
        r 0 ∈ A.start ∧
        (∀ k, pathStep A (r k) (w k) (r (k + 1)) = true) ∧
        A.AcceptsBranch r := by
  simp only [ωAcceptor.mem_language, ωAcceptor.Accepts, ParityTreeAutomaton.AcceptsBranch,
    Filter.frequently_atTop, Filter.eventually_atTop]
  constructor
  · rintro ⟨ss, ⟨h0, htr⟩, hinf⟩
    let r (k : ℕ) := pathBuchiProj A (ss k)
    obtain ⟨q₀, hq₀, hss0⟩ := (pathBuchi_start_iff A (ss 0)).mp h0
    obtain ⟨k₀, _, hk₀_acc⟩ := hinf 0
    obtain ⟨q₀', e₀, hk₀_eq, hq₀_prio⟩ := (pathBuchi_accept_iff A (ss k₀)).mp hk₀_acc
    have hstay : ∀ k ≥ k₀,
        (pathBuchiEquiv A).symm (ss k) = .inr (r k, e₀) ∧ A.prio (r k) ≤ 2 * e₀.val :=
      Nat.le_induction
        ⟨by simp [r, pathBuchiProj, hk₀_eq], by simp [r, pathBuchiProj, hk₀_eq, hq₀_prio]⟩
        fun k _ ih => by
          have h : pathBuchiStepBool A (ss k) (w k) (ss (k + 1)) = true := htr k
          simp only [pathBuchiStepBool, ih.1] at h
          rcases h2 : (pathBuchiEquiv A).symm (ss (k + 1)) with _ | ⟨q', e'⟩
          · simp [h2] at h
          · simp only [h2, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
            exact ⟨by simp [r, pathBuchiProj, h2, h.1.1],
              by simpa [r, pathBuchiProj, h2, ← h.1.1] using h.2⟩
    refine ⟨r, by simpa [r, pathBuchiProj, hss0] using hq₀, fun k => ?_,
      2 * e₀.val, ⟨e₀.val, by omega⟩, fun M => ?_, k₀, fun k hk => (hstay k hk).2⟩
    · have h : pathBuchiStepBool A (ss k) (w k) (ss (k + 1)) = true := htr k
      unfold pathBuchiStepBool at h
      dsimp only [r, pathBuchiProj]
      rcases h1 : (pathBuchiEquiv A).symm (ss k) with _ | ⟨_, _⟩ <;>
        rcases h2 : (pathBuchiEquiv A).symm (ss (k + 1)) with _ | ⟨_, _⟩ <;> simp_all
    · obtain ⟨k, hk, hk_acc⟩ := hinf (max M k₀)
      obtain ⟨q, e, hkeq, hqp⟩ := (pathBuchi_accept_iff A (ss k)).mp hk_acc
      have hst := (hstay k (le_trans (le_max_right _ _) hk)).1
      exact ⟨k, le_trans (le_max_left _ _) hk, by simp_all⟩
  · rintro ⟨r, hr0, hrtr, p, ⟨e, he⟩, hinf, N, hbd⟩
    obtain rfl : p = 2 * e := by omega
    obtain ⟨k₀, _, hk₀⟩ := hinf 0
    let eFin : Fin (maxPrio A / 2 + 1) := ⟨e, by have := le_maxPrio A (r k₀); omega⟩
    let ss : ωSequence (Fin (n + n * (maxPrio A / 2 + 1))) :=
      ⟨fun k => pathBuchiEquiv A (if k ≤ N then .inl (r k) else .inr (r k, eFin))⟩
    have hss (m : ℕ) : (pathBuchiEquiv A).symm (ss m) =
        if m ≤ N then .inl (r m) else .inr (r m, eFin) := Equiv.symm_apply_apply _ _
    refine ⟨ss, ⟨(pathBuchi_start_iff A (ss 0)).mpr ⟨r 0, hr0, by simpa using hss 0⟩, fun k => ?_⟩,
      fun M => ?_⟩
    · change pathBuchiStepBool A (ss k) (w k) (ss (k + 1)) = true
      by_cases h1 : k + 1 ≤ N
      · simp [pathBuchiStepBool, hss, show k ≤ N by omega, h1, hrtr k]
      · by_cases h0 : k ≤ N <;>
          simp [pathBuchiStepBool, hss, h0, h1, hrtr k, eFin, hbd (k + 1) (by omega)]
    · obtain ⟨k, hk, hpk⟩ := hinf (max M (N + 1))
      exact ⟨k, le_trans (le_max_left _ _) hk, (pathBuchi_accept_iff A (ss k)).mpr
        ⟨r k, eFin, by simpa [show ¬ k ≤ N by omega] using hss k, hpk⟩⟩

namespace ParityTreeAutomaton

/-- Explicit state count for `ParityTreeAutomaton.compl A`. -/
def complNumStates {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α) : ℕ :=
  pitermanNumStates (n + n * (maxPrio A / 2 + 1))

/-- Deterministic parity ω-word automaton accepting the complement of `pathBuchi A`, reusing
`pitermanDetParity` and `DA.Parity.compl`. -/
@[nospecialize, noinline]
private def complDet {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    DA.Parity (Fin (complNumStates A)) (α × Choice n × Bool) :=
  (pitermanDetParity (pathBuchi A)).compl

/-- **Computable complementation of a parity tree automaton** ([Rabin1969], [Thomas1997]
Theorem 6.3): runs `(pitermanDetParity (pathBuchi A)).compl` deterministically along every branch
after guessing a local Pathfinder choice function `f : Choice n` at each tree node. -/
@[nospecialize]
def compl {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    ParityTreeAutomaton (Fin (complNumStates A)) α :=
  let D := complDet A
  { start := {q | q = D.start}
    Tr := fun q a qL qR =>
      ∃ f : Choice n, D.tr q (a, f, false) = qL ∧ D.tr q (a, f, true) = qR
    prio := D.prio }

/-- Computable decidability of `A.compl.start`. -/
@[instance_reducible, nospecialize, noinline]
def instDecidablePredComplStart {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    DecidablePred (· ∈ A.compl.start) := fun q =>
  inferInstanceAs (Decidable (q = (complDet A).start))

/-- Computable decidability of `A.compl.Tr`. -/
@[instance_reducible, nospecialize, noinline]
def instDecidableComplTr {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    ∀ q a qL qR, Decidable (A.compl.Tr q a qL qR) := fun q a qL qR =>
  decidable_of_iff
    (∃ idx : Fin (2 ^ (n * (n * n))),
      (complDet A).tr q (a, (choiceEquivFin n).symm idx, false) = qL ∧
      (complDet A).tr q (a, (choiceEquivFin n).symm idx, true) = qR)
    ⟨fun ⟨idx, h⟩ => ⟨(choiceEquivFin n).symm idx, h⟩,
     fun ⟨f, h⟩ => ⟨choiceEquivFin n f, by simpa only [Equiv.symm_apply_apply] using h⟩⟩

attribute [instance] instDecidablePredComplStart instDecidableComplTr

private def branchWord {α : Type u} {n : ℕ} (t : InfTree α) (c : InfTree (Choice n))
    (π : ℕ → Bool) : ωSequence (α × Choice n × Bool) :=
  ⟨fun k => (t (branchPrefix π k), c (branchPrefix π k), π k)⟩

private theorem branchWord_apply {α : Type u} {n : ℕ} (t : InfTree α)
    (c : InfTree (Choice n)) (π : ℕ → Bool) (k : ℕ) :
    branchWord t c π k = (t (branchPrefix π k), c (branchPrefix π k), π k) := rfl

/-! ### Part 3: Countably infinite acceptance parity game -/

/-- Vertices of the countably infinite acceptance parity game for `A` on an input tree `t`. -/
private inductive AcceptVert (n : ℕ) : Type where
  | init : AcceptVert n
  | state (u : List Bool) (q : Fin n) : AcceptVert n
  | trans (u : List Bool) (q qL qR : Fin n) : AcceptVert n
  | oddSink : AcceptVert n
  deriving DecidableEq

/-- Countably infinite, finitely branching acceptance parity game for `A` on an arbitrary input tree
`t : InfTree α` ([Thomas1997] §6.2). -/
private def acceptGame {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    (t : InfTree α) : ParityGame (AcceptVert n) where
  adj v w := match v with
    | .init =>
      (∃ q, q ∈ A.start ∧ w = .state [] q) ∨
      ((∀ q, q ∉ A.start) ∧ w = .oddSink)
    | .state u q =>
      (∃ qL qR, A.Tr q (t u) qL qR ∧ w = .trans u q qL qR) ∨
      ((∀ qL qR, ¬ A.Tr q (t u) qL qR) ∧ w = .oddSink)
    | .trans u _ qL qR =>
      w = .state (u ++ [false]) qL ∨ w = .state (u ++ [true]) qR
    | .oddSink => w = .oddSink
  sinkFree v := by
    classical
    cases v with
    | init =>
      by_cases h : ∃ q, q ∈ A.start
      · obtain ⟨q, hq⟩ := h
        exact ⟨.state [] q, Or.inl ⟨q, hq, rfl⟩⟩
      · exact ⟨.oddSink, Or.inr ⟨fun q hq => h ⟨q, hq⟩, rfl⟩⟩
    | state u q =>
      by_cases h : ∃ qL qR, A.Tr q (t u) qL qR
      · obtain ⟨qL, qR, htr⟩ := h
        exact ⟨.trans u q qL qR, Or.inl ⟨qL, qR, htr, rfl⟩⟩
      · exact ⟨.oddSink, Or.inr ⟨fun qL qR htr => h ⟨qL, qR, htr⟩, rfl⟩⟩
    | trans u q qL qR => exact ⟨.state (u ++ [false]) qL, Or.inl rfl⟩
    | oddSink => exact ⟨.oddSink, rfl⟩
  owner v := match v with
    | .init => true
    | .state _ _ => true
    | .trans _ _ _ _ => false
    | .oddSink => false
  prio v := match v with
    | .init => 0
    | .state _ q => A.prio q
    | .trans _ q _ _ => A.prio q
    | .oddSink => 1

private theorem acceptGame_prio_le {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    (t : InfTree α) : ∀ v : AcceptVert n, (acceptGame A t).prio v ≤ max 1 (maxPrio A)
  | .init => Nat.zero_le _
  | .state _ q | .trans _ q _ _ => le_trans (le_maxPrio A q) (le_max_right _ _)
  | .oddSink => le_max_left _ _

private theorem acceptGame_oddSink_oddWins {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) (t : InfTree α) {play : ℕ → AcceptVert n}
    (hadj : ∀ k, (acceptGame A t).adj (play k) (play (k + 1))) {k₀ : ℕ}
    (hk₀ : play k₀ = .oddSink) : (acceptGame A t).OddWinsPlay play := by
  have hstay : ∀ j ≥ k₀, play j = .oddSink :=
    Nat.le_induction hk₀ fun j _ ih => by simpa [ih, acceptGame] using hadj j
  exact ⟨1, ⟨0, rfl⟩, fun M => ⟨max M k₀, le_max_left _ _, by rw [hstay _ (le_max_right _ _)]; rfl⟩,
    k₀, fun j hj => by rw [hstay j hj]; exact le_rfl⟩

private def oddChoicePos {n : ℕ} (dir : List Bool → Fin n → Fin n → Fin n → Bool) :
    PosStrategy (AcceptVert n) := fun v =>
  match v with
  | .trans u q qL qR =>
    if dir u q qL qR then .state (u ++ [true]) qR else .state (u ++ [false]) qL
  | v => v

private theorem oddChoicePos_leg {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    (t : InfTree α) (dir : List Bool → Fin n → Fin n → Fin n → Bool) :
    (acceptGame A t).IsLegalPos false (oddChoicePos dir) := fun
  | .init, ho | .state _ _, ho => Bool.noConfusion ho
  | .trans u q qL qR, _ => by cases h : dir u q qL qR <;> simp [oddChoicePos, acceptGame, h]
  | .oddSink, _ => rfl

private theorem acceptGame_playOf_state {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    (t : InfTree α) (σ : PosStrategy (AcceptVert n)) (τ : HistStrategy (AcceptVert n))
    {v : AcceptVert n} {k : ℕ} {u : List Bool} {q : Fin n}
    (h : (acceptGame A t).playOf σ.toHist τ v k = .state u q) :
    (acceptGame A t).playOf σ.toHist τ v (k + 1) = σ (.state u q) :=
  h ▸ (acceptGame A t).playOf_posEven_succ σ τ v k (h ▸ rfl)

private theorem acceptGame_playOf_trans {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    (t : InfTree α) (σ : HistStrategy (AcceptVert n)) (τ : PosStrategy (AcceptVert n))
    {v : AcceptVert n} {k : ℕ} {u : List Bool} {q qL qR : Fin n}
    (h : (acceptGame A t).playOf σ τ.toHist v k = .trans u q qL qR) :
    (acceptGame A t).playOf σ τ.toHist v (k + 1) = τ (.trans u q qL qR) :=
  h ▸ (acceptGame A t).playOf_posOdd_succ σ τ v k (h ▸ rfl)

/-- Extract an infinite tree branch and transition trace from any `.oddSink`-free play of
`acceptGame A t` preserving a node-state invariant `P`. -/
private theorem acceptGame_trace {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) (t : InfTree α) {play : ℕ → AcceptVert n}
    (hadj : ∀ k, (acceptGame A t).adj (play k) (play (k + 1)))
    (P : List Bool → Fin n → Prop)
    (h1 : ∃ q, play 1 = .state [] q ∧ P [] q)
    (hstep : ∀ u q, play (2 * u.length + 1) = .state u q → P u q →
      ∃ qL qR, A.Tr q (t u) qL qR ∧ play (2 * u.length + 2) = .trans u q qL qR ∧
        P (u ++ [false]) qL ∧ P (u ++ [true]) qR) :
    ∃ (d : ℕ → Bool) (r qL qR : ℕ → Fin n),
      ∀ k, P (branchPrefix d k) (r k) ∧
        play (2 * k + 1) = .state (branchPrefix d k) (r k) ∧
        play (2 * k + 2) = .trans (branchPrefix d k) (r k) (qL k) (qR k) ∧
        A.Tr (r k) (t (branchPrefix d k)) (qL k) (qR k) ∧
        r (k + 1) = if d k then qR k else qL k := by
  classical
  obtain ⟨d, hbr⟩ := exists_branch_of_step
    (P := fun u => ∃ q, play (2 * u.length + 1) = .state u q ∧ P u q)
    (R := fun u b => ∃ q qL qR, P u q ∧ play (2 * u.length + 1) = .state u q ∧
      play (2 * u.length + 2) = .trans u q qL qR ∧ A.Tr q (t u) qL qR ∧
      play (2 * (u ++ [b]).length + 1) = .state (u ++ [b]) (if b then qR else qL))
    h1 fun u ⟨q, hst, hPu⟩ => by
      obtain ⟨qL, qR, htr, h2, hPL, hPR⟩ := hstep u q hst hPu
      have hlen (b : Bool) : 2 * (u ++ [b]).length + 1 = 2 * u.length + 2 + 1 := by
        simp [Nat.mul_add, Nat.add_assoc]
      exact (h2 ▸ hadj (2 * u.length + 2)).elim
        (fun h3 =>
          ⟨false, ⟨qL, hlen false ▸ h3, hPL⟩, q, qL, qR, hPu, hst, h2, htr, hlen false ▸ h3⟩)
        fun h3 => ⟨true, ⟨qR, hlen true ▸ h3, hPR⟩, q, qL, qR, hPu, hst, h2, htr, hlen true ▸ h3⟩
  choose r qL qR hP hst h2 htr hnext using fun k => by
    simpa only [length_branchPrefix, List.length_append, List.length_singleton] using (hbr k).2
  exact ⟨d, r, qL, qR, fun k => ⟨hP k, hst k, h2 k, htr k,
    (AcceptVert.state.inj ((hst (k + 1)).symm.trans (branchPrefix_succ d k ▸ hnext k))).2⟩⟩

private theorem acceptGame_winEven_of_mem_language {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) (t : InfTree α) (hmem : t ∈ A.language) :
    .init ∈ (acceptGame A t).winEven := by
  classical
  let G := acceptGame A t
  rcases hmem with ⟨ρ, ⟨hstart, hstep⟩, hpar⟩
  let σ : PosStrategy (AcceptVert n) := fun
    | .init => .state [] (ρ [])
    | .state u q => if q = ρ u then .trans u q (ρ (u ++ [false])) (ρ (u ++ [true]))
        else Classical.choose (G.sinkFree (.state u q))
    | v => v
  have hσ_leg : G.IsLegalPos true σ := fun
    | .init, _ => Or.inl ⟨ρ [], hstart, rfl⟩
    | .state u q, _ => by
      dsimp only [σ]
      split_ifs with h
      · exact Or.inl ⟨ρ (u ++ [false]), ρ (u ++ [true]), h ▸ hstep u, rfl⟩
      · exact Classical.choose_spec (G.sinkFree (.state u q))
    | .trans _ _ _ _, ho | .oddSink, ho => Bool.noConfusion ho
  refine ⟨σ.toHist, hσ_leg.toHist, fun τ hτ => ?_⟩
  obtain ⟨d, r, _, _, htr⟩ := acceptGame_trace A t (G.playOf_adj hσ_leg.toHist hτ .init)
    (fun u q => q = ρ u) ⟨ρ [], G.playOf_succ _ _ _ 0, rfl⟩ fun u q h1 hq =>
      ⟨ρ (u ++ [false]), ρ (u ++ [true]), hq ▸ hstep u,
        by simpa only [σ, hq, ↓reduceIte] using acceptGame_playOf_state A t σ τ h1, rfl, rfl⟩
  exact (acceptsBranch_of_twoStep (A := A) (G := G)
    (fun k => by rw [(htr k).2.1, (htr k).1]; rfl)
    (fun k => by rw [(htr k).2.2.1, (htr k).1]; rfl)).mp (hpar d)

private theorem compl_acceptsBranch_iff_not_mem_pathBuchi {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) [DecidablePred (· ∈ A.start)]
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] (w : ωSequence (α × Choice n × Bool)) :
    A.compl.AcceptsBranch (fun k => (complDet A).run w k) ↔
      w ∉ ωAcceptor.language (pathBuchi A) := by
  change w ∈ ωAcceptor.language (pitermanDetParity (pathBuchi A)).compl ↔ _
  rw [DA.Parity.compl_language_eq, pitermanDetParity_language_eq, ωLanguage.mem_compl]

private theorem mem_language_of_acceptGame_winEven {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) (t : InfTree α)
    (hwin : .init ∈ (acceptGame A t).winEven) : t ∈ A.language := by
  classical
  let G := acceptGame A t
  obtain ⟨_, _, ⟨σ, hσ_all⟩, _⟩ := G.positional_determinacy_of_prio_le (acceptGame_prio_le A t)
  obtain ⟨hσ_leg, hσ_win⟩ := hσ_all .init hwin
  have hnot_sink (τ : PosStrategy (AcceptVert n)) (hτ : G.IsLegalPos false τ) (k : ℕ)
      (hsink : G.playOf σ.toHist τ.toHist .init k = .oddSink) : False :=
    G.not_evenWinsPlay_and_oddWinsPlay _ ⟨hσ_win τ.toHist hτ.toHist,
      acceptGame_oddSink_oddWins A t (G.playOf_adj hσ_leg.toHist hτ.toHist .init) hsink⟩
  obtain ⟨q₀, hq₀_start, hσ_init⟩ : ∃ q₀ ∈ A.start, σ .init = .state [] q₀ :=
    (hσ_leg .init rfl).elim id fun ⟨_, h⟩ =>
      absurd ((G.playOf_posEven_succ σ _ .init 0 rfl).trans h)
        (hnot_sink (oddChoicePos fun _ _ _ _ => false) (oddChoicePos_leg A t _) 1)
  let nextState (u : List Bool) (q : Fin n) (b : Bool) : Fin n :=
    match σ (.state u q) with | .trans _ _ qL qR => if b then qR else qL | _ => q
  let ρ : InfTree (Fin n) := fun u => stepWalkFrom nextState [] q₀ u
  let dirOdd (d : ℕ → Bool) := oddChoicePos (n := n) (fun u _ _ _ => d u.length)
  let pl (d : ℕ → Bool) := G.playOf σ.toHist (dirOdd d).toHist .init
  have hstep_from (d : ℕ → Bool) (m : ℕ) (u : List Bool) (q : Fin n)
      (h1 : pl d (2 * m + 1) = .state u q) :
      ∃ qL qR, σ (.state u q) = .trans u q qL qR ∧ A.Tr q (t u) qL qR ∧
        pl d (2 * m + 2) = .trans u q qL qR := by
    have h2 := acceptGame_playOf_state A t σ (dirOdd d).toHist h1
    exact (hσ_leg (.state u q) rfl).elim
      (fun ⟨qL, qR, hst, hEq⟩ => ⟨qL, qR, hEq, hst, h2.trans hEq⟩)
      fun ⟨_, hEq⟩ => absurd (h2.trans hEq) (hnot_sink _ (oddChoicePos_leg A t _) (2 * m + 2))
  have hplay1 (d : ℕ → Bool) :
      ∀ k, pl d (2 * k + 1) = .state (branchPrefix d k) (ρ (branchPrefix d k)) :=
    Nat.rec ((G.playOf_posEven_succ σ _ .init 0 rfl).trans hσ_init) fun k ih => by
      obtain ⟨qL, qR, hσ_eq, _, h2⟩ := hstep_from d k _ _ ih
      dsimp only [pl, G]
      rw [show 2 * k.succ + 1 = 2 * k + 2 + 1 by omega,
        acceptGame_playOf_trans A t σ.toHist (dirOdd d) h2]
      cases hk : d k <;>
        simp [dirOdd, oddChoicePos, ρ, stepWalkFrom_append_singleton, nextState, hσ_eq, hk]
  refine ⟨ρ, ⟨hq₀_start, fun u => ?_⟩, fun d => ?_⟩
  · obtain ⟨qL, qR, hσ_eq, hst, _⟩ := hstep_from (branchOf u) u.length _ _
      (by simpa [branchPrefix_branchOf] using hplay1 (branchOf u) u.length)
    simpa only [ρ, stepWalkFrom_append_singleton, List.nil_append, nextState, hσ_eq,
      Bool.false_eq_true, ↓reduceIte] using hst
  · exact (acceptsBranch_of_twoStep (A := A) (G := G)
      (fun k => congrArg G.prio (hplay1 d k))
      (fun k => congrArg G.prio (hstep_from d k _ _ (hplay1 d k)).choose_spec.choose_spec.2.2)).mpr
      (hσ_win _ (oddChoicePos_leg A t _).toHist)

private theorem mem_compl_of_acceptGame_winOdd {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) [DecidablePred (· ∈ A.start)]
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] (t : InfTree α)
    (hwin : .init ∈ (acceptGame A t).winOdd) : t ∈ A.compl.language := by
  classical
  let G := acceptGame A t
  let D := complDet A
  obtain ⟨_, _, _, ⟨τ, hτ_all⟩⟩ := G.positional_determinacy_of_prio_le (acceptGame_prio_le A t)
  obtain ⟨hτ_leg, hτ_win⟩ := hτ_all .init hwin
  let c : InfTree (Choice n) := fun u triple =>
    decide (τ (.trans u triple.1 triple.2.1 triple.2.2) = .state (u ++ [true]) triple.2.2)
  have hτ_eq (u : List Bool) (q qL qR : Fin n) : τ (.trans u q qL qR) =
      if c u (q, qL, qR) then .state (u ++ [true]) qR else .state (u ++ [false]) qL := by
    rcases hτ_leg (.trans u q qL qR) rfl with h | h <;> simp [c, h]
  let step (u : List Bool) (q : Fin A.complNumStates) (b : Bool) := D.tr q (t u, c u, b)
  refine ⟨stepWalkFrom step [] D.start, ⟨rfl, fun u => ⟨c u,
    (stepWalkFrom_append_singleton step [] D.start u false).symm,
    (stepWalkFrom_append_singleton step [] D.start u true).symm⟩⟩, fun d => ?_⟩
  rw [show (fun k => stepWalkFrom step [] D.start (branchPrefix d k)) =
      fun k => D.run (branchWord t c d) k from
      funext (stepWalkFrom_branchPrefix_eq_run D.toDA (fun u b => (t u, c u, b)) d),
    compl_acceptsBranch_iff_not_mem_pathBuchi]
  intro hmem
  obtain ⟨r, hr0, hrtr, hpar⟩ := (mem_pathBuchi_iff A (branchWord t c d)).mp hmem
  choose qL qR hqLR using fun k =>
    (pathStep_eq_true_iff A (r k) (branchWord t c d k) (r (k + 1))).mp (hrtr k)
  simp only [branchWord_apply] at hqLR
  let σ : PosStrategy (AcceptVert n) := fun
    | .init => .state [] (r 0)
    | .state u q => if u = branchPrefix d u.length ∧ q = r u.length then
        .trans u q (qL u.length) (qR u.length) else Classical.choose (G.sinkFree (.state u q))
    | v => v
  have hσ_leg : G.IsLegalPos true σ := fun
    | .init, _ => Or.inl ⟨r 0, hr0, rfl⟩
    | .state u q, _ => by
      dsimp only [σ]
      split_ifs with h
      · have htr := (hqLR u.length).1
        rw [← h.1, ← h.2] at htr
        exact Or.inl ⟨qL u.length, qR u.length, htr, rfl⟩
      · exact Classical.choose_spec (G.sinkFree (.state u q))
    | .trans _ _ _ _, ho | .oddSink, ho => Bool.noConfusion ho
  let play := G.playOf σ.toHist τ.toHist .init
  have hto_trans (k : ℕ) (h1 : play (2 * k + 1) = .state (branchPrefix d k) (r k)) :
      play (2 * k + 2) = .trans (branchPrefix d k) (r k) (qL k) (qR k) := by
    simpa only [σ, length_branchPrefix, and_self, ↓reduceIte] using
      acceptGame_playOf_state A t σ τ.toHist h1
  have hplay1 : ∀ k, play (2 * k + 1) = .state (branchPrefix d k) (r k) :=
    Nat.rec (G.playOf_succ _ _ _ 0) fun k ih => by
      dsimp only [play, G]
      rw [show 2 * k.succ + 1 = 2 * k + 2 + 1 by omega,
        acceptGame_playOf_trans A t σ.toHist τ (hto_trans k ih), hτ_eq,
        (hqLR k).2.1, Nat.succ_eq_add_one, branchPrefix_succ, ← (hqLR k).2.2]
      rcases Bool.eq_false_or_eq_true (d k) with h | h <;> simp [h]
  exact G.not_evenWinsPlay_and_oddWinsPlay play
    ⟨(acceptsBranch_of_twoStep (A := A) (G := G)
      (fun k => congrArg G.prio (hplay1 k))
      (fun k => congrArg G.prio (hto_trans k (hplay1 k)))).mp hpar,
     hτ_win σ.toHist hσ_leg.toHist⟩

private theorem acceptGame_winOdd_of_mem_compl {n : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n) α) [DecidablePred (· ∈ A.start)]
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] (t : InfTree α)
    (hmem : t ∈ A.compl.language) : .init ∈ (acceptGame A t).winOdd := by
  classical
  let G := acceptGame A t
  let D := complDet A
  rcases hmem with ⟨ρ, ⟨hroot, hstep⟩, hpar⟩
  choose c hc_spec using hstep
  have hρ_run (d : ℕ → Bool) : ∀ k, ρ (branchPrefix d k) = D.run (branchWord t c d) k :=
    Nat.rec hroot fun k ih => by
      rw [branchPrefix_succ, DA.run_succ, ← ih, branchWord_apply]
      exact match d k with | false => (hc_spec _).1.symm | true => (hc_spec _).2.symm
  let τ := oddChoicePos (n := n) (fun u q qL qR => c u (q, qL, qR))
  refine ⟨τ.toHist, (oddChoicePos_leg A t _).toHist, fun σ hσ => ?_⟩
  let play := G.playOf σ τ.toHist .init
  have hadj : ∀ k, G.adj (play k) (play (k + 1)) :=
    G.playOf_adj hσ (oddChoicePos_leg A t _).toHist .init
  by_cases hsinks : ∃ k, play k = .oddSink
  · exact acceptGame_oddSink_oddWins A t hadj hsinks.choose_spec
  · push Not at hsinks
    by_contra hnot_odd
    have heven := (G.evenWinsPlay_iff_not_odd_of_prio_le (acceptGame_prio_le A t) play).mpr hnot_odd
    obtain ⟨d, r, qL, qR, htr⟩ := acceptGame_trace A t hadj (fun u q => u = [] → q ∈ A.start)
      ((hadj 0).elim (fun ⟨q, hq, h1⟩ => ⟨q, h1, fun _ => hq⟩) fun ⟨_, h1⟩ => absurd h1 (hsinks 1))
      fun u q h1 _ =>
        (h1 ▸ hadj (2 * u.length + 1)).elim
          (fun ⟨qL, qR, hstep_tr, h2⟩ => ⟨qL, qR, hstep_tr, h2, by simp, by simp⟩)
          fun ⟨_, h2⟩ => absurd h2 (hsinks (2 * u.length + 2))
    refine (compl_acceptsBranch_iff_not_mem_pathBuchi A (branchWord t c d)).mp
      (by simpa only [hρ_run] using hpar d) ((mem_pathBuchi_iff A _).mpr ?_)
    refine ⟨r, (htr 0).1 rfl, fun k => ?_,
      (acceptsBranch_of_twoStep (A := A) (G := G)
        (fun k => congrArg G.prio (htr k).2.1)
        (fun k => congrArg G.prio (htr k).2.2.1)).mpr heven⟩
    rw [pathStep_eq_true_iff, branchWord_apply]
    exact ⟨qL k, qR k, (htr k).2.2.2.1, by
      have heq := (htr (k + 1)).2.1.symm.trans
        (by simpa only [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega] using
          acceptGame_playOf_trans A t σ τ (htr k).2.2.1)
      cases hc : c (branchPrefix d k) (r k, qL k, qR k) <;> cases hd : d k <;>
        simp_all [τ, oddChoicePos], (htr k).2.2.2.2.symm⟩

/-- **Rabin's Complementation Theorem for computable parity tree automata** ([Rabin1969],
[Thomas1997] §6.2, Theorem 6.3): `A.compl` recognizes `A.languageᶜ`, for an arbitrary alphabet
`α : Type u`. -/
theorem language_compl {n : ℕ} {α : Type u} (A : ParityTreeAutomaton (Fin n) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    A.compl.language = A.languageᶜ := by
  ext t
  obtain ⟨hdisj, hunion, _, _⟩ :=
    (acceptGame A t).positional_determinacy_of_prio_le (acceptGame_prio_le A t)
  exact ⟨fun hc hm => Set.disjoint_left.mp hdisj
      (acceptGame_winEven_of_mem_language A t hm) (acceptGame_winOdd_of_mem_compl A t hc),
    fun hnot => mem_compl_of_acceptGame_winOdd A t
      ((Set.eq_univ_iff_forall.mp hunion .init).resolve_left fun hE =>
        hnot (mem_language_of_acceptGame_winEven A t hE))⟩

/-- Explicit state count for `ParityTreeAutomaton.inter A B`. -/
abbrev interNumStates {n₁ n₂ : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n₁) α) (B : ParityTreeAutomaton (Fin n₂) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    [DecidablePred (· ∈ B.start)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] : ℕ :=
  complNumStates ((A.compl.union B.compl).reindex finSumFinEquiv)

/-- Computable intersection of two finite parity tree automata via De Morgan's law, reusing
`ParityTreeAutomaton.union` and `ParityTreeAutomaton.compl`. -/
@[expose] def inter {n₁ n₂ : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n₁) α) (B : ParityTreeAutomaton (Fin n₂) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    [DecidablePred (· ∈ B.start)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] :
    ParityTreeAutomaton (Fin (interNumStates A B)) α :=
  ((A.compl.union B.compl).reindex finSumFinEquiv).compl

instance instDecidablePredInterStart {n₁ n₂ : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n₁) α) (B : ParityTreeAutomaton (Fin n₂) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    [DecidablePred (· ∈ B.start)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] :
    DecidablePred (· ∈ (A.inter B).start) :=
  inferInstanceAs (DecidablePred (· ∈ ((A.compl.union B.compl).reindex finSumFinEquiv).compl.start))

instance instDecidableInterTr {n₁ n₂ : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n₁) α) (B : ParityTreeAutomaton (Fin n₂) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    [DecidablePred (· ∈ B.start)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] :
    ∀ q a qL qR, Decidable ((A.inter B).Tr q a qL qR) :=
  inferInstanceAs
    (∀ q a qL qR, Decidable (((A.compl.union B.compl).reindex finSumFinEquiv).compl.Tr q a qL qR))

/-- `A.inter B` recognizes `A.language ∩ B.language`. -/
theorem language_inter {n₁ n₂ : ℕ} {α : Type u}
    (A : ParityTreeAutomaton (Fin n₁) α) (B : ParityTreeAutomaton (Fin n₂) α)
    [DecidablePred (· ∈ A.start)] [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    [DecidablePred (· ∈ B.start)] [∀ q a qL qR, Decidable (B.Tr q a qL qR)] :
    (A.inter B).language = A.language ∩ B.language := by
  dsimp only [inter]
  rw [language_compl, language_reindex, language_union, language_compl, language_compl,
    Set.compl_union, compl_compl, compl_compl]

end ParityTreeAutomaton

/-! ### Part 4: Rabin & Muller infinite-tree automata, LAR equivalence, and closure (Theorem 6.3) -/

/-- Top-down nondeterministic Rabin automaton on infinite binary trees `InfTree α`, with Rabin
pairs `(accept, reject)` matching `Cslib.Automata.DA.Rabin` ([Rabin1969], [Thomas1997] §6.1). -/
structure RabinTreeAutomaton (Q α : Type*) where
  /-- Initial state set at the root `[]`. -/
  start : Set Q
  /-- Top-down transition relation `Tr q a qL qR`. -/
  Tr : Q → α → Q → Q → Prop
  /-- Rabin acceptance pairs `(accept, reject)`: a branch accepts iff some pair visits `accept`
  infinitely often and avoids `reject` eventually. -/
  pairs : Set (Set Q × Set Q)

namespace RabinTreeAutomaton

/-- An accepting run of a Rabin tree automaton `R` on `t : InfTree α`. -/
@[expose] def IsAcceptingRun {Q α : Type*} (R : RabinTreeAutomaton Q α) (t : InfTree α)
    (ρ : List Bool → Q) : Prop :=
  (ρ [] ∈ R.start ∧ ∀ u : List Bool, R.Tr (ρ u) (t u) (ρ (u ++ [false])) (ρ (u ++ [true]))) ∧
  ∀ π : ℕ → Bool, ∃ p ∈ R.pairs,
    (∃ᶠ k in atTop, ρ (branchPrefix π k) ∈ p.1) ∧ (∀ᶠ k in atTop, ρ (branchPrefix π k) ∉ p.2)

/-- The language of infinite binary trees recognized by `R`. -/
@[expose] def language {Q α : Type*} (R : RabinTreeAutomaton Q α) : Set (InfTree α) :=
  {t | ∃ ρ, R.IsAcceptingRun t ρ}

end RabinTreeAutomaton

/-- Top-down nondeterministic Muller automaton on infinite binary trees `InfTree α`, matching
`Cslib.Automata.NA.Muller` ([Thomas1997] §6.1). -/
structure MullerTreeAutomaton (Q α : Type*) where
  /-- Initial state set at the root `[]`. -/
  start : Set Q
  /-- Top-down transition relation `Tr q a qL qR`. -/
  Tr : Q → α → Q → Q → Prop
  /-- Acceptance family: a branch accepts iff its `ωSequence.infOcc` set belongs to `accept`. -/
  accept : Set (Set Q)

namespace MullerTreeAutomaton

/-- An accepting run of a Muller tree automaton `M` on `t : InfTree α`. -/
@[expose] def IsAcceptingRun {Q α : Type*} (M : MullerTreeAutomaton Q α) (t : InfTree α)
    (ρ : List Bool → Q) : Prop :=
  (ρ [] ∈ M.start ∧ ∀ u : List Bool, M.Tr (ρ u) (t u) (ρ (u ++ [false])) (ρ (u ++ [true]))) ∧
  ∀ π : ℕ → Bool, (⟨fun k => ρ (branchPrefix π k)⟩ : ωSequence Q).infOcc ∈ M.accept

/-- The language of infinite binary trees recognized by `M`. -/
@[expose] def language {Q α : Type*} (M : MullerTreeAutomaton Q α) : Set (InfTree α) :=
  {t | ∃ ρ, M.IsAcceptingRun t ρ}

end MullerTreeAutomaton

/-- An infinite-tree language is **parity-tree regular** if it is recognized by some finite-state
nondeterministic parity tree automaton `ParityTreeAutomaton Q α`. -/
@[expose] def IsParityTreeRegular {α : Type u} (L : Set (InfTree α)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : ParityTreeAutomaton Q α), A.language = L

/-- An infinite-tree language is **Rabin-tree regular** if it is recognized by some finite-state
nondeterministic Rabin tree automaton `RabinTreeAutomaton Q α`. -/
@[expose] def IsRabinTreeRegular {α : Type u} (L : Set (InfTree α)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (R : RabinTreeAutomaton Q α), R.language = L

/-- An infinite-tree language is **Muller-tree regular** if it is recognized by some finite-state
nondeterministic Muller tree automaton `MullerTreeAutomaton Q α`. -/
@[expose] def IsMullerTreeRegular {α : Type u} (L : Set (InfTree α)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (M : MullerTreeAutomaton Q α), M.language = L

/-- Every parity-tree regular language is Rabin-tree regular. -/
private theorem IsParityTreeRegular.toRabin {α : Type u} {L : Set (InfTree α)}
    (h : IsParityTreeRegular L) : IsRabinTreeRegular L := by
  obtain ⟨Q, hfin, A, rfl⟩ := h
  refine ⟨Q, hfin, ⟨A.start, A.Tr, Set.range fun e : ℕ =>
      ({q | A.prio q = 2 * e}, {q | 2 * e < A.prio q})⟩,
    Set.ext fun _ => exists_congr fun _ => and_congr Iff.rfl (forall_congr' fun _ => ⟨?_, ?_⟩)⟩
  · rintro ⟨_, ⟨e, rfl⟩, hinf, hnot⟩
    exact ⟨2 * e, ⟨e, by omega⟩, hinf, hnot.mono fun _ hk => not_lt.mp hk⟩
  · rintro ⟨p, ⟨e, he⟩, hinf, hbd⟩
    obtain rfl : p = 2 * e := by omega
    exact ⟨_, ⟨e, rfl⟩, hinf, hbd.mono fun _ hk => not_lt.mpr hk⟩

/-- Every Rabin-tree regular language is Muller-tree regular. -/
private theorem IsRabinTreeRegular.toMuller {α : Type u} {L : Set (InfTree α)}
    (h : IsRabinTreeRegular L) : IsMullerTreeRegular L := by
  obtain ⟨Q, hfin, R, rfl⟩ := h
  refine ⟨Q, hfin, ⟨R.start, R.Tr, {S | ∃ p ∈ R.pairs, (S ∩ p.1).Nonempty ∧ Disjoint S p.2}⟩,
    Set.ext fun _ => exists_congr fun ρ => and_congr Iff.rfl (forall_congr' fun π => by
      let w : ωSequence Q := ⟨fun k => ρ (branchPrefix π k)⟩
      change (∃ p ∈ R.pairs, (w.infOcc ∩ p.1).Nonempty ∧ Disjoint w.infOcc p.2) ↔
        ∃ p ∈ R.pairs, (∃ᶠ k in atTop, w k ∈ p.1) ∧ ∀ᶠ k in atTop, w k ∉ p.2
      simp only [← Filter.not_frequently, ωSequence.frequently_mem_iff_infOcc_inter,
        Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty])⟩

/-- Every Muller-tree regular language is parity-tree regular, by running the Gurevich–Harrington
Latest Appearance Record automaton `DA.Muller.toParity`
(`CslibFrontier.Computability.Automata.Omega.LAR`) deterministically along every branch
([GurevichHarrington1982], [Thomas1997] §6.1). -/
private theorem IsMullerTreeRegular.toParity {α : Type u} {L : Set (InfTree α)}
    (h : IsMullerTreeRegular L) : IsParityTreeRegular L := by
  classical
  obtain ⟨Q, _, M, rfl⟩ := h
  rcases isEmpty_or_nonempty Q with hE | ⟨⟨q₀⟩⟩
  · exact ⟨Empty, inferInstance, ⟨∅, fun q => q.elim, fun q => q.elim⟩,
      Set.ext fun _ => ⟨fun ⟨ρ, _, _⟩ => (ρ []).elim, fun ⟨ρ, _, _⟩ => (hE.false (ρ [])).elim⟩⟩
  · have : Fintype Q := Fintype.ofFinite Q
    let Mword : DA.Muller Q Q := { tr := fun _ q => q, start := q₀, accept := M.accept }
    let P : DA.Parity (DA.LARState Q) Q := Mword.toParity
    have hMword_lang (w : ωSequence Q) : w ∈ ωAcceptor.language Mword ↔ w.infOcc ∈ M.accept := by
      suffices (Mword.run w).infOcc = w.infOcc by exact this ▸ Iff.rfl
      ext q
      simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Filter.frequently_atTop]
      exact ⟨fun h N =>
          let ⟨k, hk, hkq⟩ := h (N + 1)
          ⟨k - 1, by omega, by rwa [show k = (k - 1) + 1 by omega] at hkq⟩,
        fun h N =>
          let ⟨k, hk, hkq⟩ := h N
          ⟨k + 1, by omega, hkq⟩⟩
    let A : ParityTreeAutomaton (Q × DA.LARState Q) α :=
      { start := {s | s.1 ∈ M.start ∧ s.2 = P.start}
        Tr s a sL sR := M.Tr s.1 a sL.1 sR.1 ∧ sL.2 = P.tr s.2 s.1 ∧ sR.2 = P.tr s.2 s.1
        prio s := P.prio s.2 }
    refine ⟨Q × DA.LARState Q, inferInstance, A, Set.ext fun t => ⟨?_, ?_⟩⟩
    · rintro ⟨ρ, ⟨⟨h0, hstartP⟩, htr⟩, hacc⟩
      refine ⟨fun u => (ρ u).1, ⟨h0, fun u => (htr u).1⟩, fun π => ?_⟩
      have hrun : ∀ k, (ρ (branchPrefix π k)).2 = P.run ⟨fun k => (ρ (branchPrefix π k)).1⟩ k :=
        Nat.rec hstartP fun k ih => by
          rw [branchPrefix_succ, DA.run_succ, ← ih]
          exact match π k with | false => (htr _).2.1 | true => (htr _).2.2
      exact (hMword_lang _).mp (Mword.toParity_language_eq ▸
        by simpa only [ωAcceptor.mem_language, ωAcceptor.Accepts,
          ParityTreeAutomaton.AcceptsBranch, A, hrun] using hacc π)
    · rintro ⟨ρ, ⟨h0, htr⟩, hmul⟩
      let step (u : List Bool) (s : DA.LARState Q) (_ : Bool) := P.tr s (ρ u)
      refine ⟨fun u => (ρ u, stepWalkFrom step [] P.start u),
        ⟨⟨h0, rfl⟩, fun u => ⟨htr u, stepWalkFrom_append_singleton step [] P.start u false,
          stepWalkFrom_append_singleton step [] P.start u true⟩⟩, fun π => ?_⟩
      simpa only [ωAcceptor.mem_language, ωAcceptor.Accepts, ParityTreeAutomaton.AcceptsBranch, A,
        step, stepWalkFrom_branchPrefix_eq_run P.toDA (fun u _ => ρ u) π] using
        (Mword.toParity_language_eq.symm ▸ (hMword_lang _).mpr (hmul π) : _ ∈ ωAcceptor.language P)

/-- Exact equivalence of finite parity and finite Rabin infinite-tree automata ([Thomas1997]
§6.1). -/
theorem isParityTreeRegular_iff_isRabinTreeRegular {α : Type u} {L : Set (InfTree α)} :
    IsParityTreeRegular L ↔ IsRabinTreeRegular L :=
  ⟨IsParityTreeRegular.toRabin, fun h => h.toMuller.toParity⟩

/-- Exact equivalence of finite parity and finite Muller infinite-tree automata ([Thomas1997]
§6.1). -/
theorem isParityTreeRegular_iff_isMullerTreeRegular {α : Type u} {L : Set (InfTree α)} :
    IsParityTreeRegular L ↔ IsMullerTreeRegular L :=
  ⟨fun h => h.toRabin.toMuller, IsMullerTreeRegular.toParity⟩

/-- **Rabin's Complementation Theorem for parity tree automata** ([Rabin1969], [Thomas1997] §6.2,
Theorem 6.3): parity-tree regular languages are closed under complementation over any alphabet. -/
theorem IsParityTreeRegular.compl {α : Type u} {L : Set (InfTree α)}
    (hL : IsParityTreeRegular L) : IsParityTreeRegular Lᶜ := by
  classical
  obtain ⟨Q, _, A, rfl⟩ := hL
  have : Fintype Q := Fintype.ofFinite Q
  exact ⟨Fin _, inferInstance, (A.reindex (Fintype.equivFin Q)).compl, by
    rw [ParityTreeAutomaton.language_compl, ParityTreeAutomaton.language_reindex]⟩

/-- **Rabin's Complementation Theorem for Rabin tree automata** ([Rabin1969], [Thomas1997] §6.2,
Theorem 6.3). -/
theorem IsRabinTreeRegular.compl {α : Type u} {L : Set (InfTree α)}
    (hL : IsRabinTreeRegular L) : IsRabinTreeRegular Lᶜ :=
  isParityTreeRegular_iff_isRabinTreeRegular.mp
    (isParityTreeRegular_iff_isRabinTreeRegular.mpr hL).compl

/-- Closure of parity-tree regular languages under union. -/
theorem IsParityTreeRegular.union {α : Type u} {L₁ L₂ : Set (InfTree α)}
    (h₁ : IsParityTreeRegular L₁) (h₂ : IsParityTreeRegular L₂) :
    IsParityTreeRegular (L₁ ∪ L₂) := by
  obtain ⟨Q₁, _, A, rfl⟩ := h₁
  obtain ⟨Q₂, _, B, rfl⟩ := h₂
  exact ⟨Q₁ ⊕ Q₂, inferInstance, A.union B, A.language_union B⟩

/-- Closure of parity-tree regular languages under intersection. -/
theorem IsParityTreeRegular.inter {α : Type u} {L₁ L₂ : Set (InfTree α)}
    (h₁ : IsParityTreeRegular L₁) (h₂ : IsParityTreeRegular L₂) :
    IsParityTreeRegular (L₁ ∩ L₂) := by
  rw [← compl_compl (L₁ ∩ L₂), Set.compl_inter]
  exact (h₁.compl.union h₂.compl).compl

/-- Closure of parity-tree regular languages under letter relabeling / projection. -/
theorem IsParityTreeRegular.map {α β : Type u} (f : α → β) {L : Set (InfTree α)}
    (hL : IsParityTreeRegular L) :
    IsParityTreeRegular ((fun t : InfTree α => fun u => f (t u)) '' L) := by
  obtain ⟨Q, hfin, A, rfl⟩ := hL
  exact ⟨Q, hfin, A.map f, A.language_map f⟩

/-- The empty language of infinite binary trees is parity-tree regular. -/
theorem IsParityTreeRegular.empty {α : Type u} : IsParityTreeRegular (∅ : Set (InfTree α)) :=
  ⟨Fin 0, inferInstance, ParityTreeAutomaton.bot, ParityTreeAutomaton.language_bot⟩

/-- The universal language of infinite binary trees is parity-tree regular. -/
theorem IsParityTreeRegular.univ {α : Type u} :
    IsParityTreeRegular (Set.univ : Set (InfTree α)) :=
  ⟨Fin 1, inferInstance, ParityTreeAutomaton.top, ParityTreeAutomaton.language_top⟩

/-- Every nonempty parity-tree regular language contains a regular infinite binary tree
(corollary of `ParityTreeAutomaton.exists_regularTree_of_nonempty`, [Rabin1969], [Thomas1997]
Theorem 6.6). -/
theorem IsParityTreeRegular.nonempty_iff_exists_regularTree {α : Type u}
    {L : Set (InfTree α)} (hL : IsParityTreeRegular L) :
    L.Nonempty ↔ ∃ t ∈ L, t.IsRegularTree := by
  obtain ⟨Q, _, A, rfl⟩ := hL
  exact ⟨fun hne => let ⟨_, _, _, _, hmem, hreg⟩ := A.exists_regularTree_of_nonempty hne;
      ⟨_, hmem, hreg⟩,
    fun ⟨t, ht, _⟩ => ⟨t, ht⟩⟩

/-- Every nonempty Rabin-tree regular language contains a regular infinite binary tree. -/
theorem IsRabinTreeRegular.nonempty_iff_exists_regularTree {α : Type u}
    {L : Set (InfTree α)} (hL : IsRabinTreeRegular L) :
    L.Nonempty ↔ ∃ t ∈ L, t.IsRegularTree :=
  (isParityTreeRegular_iff_isRabinTreeRegular.mpr hL).nonempty_iff_exists_regularTree

end Cslib.Automata.Tree
