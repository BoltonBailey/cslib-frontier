/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Hintikka
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Bijective pebble games and counting logic

On a finite structure, the `k`-variable counting rank-`n` type of a position `(S, a)` instantiates
`Cslib.Logic.FO.GenPebbleType` at `F = Multiset`: the atomic facts about the placed pebbles and,
if `n > 0`, for each pebble index `j` the **multiset** of rank-`(n - 1)` types reached by moving
pebble `j` to each element.

Two positions have the same counting type exactly when Duplicator wins the `n`-round bijective
`k`-pebble game between them (`countingType_eq_iff`, via `genPebbleType_eq_iff` and
`Cslib.ForMathlib.Equiv.exists_apply_eq_iff_map_univ_eq`). Every counting type is defined by a
counting Hintikka formula (`countingHintikka`, instantiating `GenHintikkaStep`), which says how many
moves of each pebble reach each type. Together with `GenPebbleWins.realize_iff`, this gives the
**game characterization of `C^k`** on finite structures (`bijPebbleWins_iff_forall_realize_iff`,
`bijPebbleWinsForever_iff_forall_realize_iff`).

The hard direction needs finite structures, not only finitely many relation symbols. In the empty
language with one variable, `ℕ` and `ℝ` satisfy the same counting formulas, since every formula
defines the empty set or everything, so both sides count infinitely many witnesses. Yet there is no
bijection `ℕ ≃ ℝ`, so Spoiler wins the one-round bijective game. As explained at `PebbleWins`,
positions are total assignments, so for `k > 0` these statements say nothing about empty
structures.

## Main definitions

* `Cslib.Logic.FO.CountingType`, `Cslib.Logic.FO.countingType`: `k`-variable counting rank-`n`
  types and the type of a position in a finite structure.
* `Cslib.Logic.FO.countingHintikka`: the counting formula defining a counting type.

## Main results

* `Cslib.Logic.FO.countingType_eq_iff`: equal counting types are exactly winning positions of the
  `n`-round bijective `k`-pebble game.
* `Cslib.Logic.FO.realize_countingHintikka`: the counting Hintikka formula of a type defines it.
* `Cslib.Logic.FO.bijPebbleWins_of_forall_realize_iff`: **bijective pebble games, hard
  direction**.
* `Cslib.Logic.FO.bijPebbleWins_iff_forall_realize_iff`,
  `Cslib.Logic.FO.bijPebbleWinsForever_iff_forall_realize_iff`: **the game characterization of
  `C^k`** on finite structures, for finite games and for the infinite game.

## References

* [L. Hella, *Logical hierarchies in PTIME*][Hella1996] (unverified locator).
* [N. Immerman and E. Lander, *Describing graphs: a first-order approach to graph
  canonization*][ImmermanLander1990] (unverified locator).
* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Theorem 4.5, for the variant of the game in which the
  players exchange sets of equal size, and Theorem 5.2, whose proof is by induction on the number
  of rounds as here.
* [N. Immerman, *Descriptive Complexity*][Immerman1999], Section 12.4 (unverified locator).
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Definition 8.12 and Theorem 8.13,
  the corresponding result for the bijective Ehrenfeucht–Fraïssé game and the infinitary counting
  logic `L*∞ω(Cnt)`.
-/

public section

universe u v w w'

open FirstOrder Language Structure
open Cslib.ForMathlib.Equiv (exists_apply_eq_iff_map_univ_eq)
open Cslib.ForMathlib.Multiset (map_univ_eq_iff_card_fiber_eq)

namespace Cslib.Logic.FO

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {k : ℕ}

/-! ### Counting types of positions -/

/-- The `k`-variable counting rank-`n` types, as combinatorial data: a rank-`0` type is a set of
atomic facts, and a rank-`(n + 1)` type is a set of atomic facts together with, for each pebble
index `j`, the multiset of rank-`n` types reached by moving pebble `j`. The body is exposed:
statements about types use its shape. -/
abbrev CountingType (L : Language.{u, v}) (k : ℕ) : ℕ → Type v :=
  GenPebbleType Multiset L k

private def mapUnivProfile [Fintype M] {α : Type v} (f : M → α) : Multiset α :=
  Finset.univ.val.map f

/-- The `k`-variable counting rank-`n` type of the position `(S, a)` in a finite structure: the
atomic facts about the placed pebbles and, for `n + 1`, the multiset of types reached by moving
each pebble to each element. -/
def countingType [Fintype M] : ∀ (n : ℕ), Set (Fin k) → (Fin k → M) → CountingType L k n :=
  genPebbleType Multiset mapUnivProfile

theorem countingType_zero [Fintype M] (S : Set (Fin k)) (a : Fin k → M) :
    countingType (L := L) 0 S a = pebbleAtoms S a :=
  genPebbleType_zero mapUnivProfile S a

theorem countingType_succ [Fintype M] {n : ℕ} (S : Set (Fin k)) (a : Fin k → M) :
    countingType (L := L) (n + 1) S a = (pebbleAtoms S a,
      fun j => Finset.univ.val.map fun c : M =>
        countingType n (insert j S) (Function.update a j c)) :=
  genPebbleType_succ mapUnivProfile S a

private theorem mapUnivProfile_eq_iff_countingStep [Fintype M] [Fintype N] {α : Type v}
    (f : M → α) (g : N → α) :
    mapUnivProfile f = mapUnivProfile g ↔
      QuantGameStep.Step (Q := FiniteVariable.CountingQuant) fun c d => f c = g d := by
  rw [mapUnivProfile, mapUnivProfile, ← exists_apply_eq_iff_map_univ_eq]
  exact exists_congr fun _ => forall_congr' fun _ => eq_comm

/-- Two positions in finite structures have the same `k`-variable counting rank-`n` type exactly
when Duplicator wins the `n`-round bijective `k`-pebble game between them. -/
theorem countingType_eq_iff [Fintype M] [Fintype N] {n : ℕ} {S : Set (Fin k)} {a : Fin k → M}
    {b : Fin k → N} :
    countingType (L := L) n S a = countingType n S b ↔ BijPebbleWins L n S a b :=
  genPebbleType_eq_iff mapUnivProfile_eq_iff_countingStep

/-! ### Counting Hintikka formulas -/

open scoped Classical in
private noncomputable def countingHintikkaStep [Finite (Σ l, L.Relations l)] :
    GenHintikkaStep FiniteVariable.CountingQuant Multiset L k where
  stepFormula j χ s :=
    FiniteVariable.GenFormula.iInf (fun τ : s.toFinset =>
        FiniteVariable.CountingFormula.exactly (s.count τ.val) j (χ τ.val)) ⊓
      .all j (FiniteVariable.GenFormula.iSup fun τ : s.toFinset => χ τ.val)
  quantifierRank_le j χ s hχ := by
    rw [FiniteVariable.GenFormula.quantifierRank_inf, max_le_iff,
      FiniteVariable.GenFormula.quantifierRank_all]
    exact ⟨FiniteVariable.GenFormula.quantifierRank_iInf_le fun τ => by
        rw [FiniteVariable.CountingFormula.quantifierRank_exactly]
        exact Nat.succ_le_succ (hχ τ.val),
      Nat.succ_le_succ (FiniteVariable.GenFormula.quantifierRank_iSup_le fun τ => hχ τ.val)⟩
  freeVars_subset j S χ s hχ := by
    rw [FiniteVariable.GenFormula.freeVars_inf, Finset.coe_union, Set.union_subset_iff,
      FiniteVariable.GenFormula.freeVars_all, Finset.coe_erase, Set.sdiff_subset_iff,
      ← Set.insert_eq]
    exact ⟨FiniteVariable.GenFormula.freeVars_iInf_subset fun τ => by
        rw [FiniteVariable.CountingFormula.freeVars_exactly, Finset.coe_erase, Set.sdiff_subset_iff,
          ← Set.insert_eq]
        exact hχ τ.val,
      FiniteVariable.GenFormula.freeVars_iSup_subset fun τ => hχ τ.val⟩

private theorem realize_countingHintikkaStep [Finite (Σ l, L.Relations l)] [Fintype M] {n : ℕ}
    (j : Fin k) (χ : CountingType L k n → FiniteVariable.CountingFormula L k)
    (s : Multiset (CountingType L k n)) (a : Fin k → M) (f : M → CountingType L k n)
    (hχ : ∀ τ c, (χ τ).Realize (Function.update a j c) ↔ f c = τ) :
    (countingHintikkaStep.stepFormula j χ s).Realize a ↔ mapUnivProfile f = s := by
  classical
  simp only [countingHintikkaStep, mapUnivProfile, FiniteVariable.GenFormula.realize_inf,
    FiniteVariable.GenFormula.realize_iInf, FiniteVariable.CountingFormula.realize_exactly,
    FiniteVariable.GenFormula.realize_all, FiniteVariable.GenFormula.realize_iSup,
    hχ, Set.encard_ofPred, ENat.card_eq_coe_natCard, Nat.cast_inj,
    Subtype.forall, Subtype.exists, Multiset.mem_toFinset, exists_prop, exists_eq_right']
  rw [map_univ_eq_iff_card_fiber_eq]

/-- The `k`-variable counting Hintikka formula of a rank-`n` counting type of positions with placed
pebbles `S`: a counting formula of quantifier rank at most `n` with free variables in `S`,
satisfied in a finite structure exactly by the positions of that type. For `n + 1` it states the
atomic diagram and, for each pebble `j`, that every type `τ` in the multiset `T.2 j` is reached by
exactly as many moves of pebble `j` as its multiplicity, and that every move of pebble `j` reaches
a type in `T.2 j`. -/
noncomputable def countingHintikka [Finite (Σ l, L.Relations l)] {n : ℕ} (S : Set (Fin k))
    (T : CountingType L k n) : FiniteVariable.CountingFormula L k :=
  countingHintikkaStep.hintikka S T

theorem realize_countingHintikka [Finite (Σ l, L.Relations l)] [Fintype M] {n : ℕ}
    (S : Set (Fin k)) (T : CountingType L k n) (a : Fin k → M) :
    (countingHintikka S T).Realize a ↔ countingType n S a = T :=
  countingHintikkaStep.realize_hintikka mapUnivProfile realize_countingHintikkaStep S T a

theorem quantifierRank_countingHintikka_le [Finite (Σ l, L.Relations l)] {n : ℕ} (S : Set (Fin k))
    (T : CountingType L k n) : (countingHintikka S T).quantifierRank ≤ n :=
  countingHintikkaStep.quantifierRank_hintikka_le S T

theorem freeVars_countingHintikka_subset [Finite (Σ l, L.Relations l)] {n : ℕ} (S : Set (Fin k))
    (T : CountingType L k n) : ↑(countingHintikka S T).freeVars ⊆ S :=
  countingHintikkaStep.freeVars_hintikka_subset S T

/-! ### The game characterization of `C^k` -/

/-- **Bijective pebble games, hard direction.** For a language with finitely many relation symbols
and finite structures, if `a` and `b` satisfy the same `k`-variable counting formulas of quantifier
rank at most `n` with free variables in `S`, then Duplicator wins the `n`-round bijective
`k`-pebble game from `(S, a, b)`. Only the counting Hintikka formula of the type of `(S, a)` is
used. -/
theorem bijPebbleWins_of_forall_realize_iff [Finite (Σ l, L.Relations l)] [Finite M] [Finite N]
    {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : ∀ φ : FiniteVariable.CountingFormula L k, φ.quantifierRank ≤ n → ↑φ.freeVars ⊆ S →
      (φ.Realize a ↔ φ.Realize b)) : BijPebbleWins L n S a b := by
  have := Fintype.ofFinite M
  have := Fintype.ofFinite N
  exact (countingHintikkaStep.genPebbleWins_iff_forall_realize_iff mapUnivProfile mapUnivProfile
    mapUnivProfile_eq_iff_countingStep realize_countingHintikkaStep realize_countingHintikkaStep).2
    h

/-- **The game characterization of `C^k`** ([Hella1996]; [CaiFurerImmerman1992], Theorem 4.5;
[Immerman1999], Section 12.4). For a language with finitely many relation symbols and finite
structures, Duplicator wins the `n`-round bijective `k`-pebble game from `(S, a, b)` exactly when
`a` and `b` satisfy the same `k`-variable counting formulas of quantifier rank at most `n` with
free variables in `S`. -/
theorem bijPebbleWins_iff_forall_realize_iff [Finite (Σ l, L.Relations l)] [Finite M] [Finite N]
    {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} :
    BijPebbleWins L n S a b ↔ ∀ φ : FiniteVariable.CountingFormula L k, φ.quantifierRank ≤ n →
      ↑φ.freeVars ⊆ S → (φ.Realize a ↔ φ.Realize b) :=
  ⟨fun h _ hr hS => h.realize_iff hr hS, bijPebbleWins_of_forall_realize_iff⟩

/-- **The infinite bijective game and `C^k`.** For a language with finitely many relation symbols
and finite structures, Duplicator wins the infinite bijective `k`-pebble game from `(S, a, b)`
exactly when `a` and `b` satisfy the same `k`-variable counting formulas with free variables in
`S`. -/
theorem bijPebbleWinsForever_iff_forall_realize_iff [Finite (Σ l, L.Relations l)] [Finite M]
    [Finite N] {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} :
    BijPebbleWinsForever L S a b ↔ ∀ φ : FiniteVariable.CountingFormula L k,
      ↑φ.freeVars ⊆ S → (φ.Realize a ↔ φ.Realize b) := by
  have := Fintype.ofFinite M
  have := Fintype.ofFinite N
  exact countingHintikkaStep.genPebbleWinsForever_iff_forall_realize_iff mapUnivProfile
    mapUnivProfile mapUnivProfile_eq_iff_countingStep realize_countingHintikkaStep
    realize_countingHintikkaStep

end Cslib.Logic.FO
