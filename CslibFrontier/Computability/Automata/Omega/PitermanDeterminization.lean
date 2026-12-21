/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Omega.LAR
public import CslibFrontier.Init
import CslibFrontier.Computability.Automata.Omega.Konig
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Piterman Determinization of Büchi Automata to Deterministic Parity Automata

Computable formalization of Piterman's dynamic-naming Safra-tree determinization
([Piterman2006], §3, Theorem 1, pp. 255–264; [Safra1988]; [Thomas1997]) compiling any computable
finite nondeterministic Büchi automaton `A : NA.Buchi (Fin n) Symbol` over an arbitrary alphabet
`Symbol : Type u` into an equivalent computable finite deterministic max-parity ω-word automaton
`DA.Parity (Fin (pitermanNumStates n)) Symbol` (reusing `Cslib.Automata.DA.Parity` and
`DA.Parity.compl` from `CslibFrontier.Computability.Automata.Omega.LAR`).

## State-Space and Priority Bound Disclosure

Our computable encoding `RawPState n × Fin (2 * n + 2)` represents Piterman trees as unpruned flat
arrays (`size : Fin (n + 1)`, `label : Fin n → Fin n → Bool`, `parent : Fin n → Option (Fin n)`)
paired with the emitted max-parity priority, yielding ambient state count
`pitermanNumStates n = ((n + 1) * (2 ^ (n * n) * (n + 1) ^ n)) * (2 * n + 2) = 2^{Θ(n^2)}` and
`2 * n + 1` active priorities in `1 .. 2 * n + 1` (`pitermanDetParity_prio_le`). By contrast,
[Piterman2006] (LICS 2006, pp. 255–264, §3, Theorem 1) uses a compact pruned tree encoding to
achieve `2^{O(n log n)}` states (`2 n^n n!`) and `2 * n` priorities. Here the flat ambient
encoding suffices for computable ω-determinization and Rabin's tree-automaton complementation
theorem ([Thomas1997], §6.2, Theorem 6.3) while keeping transition computation and invariants
direct.

## Main definitions

* `Cslib.Automata.Omega.pitermanNumStates`: explicit flat-array ambient state-count bound
  (`2^{Θ(n^2)}`) for `pitermanDetParity` on an `n`-state Büchi automaton.
* `Cslib.Automata.Omega.pitermanDetParity`: computable Piterman determinization from
  `NA.Buchi (Fin n) Symbol` (with computable `Decidable` instances) to
  `DA.Parity (Fin (pitermanNumStates n)) Symbol`.

## Main results

* `Cslib.Automata.Omega.pitermanDetParity_prio_le`: every state of `pitermanDetParity A` has
  priority at most `2 * n + 1`.
* `Cslib.Automata.Omega.pitermanDetParity_language_eq`:
  `ωAcceptor.language (pitermanDetParity A) = ωAcceptor.language A`.

## References

* [Piterman2006]
* [Safra1988]
* [Thomas1997]
-/

assert_not_exists Complex

public section

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Cslib.Automata.ωAcceptor

namespace Cslib.Automata.Omega

universe u

/-! ### Part 1: Piterman state encoding -/

/-- Flat-array Piterman tree state on `n` NFA states: `size ≤ n` active nodes `0 .. size - 1`,
each carrying a Boolean subset `label i : Fin n → Bool` and optional parent `parent i < i`. -/
private structure RawPState (n : ℕ) where
  size : Fin (n + 1)
  label : Fin n → Fin n → Bool
  parent : Fin n → Option (Fin n)

private abbrev liftFin {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨i.val, by omega⟩

private abbrev liftIdx {n : ℕ} {s : RawPState n} (i : Fin s.size.val) : Fin (2 * n) :=
  ⟨i.val, by have := s.size.isLt; omega⟩

private def rawPStateEquivFin (n : ℕ) :
    RawPState n ≃ Fin ((n + 1) * (2 ^ (n * n) * (n + 1) ^ n)) :=
  let lblEq : (Fin n → Fin n → Bool) ≃ Fin (2 ^ (n * n)) :=
    (Equiv.curry (Fin n) (Fin n) Bool).symm.trans
      ((Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)).trans (BitString.equivFin (n * n)))
  let parEq : (Fin n → Option (Fin n)) ≃ Fin ((n + 1) ^ n) :=
    (Equiv.arrowCongr (Equiv.refl (Fin n)) (finSuccEquiv n).symm).trans finFunctionFinEquiv
  let toTuple : RawPState n ≃ Fin (n + 1) × (Fin n → Fin n → Bool) × (Fin n → Option (Fin n)) :=
    { toFun := fun s => (s.size, s.label, s.parent)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  toTuple.trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr lblEq parEq)).trans
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv))

/-- Explicit ambient state count for `pitermanDetParity` on an `n`-state nondeterministic Büchi
automaton. This uses the unpruned flat-array ambient encoding of size
`((n + 1) * (2 ^ (n * n) * (n + 1) ^ n)) * (2 * n + 2) = 2^{Θ(n^2)}` (with `2 * n + 1` active
priorities), rather than the `2^{O(n log n)}` compact encoding with `2 * n` priorities in
[Piterman2006] (LICS 2006, §3, Theorem 1, pp. 255–264). -/
@[expose] def pitermanNumStates (n : ℕ) : ℕ :=
  ((n + 1) * (2 ^ (n * n) * (n + 1) ^ n)) * (2 * n + 2)

private def pitermanStateEquivFin (n : ℕ) :
    RawPState n × Fin (2 * n + 2) ≃ Fin (pitermanNumStates n) :=
  (Equiv.prodCongr (rawPStateEquivFin n) (Equiv.refl _)).trans finProdFinEquiv

/-! ### Part 2: Computable Piterman transition step -/

private def postSet {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [∀ q a, DecidablePred (A.Tr q a)] (S : Fin n → Bool) (a : Symbol) (q' : Fin n) : Bool :=
  (List.finRange n).any fun q => S q && decide (A.Tr q a q')

@[local simp] private theorem postSet_eq_true_iff {n : ℕ} {Symbol : Type u}
    (A : NA.Buchi (Fin n) Symbol) [∀ q a, DecidablePred (A.Tr q a)]
    (S : Fin n → Bool) (a : Symbol) (q' : Fin n) :
    postSet A S a q' = true ↔ ∃ q : Fin n, S q = true ∧ A.Tr q a q' := by
  simp only [postSet, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq]

private def hasElem {n : ℕ} (S : Fin n → Bool) : Bool :=
  (List.finRange n).any S

@[local simp] private theorem hasElem_eq_true_iff {n : ℕ} (S : Fin n → Bool) :
    hasElem S = true ↔ ∃ q : Fin n, S q = true := by
  simp only [hasElem, List.any_eq_true, List.mem_finRange, true_and]

private def initRaw {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] : RawPState n :=
  if h : hasElem (fun q => decide (q ∈ A.start)) = true then
    have hpos : 0 < n := by
      obtain ⟨q, _⟩ := (hasElem_eq_true_iff _).mp h
      exact Fin.pos q
    { size := ⟨1, Nat.succ_le_succ hpos⟩
      label := fun i q => if i.val == 0 then decide (q ∈ A.start) else false
      parent := fun _ => none }
  else
    { size := ⟨0, Nat.zero_lt_succ _⟩
      label := fun _ _ => false
      parent := fun _ => none }

private def lbl1 {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : Fin (2 * n)) : Fin n → Bool :=
  let k := s.size.val
  if hj : j.val < k then
    postSet A (s.label ⟨j.val, by have := s.size.isLt; omega⟩) a
  else if hj2 : j.val < 2 * k then
    let i : Fin n := ⟨j.val - k, by have := s.size.isLt; omega⟩
    fun q' => postSet A (s.label i) a q' && decide (q' ∈ A.accept)
  else
    fun _ => false

private def par1 {n : ℕ} (s : RawPState n) (j : Fin (2 * n)) : Option (Fin (2 * n)) :=
  let k := s.size.val
  if hj : j.val < k then
    (s.parent ⟨j.val, by have := s.size.isLt; omega⟩).map liftFin
  else if hj2 : j.val < 2 * k then
    some ⟨j.val - k, by have := s.size.isLt; omega⟩
  else
    none

private def lbl2Aux {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : ℕ) : Fin n → Bool :=
  if hj : j < 2 * n then
    match par1 s ⟨j, hj⟩ with
    | none => lbl1 A s a ⟨j, hj⟩
    | some p =>
      if _hp : p.val < j then
        fun q =>
          lbl1 A s a ⟨j, hj⟩ q &&
          lbl2Aux A s a p.val q &&
          (List.finRange j).all fun j' =>
            if par1 s ⟨j'.val, by omega⟩ == some p then !lbl2Aux A s a j'.val q else true
      else fun _ => false
  else fun _ => false
termination_by j

private def lbl2 {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : Fin (2 * n)) : Fin n → Bool :=
  lbl2Aux A s a j.val

private def isGreen {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : Fin (2 * n)) : Bool :=
  decide (j.val < s.size.val) && hasElem (lbl2 A s a j) &&
    (List.finRange n).all fun q =>
      !lbl2 A s a j q ||
        (List.finRange (2 * n)).any fun c =>
          decide (c.val < 2 * s.size.val) && (par1 s c == some j) && lbl2 A s a c q

private def hasGreenAncAux {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : ℕ) : Bool :=
  if hj : j < 2 * n then
    match par1 s ⟨j, hj⟩ with
    | none => false
    | some p =>
      if _hp : p.val < j then
        isGreen A s a p || hasGreenAncAux A s a p.val
      else false
  else false
termination_by j

private def hasGreenAnc {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : Fin (2 * n)) : Bool :=
  hasGreenAncAux A s a j.val

private def survives {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (j : Fin (2 * n)) : Bool :=
  decide (j.val < 2 * s.size.val) && hasElem (lbl2 A s a j) && !hasGreenAnc A s a j

private def survList {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : List (Fin (2 * n)) :=
  (List.finRange (2 * n)).filter (survives A s a)

private def firstRed {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : ℕ :=
  match (List.finRange s.size.val).find? fun i => !survives A s a (liftIdx i) with
  | some i => i.val
  | none => n

private def firstGreen {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : ℕ :=
  match (List.finRange s.size.val).find? fun i =>
      survives A s a (liftIdx i) && isGreen A s a (liftIdx i) with
  | some i => i.val
  | none => n

private def minPrioStep {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : ℕ :=
  let e := firstRed A s a
  let f := firstGreen A s a
  if f < e then 2 * f + 2 else if e < s.size.val then 2 * e + 1 else 2 * n + 1

private theorem firstRed_le {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : firstRed A s a ≤ n := by
  unfold firstRed
  split <;> grind

private theorem firstGreen_le {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : firstGreen A s a ≤ n := by
  unfold firstGreen
  split <;> grind

private theorem minPrioStep_bounds {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) :
    1 ≤ minPrioStep A s a ∧ minPrioStep A s a ≤ 2 * n + 1 := by
  unfold minPrioStep
  dsimp only
  have := firstRed_le A s a
  have := firstGreen_le A s a
  split_ifs <;> grind

private def indexIn {n : ℕ} (S : List (Fin (2 * n))) (x : Fin (2 * n)) : Option (Fin n) :=
  match S.idxOf? x with
  | some pos => if h : pos < n then some ⟨pos, h⟩ else none
  | none => none

private def stepRaw {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) : RawPState n × Fin (2 * n + 2) :=
  let S := survList A s a
  let newSize : Fin (n + 1) :=
    if h : S.length ≤ n then ⟨S.length, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ n⟩
  let newLabel : Fin n → Fin n → Bool := fun idx =>
    if h : idx.val < S.length then lbl2 A s a S[idx.val] else fun _ => false
  let newParent : Fin n → Option (Fin n) := fun idx =>
    if h : idx.val < S.length then (par1 s S[idx.val]).bind (indexIn S) else none
  let mp := minPrioStep A s a
  have hbd := minPrioStep_bounds A s a
  let maxP : Fin (2 * n + 2) := ⟨2 * n + 2 - mp, by omega⟩
  (⟨newSize, newLabel, newParent⟩, maxP)

/-- **Computable Piterman determinization** ([Piterman2006], LICS 2006, §3, Theorem 1,
pp. 255–264): compiles any computable finite nondeterministic Büchi automaton
`A : NA.Buchi (Fin n) Symbol` over an arbitrary alphabet `Symbol : Type u` into an equivalent
computable finite deterministic max-parity ω-word automaton
`DA.Parity (Fin (pitermanNumStates n)) Symbol`.

Uses the unpruned flat-array ambient encoding of size `pitermanNumStates n = 2^{Θ(n^2)}` and
`2 * n + 1` active priorities in `1 .. 2 * n + 1` on reachable states; every state has priority
`≤ 2 * n + 1` (see `pitermanDetParity_prio_le`), in contrast with the `2^{O(n log n)}`-state,
`2 * n`-priority compact representation of [Piterman2006]. -/
def pitermanDetParity {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] :
    DA.Parity (Fin (pitermanNumStates n)) Symbol :=
  let eqv := pitermanStateEquivFin n
  { tr := fun st a =>
      let (raw, _) := eqv.symm st
      eqv (stepRaw A raw a)
    start := eqv (initRaw A, ⟨1, by omega⟩)
    prio := fun st => (eqv.symm st).2.val }

/-- Every state of `pitermanDetParity A` has priority at most `2 * n + 1`. -/
theorem pitermanDetParity_prio_le {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] (st : Fin (pitermanNumStates n)) :
    (pitermanDetParity A).prio st ≤ 2 * n + 1 :=
  Nat.lt_succ_iff.mp ((pitermanStateEquivFin n).symm st).2.isLt

/-! ### Part 3: Structural invariants of `stepRaw` -/

private structure PStateInv {n : ℕ} (s : RawPState n) : Prop where
  nonempty : ∀ i : Fin n, i.val < s.size.val → ∃ q : Fin n, s.label i q = true
  inactive_lbl : ∀ i : Fin n, s.size.val ≤ i.val → ∀ q, s.label i q = false
  inactive_par : ∀ i : Fin n, s.size.val ≤ i.val → s.parent i = none
  parent_lt : ∀ i p : Fin n, s.parent i = some p → p.val < i.val
  parent_sub : ∀ i p : Fin n, s.parent i = some p → ∀ q, s.label i q = true → s.label p q = true
  sib_disj : ∀ i j p : Fin n, i.val < j.val → s.parent i = some p → s.parent j = some p →
    ∀ q, ¬ (s.label i q = true ∧ s.label j q = true)
  root_parent : ∀ i : Fin n, i.val < s.size.val → (s.parent i = none ↔ i.val = 0)

private theorem initRaw_inv {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] : PStateInv (initRaw A) := by
  unfold initRaw
  split_ifs with h
  · obtain ⟨q₀, hq₀⟩ := (hasElem_eq_true_iff _).mp h
    exact ⟨fun i hi => ⟨q₀, by simp [show i.val = 0 by dsimp only at hi; omega, hq₀]⟩,
      fun i hi _ => by simp [show i.val ≠ 0 by dsimp only at hi; omega],
      fun _ _ => rfl, fun _ _ hp => (by cases hp), fun _ _ hp => (by cases hp),
      fun _ _ _ _ hp => (by cases hp),
      fun i hi => ⟨fun _ => by dsimp only at hi; omega, fun _ => rfl⟩⟩
  · exact ⟨fun _ hi => by dsimp only at hi; omega, fun _ _ _ => rfl, fun _ _ => rfl,
      fun _ _ hp => (by cases hp), fun _ _ hp => (by cases hp),
      fun _ _ _ _ hp => (by cases hp), fun _ hi => by dsimp only at hi; omega⟩

private theorem par1_lt {n : ℕ} {s : RawPState n} (hs : PStateInv s)
    {j p : Fin (2 * n)} (hp : par1 s j = some p) :
    p.val < j.val ∧ j.val < 2 * s.size.val ∧ p.val < s.size.val := by
  unfold par1 at hp
  dsimp only at hp
  split_ifs at hp with h1 h2
  · obtain ⟨p₀, hp₀, rfl⟩ := Option.map_eq_some_iff.mp hp
    have := hs.parent_lt _ _ hp₀
    grind
  · have := congrArg Fin.val (Option.some.inj hp)
    grind

private theorem par1_none_iff {n : ℕ} {s : RawPState n} (hs : PStateInv s)
    {j : Fin (2 * n)} (hj : j.val < 2 * s.size.val) :
    par1 s j = none ↔ j.val = 0 := by
  unfold par1
  dsimp only
  split_ifs with h1
  · exact Option.map_eq_none_iff.trans (hs.root_parent ⟨j.val, by have := s.size.isLt; omega⟩ h1)
  · exact ⟨False.elim, fun h => by omega⟩

private theorem lbl1_of_par1_some {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (a : Symbol) {j : Fin (2 * n)} {v q' : Fin n}
    (hpar : par1 s j = some (liftFin v)) (h1 : lbl1 A s a j q' = true) :
    (∃ c : Fin n, s.parent c = some v ∧ ∃ q, s.label c q = true ∧ A.Tr q a q') ∨
    (∃ q, s.label v q = true ∧ A.Tr q a q' ∧ q' ∈ A.accept) := by
  unfold par1 at hpar
  unfold lbl1 at h1
  dsimp only at hpar h1
  split_ifs at hpar h1 with hj1 hj2
  · obtain ⟨p₀, hp₀, hp₀_eq⟩ := Option.map_eq_some_iff.mp hpar
    have : p₀ = v := Fin.ext (congrArg (Fin.val (n := 2 * n)) hp₀_eq)
    exact Or.inl ⟨⟨j.val, by have := s.size.isLt; omega⟩, this ▸ hp₀, by simpa using h1⟩
  · have hsub : (⟨j.val - s.size.val, by have := s.size.isLt; omega⟩ : Fin n) = v :=
      Fin.ext (congrArg (Fin.val (n := 2 * n)) (Option.some.inj hpar))
    simp only [hsub, Bool.and_eq_true, decide_eq_true_eq, postSet_eq_true_iff] at h1
    obtain ⟨⟨q, hq, htr⟩, hacc⟩ := h1
    exact Or.inr ⟨q, hq, htr, hacc⟩

private theorem lbl2_eq_of_par1_none {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (a : Symbol) {j : Fin (2 * n)} (hp : par1 s j = none) :
    lbl2 A s a j = lbl1 A s a j := by
  unfold lbl2
  rw [lbl2Aux]
  simp only [j.isLt, ↓reduceDIte, Fin.eta, hp]

private theorem lbl2_eq_true_iff_of_par1_some {n : ℕ} {Symbol : Type u}
    (A : NA.Buchi (Fin n) Symbol) [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {s : RawPState n} (hs : PStateInv s) (a : Symbol)
    {j p : Fin (2 * n)} (hp : par1 s j = some p) (q : Fin n) :
    lbl2 A s a j q = true ↔
      lbl1 A s a j q = true ∧ lbl2 A s a p q = true ∧
      ∀ j' : Fin (2 * n), j'.val < j.val → par1 s j' = some p → lbl2 A s a j' q = false := by
  have hlt : p.val < j.val := (par1_lt hs hp).1
  unfold lbl2
  conv_lhs => rw [lbl2Aux]
  simp only [j.isLt, ↓reduceDIte, Fin.eta, hp, hlt, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies]
  constructor
  · rintro ⟨⟨h1, h2⟩, hall⟩
    refine ⟨h1, h2, fun j' hj' hp' => ?_⟩
    have := hall ⟨j'.val, hj'⟩
    simp_all
  · rintro ⟨h1, h2, hall⟩
    refine ⟨⟨h1, h2⟩, fun j' => ?_⟩
    split_ifs with hp'
    · simpa using hall ⟨j'.val, by omega⟩ j'.isLt (beq_iff_eq.mp hp')
    · rfl

private theorem lbl2_sub_lbl1 {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {j : Fin (2 * n)} {q : Fin n}
    (h : lbl2 A s a j q = true) : lbl1 A s a j q = true := by
  cases hp : par1 s j with
  | none => rwa [lbl2_eq_of_par1_none A a hp] at h
  | some p => exact ((lbl2_eq_true_iff_of_par1_some A hs a hp q).mp h).1

private theorem lbl2_sub_parent {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {j p : Fin (2 * n)}
    (hp : par1 s j = some p) {q : Fin n} (h : lbl2 A s a j q = true) :
    lbl2 A s a p q = true :=
  ((lbl2_eq_true_iff_of_par1_some A hs a hp q).mp h).2.1

private theorem lbl2_sib_disj {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {j₁ j₂ p : Fin (2 * n)}
    (hlt : j₁.val < j₂.val) (hp₁ : par1 s j₁ = some p) (hp₂ : par1 s j₂ = some p) (q : Fin n) :
    ¬ (lbl2 A s a j₁ q = true ∧ lbl2 A s a j₂ q = true) := fun ⟨h1, h2⟩ => by
  have hf := ((lbl2_eq_true_iff_of_par1_some A hs a hp₂ q).mp h2).2.2 j₁ hlt hp₁
  simp_all

private theorem lbl2_least_child {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {p j : Fin (2 * n)} {q : Fin n}
    (hpq : lbl2 A s a p q = true) (hpj : par1 s j = some p) (hj1 : lbl1 A s a j q = true) :
    ∃ c : Fin (2 * n), c.val ≤ j.val ∧ par1 s c = some p ∧ lbl2 A s a c q = true := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < 2 * n, par1 s ⟨m, hm⟩ = some p ∧ lbl1 A s a ⟨m, hm⟩ q = true :=
    ⟨j.val, j.isLt, hpj, hj1⟩
  obtain ⟨hm, hpm, h1m⟩ := Nat.find_spec hex
  refine ⟨⟨Nat.find hex, hm⟩, Nat.find_min' hex ⟨j.isLt, hpj, hj1⟩, hpm,
    (lbl2_eq_true_iff_of_par1_some A hs a hpm q).mpr ⟨h1m, hpq, fun j' hj' hp' =>
      Bool.eq_false_iff.mpr fun h => Nat.find_min hex hj' ⟨j'.isLt, hp', lbl2_sub_lbl1 A hs a h⟩⟩⟩

private theorem hasGreenAnc_eq_of_par1_none {n : ℕ} {Symbol : Type u}
    (A : NA.Buchi (Fin n) Symbol) [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {s : RawPState n} (a : Symbol) {j : Fin (2 * n)}
    (hp : par1 s j = none) : hasGreenAnc A s a j = false := by
  unfold hasGreenAnc
  rw [hasGreenAncAux]
  simp only [j.isLt, ↓reduceDIte, Fin.eta, hp]

private theorem hasGreenAnc_eq_of_par1_some {n : ℕ} {Symbol : Type u}
    (A : NA.Buchi (Fin n) Symbol) [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {s : RawPState n} (hs : PStateInv s) (a : Symbol)
    {j p : Fin (2 * n)} (hp : par1 s j = some p) :
    hasGreenAnc A s a j = (isGreen A s a p || hasGreenAnc A s a p) := by
  unfold hasGreenAnc
  conv_lhs => rw [hasGreenAncAux]
  simp only [j.isLt, ↓reduceDIte, Fin.eta, hp, (par1_lt hs hp).1]

private theorem isGreen_eq_true_iff {n : ℕ} {Symbol : Type u}
    (A : NA.Buchi (Fin n) Symbol) [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {s : RawPState n} {a : Symbol} {j : Fin (2 * n)} :
    isGreen A s a j = true ↔
      j.val < s.size.val ∧ (∃ q, lbl2 A s a j q = true) ∧
      ∀ q, lbl2 A s a j q = true →
        ∃ c : Fin (2 * n), c.val < 2 * s.size.val ∧ par1 s c = some j ∧ lbl2 A s a c q = true := by
  simp [isGreen, Bool.or_eq_true, imp_iff_not_or, and_assoc]

private theorem survives_eq_true_iff {n : ℕ} {Symbol : Type u}
    (A : NA.Buchi (Fin n) Symbol) [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {s : RawPState n} {a : Symbol} {j : Fin (2 * n)} :
    survives A s a j = true ↔
      j.val < 2 * s.size.val ∧ (∃ q, lbl2 A s a j q = true) ∧ hasGreenAnc A s a j = false := by
  simp [survives, and_assoc]

private theorem survives_parent {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {j p : Fin (2 * n)}
    (hj : survives A s a j = true) (hp : par1 s j = some p) :
    survives A s a p = true ∧ isGreen A s a p = false := by
  obtain ⟨hjlt, ⟨q, hq⟩, hno⟩ := (survives_eq_true_iff A).mp hj
  rw [hasGreenAnc_eq_of_par1_some A hs a hp, Bool.or_eq_false_iff] at hno
  exact ⟨(survives_eq_true_iff A).mpr
    ⟨by have := (par1_lt hs hp).1; omega, ⟨q, lbl2_sub_parent A hs a hp hq⟩, hno.2⟩, hno.1⟩

private theorem survives_zero_of_survives {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) :
    ∀ (m : ℕ) (hm : m < 2 * n), survives A s a ⟨m, hm⟩ = true →
      survives A s a ⟨0, by omega⟩ = true := fun m => by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hms
    by_cases hm0 : m = 0
    · exact hm0 ▸ hms
    · have hne : par1 s ⟨m, hm⟩ ≠ none :=
        fun hn => hm0 ((par1_none_iff hs ((survives_eq_true_iff A).mp hms).1).mp hn)
      obtain ⟨pm, hpm⟩ := Option.ne_none_iff_exists'.mp hne
      exact ih pm.val (par1_lt hs hpm).1 pm.isLt (survives_parent A hs a hms hpm).1

/-- Proper ancestor relation along `par1`. -/
private inductive IsPar1Anc {n : ℕ} (s : RawPState n) : Fin (2 * n) → Fin (2 * n) → Prop where
  | parent {p c : Fin (2 * n)} (hp : par1 s c = some p) : IsPar1Anc s p c
  | trans {a p c : Fin (2 * n)} (ha : IsPar1Anc s a p) (hp : par1 s c = some p) : IsPar1Anc s a c

private theorem isPar1Anc_first_child {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {u v : Fin (2 * n)} (hanc : IsPar1Anc s u v) :
    ∃ c : Fin (2 * n), par1 s c = some u ∧ c.val ≤ v.val ∧
      (survives A s a v = true → survives A s a c = true) ∧
      (∀ q, lbl2 A s a v q = true → lbl2 A s a c q = true) := by
  induction hanc with
  | parent hp => exact ⟨_, hp, le_rfl, id, fun _ h => h⟩
  | trans _ hp ih =>
    obtain ⟨c, hc, hcle, hcsurv, hclbl⟩ := ih
    exact ⟨c, hc, le_trans hcle (le_of_lt (par1_lt hs hp).1),
      fun hv => hcsurv (survives_parent A hs a hv hp).1,
      fun q hq => hclbl q (lbl2_sub_parent A hs a hp hq)⟩

private theorem isPar1Anc_of_lt_shared_lbl2 {n : ℕ} {Symbol : Type u}
    (A : NA.Buchi (Fin n) Symbol) [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {s : RawPState n} (hs : PStateInv s) (a : Symbol)
    (q : Fin n) :
    ∀ (m : ℕ) (j₁ j₂ : Fin (2 * n)),
      j₂.val = m → j₁.val < j₂.val → j₂.val < 2 * s.size.val →
      lbl2 A s a j₁ q = true → lbl2 A s a j₂ q = true → IsPar1Anc s j₁ j₂ := fun m => by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j₁ j₂ hm hlt hj2 h1 h2
    obtain ⟨p₂, hp₂⟩ := Option.ne_none_iff_exists'.mp
      fun hn => (show j₂.val ≠ 0 by omega) ((par1_none_iff hs hj2).mp hn)
    have hp₂_lt := (par1_lt hs hp₂).1
    have hp₂_lbl := lbl2_sub_parent A hs a hp₂ h2
    rcases lt_trichotomy j₁.val p₂.val with hlt1 | heq1 | hgt1
    · exact IsPar1Anc.trans (ih p₂.val (by omega) j₁ p₂ rfl hlt1 (by omega) h1 hp₂_lbl) hp₂
    · exact Fin.ext heq1.symm ▸ IsPar1Anc.parent hp₂
    · obtain ⟨c, hcp, hcle, _, hclbl⟩ :=
        isPar1Anc_first_child A hs a (ih j₁.val (by omega) p₂ j₁ rfl hgt1 (by omega) hp₂_lbl h1)
      exact absurd ⟨hclbl q h1, h2⟩ (lbl2_sib_disj A hs a (by omega) hcp hp₂ q)

private theorem survList_mem_iff {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (x : Fin (2 * n)) :
    x ∈ survList A s a ↔ survives A s a x = true := by
  simp only [survList, List.mem_filter, List.mem_finRange, true_and]

private theorem survList_length_le {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) :
    (survList A s a).length ≤ n := by
  classical
  have hpriv (j : Fin (2 * n)) (hj : survives A s a j = true) :
      ∃ q : Fin n, lbl2 A s a j q = true ∧
        ∀ c : Fin (2 * n), survives A s a c = true → par1 s c = some j →
          lbl2 A s a c q = false := by
    obtain ⟨_, ⟨q, hq⟩, _⟩ := (survives_eq_true_iff A).mp hj
    by_cases hgr : isGreen A s a j = true
    · exact ⟨q, hq, fun c hc hpc => absurd hgr (by simp [(survives_parent A hs a hc hpc).2])⟩
    · by_cases hjk : j.val < s.size.val
      · simp only [isGreen_eq_true_iff, hjk, true_and, not_and, not_forall, not_exists] at hgr
        obtain ⟨q', hq', hnoc⟩ := hgr ⟨q, hq⟩
        exact ⟨q', hq', fun c hc hpc => Bool.eq_false_iff.mpr fun h =>
          hnoc c ((survives_eq_true_iff A).mp hc).1 hpc h⟩
      · exact ⟨q, hq, fun c _ hpc => (hjk (par1_lt hs hpc).2.2).elim⟩
  let S := survList A s a
  let pick : {j // j ∈ S} → Fin n := fun x =>
    (hpriv x.val ((survList_mem_iff A s a x.val).mp x.property)).choose
  have hpick_inj : Function.Injective pick := fun x y hxy => by
    by_contra hne
    wlog hlt : x.val.val < y.val.val generalizing x y
    · exact this y x hxy.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) fun h => hne (Subtype.ext (Fin.ext h.symm)))
    have hx := (hpriv x.val ((survList_mem_iff A s a x.val).mp x.property)).choose_spec
    have hy := (hpriv y.val ((survList_mem_iff A s a y.val).mp y.property)).choose_spec
    have hys := (survList_mem_iff A s a y.val).mp y.property
    have hanc := isPar1Anc_of_lt_shared_lbl2 A hs a (pick x) y.val.val x.val y.val rfl hlt
      ((survives_eq_true_iff A).mp hys).1 hx.1 (hxy ▸ hy.1)
    obtain ⟨c, hcp, _, hcsurv, hclbl⟩ := isPar1Anc_first_child A hs a hanc
    have hf := hx.2 c (hcsurv hys) hcp
    rw [hclbl (pick x) (hxy ▸ hy.1)] at hf
    exact Bool.noConfusion hf
  have hcard : S.length = Fintype.card {j // j ∈ S} := by
    have hnodup : S.Nodup := (List.nodup_finRange (2 * n)).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    exact (Fintype.card_of_subtype S.toFinset fun _ => List.mem_toFinset).symm
  exact hcard.trans_le ((Fintype.card_le_of_injective pick hpick_inj).trans_eq (Fintype.card_fin n))

private theorem survList_getElem_lt {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) {i j : ℕ}
    (hi : i < (survList A s a).length) (hj : j < (survList A s a).length) (hij : i < j) :
    (survList A s a)[i].val < (survList A s a)[j].val := by
  have hpw : (List.finRange (2 * n)).Pairwise (fun x y => x.val < y.val) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa using h
  exact (List.pairwise_iff_getElem.mp (hpw.filter _)) i j hi hj hij

private theorem survList_getElem_add_le {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) {i j : ℕ} (hij : i ≤ j)
    (hj : j < (survList A s a).length) :
    (survList A s a)[i].val + (j - i) ≤ (survList A s a)[j].val := by
  induction j with
  | zero => grind
  | succ j ih =>
    by_cases heq : i = j + 1
    · grind
    · have := survList_getElem_lt A s a (by omega) hj (Nat.lt_succ_self j)
      have := ih (by omega) (by omega)
      omega

private theorem survList_getElem_ge_index {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) (i : ℕ) (hi : i < (survList A s a).length) :
    i ≤ (survList A s a)[i].val := by
  have := survList_getElem_add_le A s a (Nat.zero_le i) hi
  omega

private theorem survives_of_survList_le {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    (s : RawPState n) (a : Symbol) {i : ℕ} (hi : i < (survList A s a).length)
    (hle : (survList A s a)[i].val ≤ i) {m : Fin (2 * n)} (hm : m.val ≤ i) :
    survives A s a m = true := by
  have := survList_getElem_add_le A s a (Nat.zero_le m.val) (lt_of_le_of_lt hm hi)
  have := survList_getElem_add_le A s a hm hi
  have hget : (survList A s a)[m.val]'(lt_of_le_of_lt hm hi) = m := Fin.ext (by omega)
  exact (survList_mem_iff A s a m).mp (hget ▸ List.getElem_mem (lt_of_le_of_lt hm hi))

private theorem indexIn_getElem {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol)
    {idx : ℕ} (hidx : idx < (survList A s a).length) :
    indexIn (survList A s a) (survList A s a)[idx] =
      some ⟨idx, lt_of_lt_of_le hidx (survList_length_le A hs a)⟩ := by
  have hpos : (survList A s a).idxOf? (survList A s a)[idx] = some idx :=
    List.idxOf?_eq_some_iff.mpr ⟨hidx, rfl, fun j hj hEq => Nat.ne_of_lt hj
      ((List.Nodup.getElem_inj_iff ((List.nodup_finRange _).filter _)).mp hEq)⟩
  simp only [indexIn, hpos, lt_of_lt_of_le hidx (survList_length_le A hs a), ↓reduceDIte]

private theorem indexIn_eq_some_iff {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) (x : Fin (2 * n)) (idx : Fin n) :
    indexIn (survList A s a) x = some idx ↔
      ∃ h : idx.val < (survList A s a).length, (survList A s a)[idx.val] = x := by
  constructor
  · intro h
    unfold indexIn at h
    cases hidx : (survList A s a).idxOf? x with
    | none => simp [hidx] at h
    | some pos =>
      simp only [hidx] at h
      split_ifs at h with hlt
      · obtain ⟨hpos_lt, hget, _⟩ := List.idxOf?_eq_some_iff.mp hidx
        have : pos = idx.val := congrArg Fin.val (Option.some.inj h)
        exact this ▸ ⟨hpos_lt, hget⟩
  · rintro ⟨h, rfl⟩
    exact indexIn_getElem A hs a h

private theorem stepRaw_parent_eq_some_iff {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) (i p : Fin n) :
    (stepRaw A s a).1.parent i = some p ↔
      ∃ (hi : i.val < (survList A s a).length) (hp : p.val < (survList A s a).length),
        par1 s (survList A s a)[i.val] = some (survList A s a)[p.val] := by
  dsimp only [stepRaw]
  constructor
  · intro h
    split_ifs at h with hi
    · cases hpi : par1 s (survList A s a)[i.val] with
      | none => simp [hpi] at h
      | some pj =>
        rw [hpi, Option.bind_some, indexIn_eq_some_iff A hs a] at h
        obtain ⟨hp, hget⟩ := h
        exact ⟨hi, hp, hget ▸ hpi⟩
  · rintro ⟨hi, hp, hpi⟩
    rw [dite_eq_left hi, hpi, Option.bind_some, indexIn_getElem A hs a hp]

private theorem stepRaw_inv {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) :
    PStateInv (stepRaw A s a).1 := by
  have hsize : (stepRaw A s a).1.size.val = (survList A s a).length := by
    simp only [stepRaw, survList_length_le A hs a, ↓reduceDIte]
  refine ⟨?_, fun i hi q => by simp [stepRaw, show ¬ i.val < (survList A s a).length by omega],
    fun i hi => by simp [stepRaw, show ¬ i.val < (survList A s a).length by omega], ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hsize] at hi
    simpa [stepRaw, hi] using
      ((survives_eq_true_iff A).mp ((survList_mem_iff A s a _).mp (List.getElem_mem hi))).2.1
  · intro i p hp
    obtain ⟨hi, hp_lt, hpi⟩ := (stepRaw_parent_eq_some_iff A hs a i p).mp hp
    by_contra hge
    have := (par1_lt hs hpi).1
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · grind
    · grind [survList_getElem_lt A s a hi hp_lt hgt]
  · intro i p hp q hq
    obtain ⟨hi, hp_lt, hpi⟩ := (stepRaw_parent_eq_some_iff A hs a i p).mp hp
    simpa [stepRaw, hp_lt] using lbl2_sub_parent A hs a hpi (by simpa [stepRaw, hi] using hq)
  · intro i j p hij hpi hpj q ⟨hiq, hjq⟩
    obtain ⟨hi, _, hpi'⟩ := (stepRaw_parent_eq_some_iff A hs a i p).mp hpi
    obtain ⟨hj, _, hpj'⟩ := (stepRaw_parent_eq_some_iff A hs a j p).mp hpj
    exact lbl2_sib_disj A hs a (survList_getElem_lt A s a hi hj hij) hpi' hpj' q
      ⟨by simpa [stepRaw, hi] using hiq, by simpa [stepRaw, hj] using hjq⟩
  · intro i hi
    rw [hsize] at hi
    have hsurv := (survList_mem_iff A s a _).mp (List.getElem_mem hi)
    have hlt2k := ((survives_eq_true_iff A).mp hsurv).1
    simp only [stepRaw, hi, ↓reduceDIte]
    constructor
    · intro hnone
      cases hpi : par1 s (survList A s a)[i.val] with
      | none => grind [par1_none_iff hs hlt2k, survList_getElem_ge_index A s a i.val hi]
      | some pj =>
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem
          ((survList_mem_iff A s a pj).mpr (survives_parent A hs a hsurv hpi).1)
        simp [hpi, ← hget, indexIn_getElem A hs a hidx] at hnone
    · intro hi0
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem
        ((survList_mem_iff A s a _).mpr (survives_zero_of_survives A hs a _ _ hsurv))
      have hget_i : (survList A s a)[i.val] = ⟨0, by omega⟩ := by
        have hidx0 : idx = 0 := by grind [survList_getElem_ge_index A s a idx hidx]
        simpa only [hi0, hidx0] using hget
      rw [hget_i, (par1_none_iff hs (hget_i ▸ hlt2k)).mpr rfl]
      rfl

/-! ### Part 4: Priority-step characterization and run invariants -/

private def rawRun {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] (w : ωSequence Symbol) : ℕ → RawPState n
  | 0 => initRaw A
  | t + 1 => (stepRaw A (rawRun A w t) (w t)).1

private theorem rawRun_inv {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] (w : ωSequence Symbol) :
    ∀ t : ℕ, PStateInv (rawRun A w t)
  | 0 => initRaw_inv A
  | t + 1 => stepRaw_inv A (rawRun_inv A w t) (w t)

private theorem detRun_eq_rawRun {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] (w : ωSequence Symbol) :
    ∀ t : ℕ,
      (pitermanStateEquivFin n).symm ((pitermanDetParity A).run w t) =
        match t with
        | 0 => (initRaw A, ⟨1, by omega⟩)
        | k + 1 => stepRaw A (rawRun A w k) (w k)
  | 0 => (pitermanStateEquivFin n).symm_apply_apply _
  | k + 1 => by
    change (pitermanStateEquivFin n).symm ((pitermanStateEquivFin n)
      (stepRaw A ((pitermanStateEquivFin n).symm ((pitermanDetParity A).run w k)).1 (w k))) = _
    rw [(pitermanStateEquivFin n).symm_apply_apply, detRun_eq_rawRun A w k]
    cases k <;> rfl

private theorem detRun_prio_succ {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] (w : ωSequence Symbol) (t : ℕ) :
    (pitermanDetParity A).prio ((pitermanDetParity A).run w (t + 1)) =
      2 * n + 2 - minPrioStep A (rawRun A w t) (w t) :=
  congrArg (fun p => p.2.val) (detRun_eq_rawRun A w (t + 1))

private theorem exists_limInf_minPrioStep {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] (w : ωSequence Symbol) :
    ∃ m : ℕ, 1 ≤ m ∧ (∃ᶠ t in atTop, minPrioStep A (rawRun A w t) (w t) = m) ∧
      (∀ᶠ t in atTop, m ≤ minPrioStep A (rawRun A w t) (w t)) ∧
      (w ∈ ωAcceptor.language (pitermanDetParity A) ↔ Even m) := by
  have hprio t : (pitermanDetParity A).prio ((pitermanDetParity A).run w (t + 1)) +
      minPrioStep A (rawRun A w t) (w t) = 2 * n + 2 := by
    rw [detRun_prio_succ]
    have := minPrioStep_bounds A (rawRun A w t) (w t)
    omega
  have hshift {c : ℕ} (hc : c ≤ 1) {p : ℕ} (hp : Even p)
      (hinf : ∃ᶠ t in atTop, (pitermanDetParity A).prio ((pitermanDetParity A).run w t) + c = p)
      (hbd : ∀ᶠ t in atTop, (pitermanDetParity A).prio ((pitermanDetParity A).run w t) + c ≤ p) :
      ∃ m : ℕ, 1 ≤ m ∧ (∃ᶠ t in atTop, minPrioStep A (rawRun A w t) (w t) = m) ∧
        (∀ᶠ t in atTop, m ≤ minPrioStep A (rawRun A w t) (w t)) ∧ (Even m ↔ c = 0) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hbd
    obtain ⟨t₀, ht₀, hpt₀⟩ := frequently_atTop.mp hinf (N + 1)
    have h0 : (pitermanDetParity A).prio ((pitermanDetParity A).run w t₀) +
        minPrioStep A (rawRun A w (t₀ - 1)) (w (t₀ - 1)) = 2 * n + 2 :=
      Nat.sub_add_cancel (by omega : 1 ≤ t₀) ▸ hprio (t₀ - 1)
    have hb0 := minPrioStep_bounds A (rawRun A w (t₀ - 1)) (w (t₀ - 1))
    refine ⟨2 * n + 2 + c - p, by omega, frequently_atTop.mpr fun M => by
      obtain ⟨t, ht, hpt⟩ := frequently_atTop.mp hinf (M + 1)
      have ht' : (pitermanDetParity A).prio ((pitermanDetParity A).run w t) +
          minPrioStep A (rawRun A w (t - 1)) (w (t - 1)) = 2 * n + 2 :=
        Nat.sub_add_cancel (by omega : 1 ≤ t) ▸ hprio (t - 1)
      exact ⟨t - 1, by omega, by omega⟩,
      eventually_atTop.mpr ⟨N, fun t ht => by
        have := hN (t + 1) (by omega)
        have := hprio t
        omega⟩, by
      obtain ⟨q, rfl⟩ := hp
      exact ⟨fun ⟨k, hk⟩ => by omega, fun hc0 => ⟨n + 1 - q, by omega⟩⟩⟩
  by_cases hacc : w ∈ ωAcceptor.language (pitermanDetParity A)
  · have ⟨p, hp, hinf, hbd⟩ := hacc
    obtain ⟨m, hpos, h1, h2, hev⟩ := hshift (c := 0) (Nat.zero_le 1) hp
      (hinf.mono fun _ ht => (Nat.add_zero _).trans ht)
      (hbd.mono fun _ ht => (Nat.add_zero _).trans_le ht)
    exact ⟨m, hpos, h1, h2, ⟨fun _ => hev.mpr rfl, fun _ => hacc⟩⟩
  · have ⟨p, hp, hinf, hbd⟩ : w ∈ ωAcceptor.language (pitermanDetParity A).compl := by
      rwa [DA.Parity.compl_language_eq, ωLanguage.mem_compl]
    obtain ⟨m, hpos, h1, h2, hev⟩ := hshift (c := 1) le_rfl hp hinf hbd
    exact ⟨m, hpos, h1, h2, ⟨fun h => (hacc h).elim, fun h => absurd (hev.mp h) (by decide)⟩⟩

private theorem find?_finRange_le {k : ℕ} (p : Fin k → Bool) {i j : Fin k}
    (hfind : (List.finRange k).find? p = some j) (hi : p i = true) :
    j.val ≤ i.val := by
  obtain ⟨_, idx, hidx, hget, hprev⟩ := List.find?_eq_some_iff_getElem.mp hfind
  have hj_eq : j.val = idx := by simpa using (congrArg Fin.val hget).symm
  by_contra hgt
  have hfalse := hprev i.val (by omega)
  simp only [List.getElem_finRange] at hfalse
  have : Fin.cast List.length_finRange ⟨i.val, lt_trans (by omega : i.val < idx) hidx⟩ = i :=
    Fin.ext rfl
  simp_all

private theorem lt_firstRed_of_survives {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} {a : Symbol} {v : Fin n}
    (hsu : ∀ i : Fin s.size.val, i.val ≤ v.val → survives A s a (liftIdx i) = true) :
    v.val < firstRed A s a := by
  unfold firstRed
  cases hro : (List.finRange s.size.val).find? _ with
  | none => exact v.isLt
  | some j =>
    dsimp only
    by_contra hle
    have hjs := hsu j (by omega)
    have hred := List.find?_some hro
    rw [hjs] at hred
    exact Bool.noConfusion hred

private theorem firstRed_le_of_not_survives {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} {a : Symbol} {i : Fin s.size.val}
    (hnot : survives A s a (liftIdx i) = false) : firstRed A s a ≤ i.val := by
  unfold firstRed
  cases hro : (List.finRange s.size.val).find? _ with
  | none => exact absurd (by simp [hnot]) (List.find?_eq_none.mp hro i (List.mem_finRange i))
  | some j => exact find?_finRange_le _ hro (by simp [hnot])

private theorem firstGreen_le_of_isGreen {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} {a : Symbol} {i : Fin s.size.val}
    (hsu : survives A s a (liftIdx i) = true) (hgr : isGreen A s a (liftIdx i) = true) :
    firstGreen A s a ≤ i.val := by
  unfold firstGreen
  cases hgo : (List.finRange s.size.val).find? _ with
  | none => exact absurd (by simp [hsu, hgr]) (List.find?_eq_none.mp hgo i (List.mem_finRange i))
  | some j => exact find?_finRange_le _ hgo (by simp [hsu, hgr])

private theorem minPrioStep_ge_imp {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (a : Symbol) (f : ℕ) (hge : 2 * f + 2 ≤ minPrioStep A s a)
    (i : Fin s.size.val) (hif : i.val ≤ f) :
    survives A s a (liftIdx i) = true := by
  by_contra h
  have hle := firstRed_le_of_not_survives A (Bool.eq_false_iff.mpr h)
  unfold minPrioStep at hge
  dsimp only at hge
  split_ifs at hge <;> omega

private theorem minPrioStep_eq_even_imp {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (a : Symbol) (f : ℕ) (heq : minPrioStep A s a = 2 * f + 2) :
    ∃ hf : f < s.size.val,
      survives A s a ⟨f, by have := s.size.isLt; omega⟩ = true ∧
      isGreen A s a ⟨f, by have := s.size.isLt; omega⟩ = true := by
  unfold minPrioStep at heq
  dsimp only at heq
  split_ifs at heq with h1 h2
  · have := firstRed_le A s a
    unfold firstGreen at h1 heq
    cases hgo : (List.finRange s.size.val).find? _ with
    | none => grind
    | some j =>
      rw [hgo] at heq
      dsimp only at heq
      have hprop := List.find?_some hgo
      simp only [Bool.and_eq_true] at hprop
      exact (show f = j.val by omega) ▸ ⟨j.isLt, hprop⟩
  · omega
  · omega

private theorem minPrioStep_odd_gt {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} {a : Symbol} {v : Fin n}
    (hsu : ∀ i : Fin s.size.val, i.val ≤ v.val → survives A s a (liftIdx i) = true)
    (hodd : ¬ Even (minPrioStep A s a)) : 2 * v.val + 2 < minPrioStep A s a := by
  have he := lt_firstRed_of_survives A hsu
  unfold minPrioStep at hodd ⊢
  dsimp only at hodd ⊢
  split_ifs at hodd ⊢
  · exact absurd ⟨firstGreen A s a + 1, by omega⟩ hodd
  · omega
  · have := v.isLt
    omega

private theorem minPrioStep_le_of_green {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} {a : Symbol} {v : Fin n} {i : Fin s.size.val}
    (hsu : ∀ j : Fin s.size.val, j.val ≤ v.val → survives A s a (liftIdx j) = true)
    (hiv : i.val ≤ v.val) (hgr : isGreen A s a (liftIdx i) = true) :
    minPrioStep A s a ≤ 2 * v.val + 2 := by
  have he := lt_firstRed_of_survives A hsu
  have hf := firstGreen_le_of_isGreen A (hsu i hiv) hgr
  unfold minPrioStep
  dsimp only
  rw [ite_eq_left (by omega)]
  omega

/-- Every state in any label of `rawRun A w t` is reachable from `A.start` along `w[0 .. t]`. -/
private theorem rawRun_label_reachable {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] (w : ωSequence Symbol) :
    ∀ (t : ℕ) (i q : Fin n), (rawRun A w t).label i q = true →
      ∃ q₀ ∈ A.start, HasRunSeg A w 0 t q₀ q
  | 0, _, q, hq => by
    change (initRaw A).label _ q = true at hq
    unfold initRaw at hq
    split_ifs at hq
    dsimp only at hq
    split_ifs at hq
    exact ⟨q, of_decide_eq_true hq, hasRunSeg_refl A w 0 q⟩
  | t + 1, _, q, hq => by
    change (stepRaw A (rawRun A w t) (w t)).1.label _ q = true at hq
    dsimp only [stepRaw] at hq
    split_ifs at hq
    have h1 := lbl2_sub_lbl1 A (rawRun_inv A w t) (w t) hq
    have hpost : ∃ idx, postSet A ((rawRun A w t).label idx) (w t) q = true := by
      unfold lbl1 at h1
      dsimp only at h1
      split_ifs at h1
      · exact ⟨_, h1⟩
      · exact ⟨_, (Bool.and_eq_true _ _ |>.mp h1).1⟩
    obtain ⟨idx, q₁, hq₁, htr⟩ := by simpa using hpost
    exact (rawRun_label_reachable A w t idx q₁ hq₁).imp fun _ ⟨h0, hs⟩ =>
      ⟨h0, hasRunSeg_step (Nat.zero_le t) hs htr⟩

/-- Stability of node `f` when all nodes `≤ f` survive at step `a`. -/
private theorem stable_step_node {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {f : Fin n} (hfk : f.val < s.size.val)
    (hsurv : ∀ i : Fin s.size.val, i.val ≤ f.val → survives A s a (liftIdx i) = true) :
    f.val < (stepRaw A s a).1.size.val ∧
    (stepRaw A s a).1.label f = lbl2 A s a (liftFin f) ∧
    (∀ i : Fin n, i.val ≤ f.val →
      ∃ hi : i.val < (survList A s a).length, (survList A s a)[i.val] = liftFin i) := by
  have hlen := survList_length_le A hs a
  have hget m (hm : m ≤ f.val) :
      ∃ hlt : m < (survList A s a).length, (survList A s a)[m] = ⟨m, by omega⟩ := by
    induction m with
    | zero =>
      obtain ⟨idx, hidx, hget0⟩ :=
        List.getElem_of_mem ((survList_mem_iff A s a _).mpr (hsurv ⟨0, by omega⟩ hm))
      have h0 : idx = 0 := by grind [survList_getElem_ge_index A s a idx hidx]
      subst h0
      exact ⟨hidx, hget0⟩
    | succ m ihm =>
      obtain ⟨hmlt, hmeq⟩ := ihm (by omega)
      obtain ⟨idx, hidx, hgetm⟩ := List.getElem_of_mem
        ((survList_mem_iff A s a _).mpr (hsurv ⟨m + 1, by omega⟩ hm))
      have hge := survList_getElem_ge_index A s a idx hidx
      have hgt : m < idx := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
        · grind
        · grind [survList_getElem_lt A s a hidx hmlt hlt]
      have heq : idx = m + 1 := by grind
      subst heq
      exact ⟨hidx, hgetm⟩
  obtain ⟨hf_lt, hf_eq⟩ := hget f.val le_rfl
  exact ⟨by simpa only [stepRaw, hlen, ↓reduceDIte] using hf_lt,
    by simp only [stepRaw, hf_lt, ↓reduceDIte, hf_eq], fun i hi => hget i.val hi⟩

/-- Tracking a child of a non-green stable node `v` across one `stepRaw` transition. -/
private theorem step_child_of_par1 {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {v q' : Fin n} (hvk : v.val < s.size.val)
    (hsu_v : ∀ i : Fin s.size.val, i.val ≤ v.val → survives A s a (liftIdx i) = true)
    (hno_gr : isGreen A s a (liftFin v) = false) (hv_lbl2 : lbl2 A s a (liftFin v) q' = true)
    {j0 : Fin (2 * n)} (hpar0 : par1 s j0 = some (liftFin v)) (hlbl0 : lbl1 A s a j0 q' = true) :
    ∃ c' : Fin n,
      c'.val ≤ j0.val ∧
      c'.val < (stepRaw A s a).1.size.val ∧
      (stepRaw A s a).1.parent c' = some v ∧
      (stepRaw A s a).1.label c' q' = true ∧
      (c'.val = j0.val →
        ∀ i : Fin s.size.val, i.val ≤ c'.val → survives A s a (liftIdx i) = true) := by
  have hstab := stable_step_node A hs a (f := v) hvk hsu_v
  obtain ⟨c, hcle, hpc, hclbl2⟩ := lbl2_least_child A hs a hv_lbl2 hpar0 hlbl0
  have hv_noanc := ((survives_eq_true_iff A).mp (hsu_v ⟨v.val, hvk⟩ le_rfl)).2.2
  have hc_surv : survives A s a c = true := (survives_eq_true_iff A).mpr ⟨(par1_lt hs hpc).2.1,
    ⟨q', hclbl2⟩, by simp [hasGreenAnc_eq_of_par1_some A hs a hpc, hno_gr, hv_noanc]⟩
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((survList_mem_iff A s a c).mpr hc_surv)
  have hlen := survList_length_le A hs a
  let c' : Fin n := ⟨idx, lt_of_lt_of_le hidx hlen⟩
  have hidx_le : idx ≤ c.val := hget ▸ survList_getElem_ge_index A s a idx hidx
  obtain ⟨hv_lt, hv_get⟩ := hstab.2.2 v le_rfl
  exact ⟨c', by grind, by simpa only [stepRaw, hlen, ↓reduceDIte] using hidx,
    (stepRaw_parent_eq_some_iff A hs a c' v).mpr ⟨hidx, hv_lt, by rw [hget, hv_get, hpc]⟩,
    by simp only [stepRaw, c', hidx, ↓reduceDIte, hget, hclbl2], fun heq i hic =>
      survives_of_survList_le A s a hidx (by grind) hic⟩

private theorem par1_spawn {n : ℕ} {s : RawPState n} {v : Fin n} (hvk : v.val < s.size.val) :
    par1 s ⟨s.size.val + v.val, by have := s.size.isLt; omega⟩ = some (liftFin v) := by
  dsimp only [par1]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg some (Fin.ext (by grind))

private theorem lbl1_spawn_iff {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (a : Symbol) {v q' : Fin n} (hvk : v.val < s.size.val) :
    lbl1 A s a ⟨s.size.val + v.val, by have := s.size.isLt; omega⟩ q' = true ↔
      (∃ q : Fin n, s.label v q = true ∧ A.Tr q a q') ∧ q' ∈ A.accept := by
  dsimp only [lbl1]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  simp

private theorem no_child_of_isGreen {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {f : Fin n} (hfk : f.val < s.size.val)
    (hsu : ∀ i : Fin s.size.val, i.val ≤ f.val → survives A s a (liftIdx i) = true)
    (hgr : isGreen A s a (liftFin f) = true) (c : Fin n) :
    (stepRaw A s a).1.parent c ≠ some f := fun hpc => by
  obtain ⟨hc_lt, _, hpar⟩ := (stepRaw_parent_eq_some_iff A hs a c f).mp hpc
  rw [((stable_step_node A hs a hfk hsu).2.2 f le_rfl).2] at hpar
  have := (survives_parent A hs a ((survList_mem_iff A s a _).mp (List.getElem_mem hc_lt)) hpar).2
  simp_all

private theorem root_tracks_run {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {w : ωSequence Symbol} {r : ωSequence (Fin n)}
    (hr0 : r 0 ∈ A.start) (hrtr : ∀ t, A.Tr (r t) (w t) (r (t + 1))) (t : ℕ) :
    0 < (rawRun A w t).size.val ∧ (rawRun A w t).label ⟨0, Fin.pos (r 0)⟩ (r t) = true ∧
      survives A (rawRun A w t) (w t) ⟨0, by have := Fin.pos (r 0); omega⟩ = true := by
  have hstep s (hsz : 0 < (rawRun A w s).size.val)
      (hlbl : (rawRun A w s).label ⟨0, Fin.pos (r 0)⟩ (r s) = true) :
      lbl2 A (rawRun A w s) (w s) ⟨0, by have := Fin.pos (r 0); omega⟩ (r (s + 1)) = true ∧
      survives A (rawRun A w s) (w s) ⟨0, by have := Fin.pos (r 0); omega⟩ = true := by
    have hpar0 : par1 (rawRun A w s) ⟨0, by have := Fin.pos (r 0); omega⟩ = none :=
      (par1_none_iff (rawRun_inv A w s) (by grind)).mpr rfl
    have hlbl2 :
        lbl2 A (rawRun A w s) (w s) ⟨0, by have := Fin.pos (r 0); omega⟩ (r (s + 1)) = true := by
      rw [lbl2_eq_of_par1_none A (w s) hpar0]
      simpa [lbl1, hsz] using ⟨r s, hlbl, hrtr s⟩
    exact ⟨hlbl2, (survives_eq_true_iff A).mpr
      ⟨by grind, ⟨r (s + 1), hlbl2⟩, hasGreenAnc_eq_of_par1_none A (w s) hpar0⟩⟩
  induction t with
  | zero =>
    have hhas : hasElem (fun q => decide (q ∈ A.start)) = true := by simpa using ⟨r 0, hr0⟩
    have h0 : 0 < (rawRun A w 0).size.val ∧
        (rawRun A w 0).label ⟨0, Fin.pos (r 0)⟩ (r 0) = true := by
      simp [rawRun, initRaw, hhas, hr0]
    exact ⟨h0.1, h0.2, (hstep 0 h0.1 h0.2).2⟩
  | succ t ih =>
    obtain ⟨hlbl2, hsurv0⟩ := hstep t ih.1 ih.2.1
    have hstab := stable_step_node A (rawRun_inv A w t) (w t) (f := ⟨0, Fin.pos (r 0)⟩) ih.1
      fun i hi => by simpa only [liftIdx, show i.val = 0 by grind] using hsurv0
    exact ⟨hstab.1, hstab.2.1.symm ▸ hlbl2, (hstep (t + 1) hstab.1 (hstab.2.1.symm ▸ hlbl2)).2⟩

private theorem stable_step_postSet {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (A.Tr q a)]
    {s : RawPState n} (hs : PStateInv s) (a : Symbol) {f q' : Fin n} (hfk : f.val < s.size.val)
    (hsu : ∀ i : Fin s.size.val, i.val ≤ f.val → survives A s a (liftIdx i) = true)
    (hq' : (stepRaw A s a).1.label f q' = true) :
    ∃ q : Fin n, s.label f q = true ∧ A.Tr q a q' := by
  have h1 := lbl2_sub_lbl1 A hs a ((stable_step_node A hs a hfk hsu).2.1 ▸ hq')
  dsimp only [lbl1] at h1
  rw [dite_eq_left hfk] at h1
  exact (postSet_eq_true_iff A _ _ _).mp h1

/-! ### Part 5: Soundness and Completeness of Piterman Determinization -/

/-- **Soundness of Piterman determinization**: if `pitermanDetParity A` accepts `w`, then `A`
accepts `w`. -/
private theorem pitermanDetParity_sound {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {w : ωSequence Symbol}
    (hacc : w ∈ ωAcceptor.language (pitermanDetParity A)) : w ∈ ωAcceptor.language A := by
  obtain ⟨m_min, hpos, hinf, hbd, hev⟩ := exists_limInf_minPrioStep A w
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbd
  obtain ⟨f, rfl⟩ : ∃ f, m_min = 2 * f + 2 := (hev.mp hacc).elim fun r hr => ⟨r - 1, by omega⟩
  obtain ⟨T, hT_mono, hT_prop⟩ := (ωSequence.frequently_iff_strictMono
    (p := fun t => N₀ ≤ t ∧ minPrioStep A (rawRun A w t) (w t) = 2 * f + 2)).mp
    (frequently_atTop.mpr fun M => (frequently_atTop.mp hinf (max M N₀)).imp fun t ⟨ht, hmt⟩ =>
      ⟨le_trans (le_max_left _ _) ht, le_trans (le_max_right _ _) ht, hmt⟩)
  have hf_lt0 := (minPrioStep_eq_even_imp A (w (T 0)) f (hT_prop 0).2).1
  let fFin : Fin n := ⟨f, by have := (rawRun A w (T 0)).size.isLt; omega⟩
  have hstay_f t (ht : T 0 ≤ t) : fFin.val < (rawRun A w t).size.val ∧
      ∀ i : Fin (rawRun A w t).size.val, i.val ≤ fFin.val →
        survives A (rawRun A w t) (w t) (liftIdx i) = true :=
    Nat.le_induction ⟨hf_lt0, minPrioStep_ge_imp A (w (T 0)) f (hN₀ (T 0) (hT_prop 0).1)⟩
      (fun t ht ih => ⟨(stable_step_node A (rawRun_inv A w t) (w t) (f := fFin) ih.1 ih.2).1,
        minPrioStep_ge_imp A (w (t + 1)) f (hN₀ (t + 1) (by have := (hT_prop 0).1; omega))⟩)
      t ht
  have hbetween j q' (hq' : (rawRun A w (T (j + 1) + 1)).label fFin q' = true) :
      ∃ q, (rawRun A w (T j + 1)).label fFin q = true ∧
        HasAccSeg A w (T j + 1) (T (j + 1) + 1) q q' := by
    have ht₁ := hT_mono.monotone (Nat.zero_le j)
    have hlt : T j < T (j + 1) := hT_mono (Nat.lt_succ_self j)
    let Inv t :=
      (∀ q', (rawRun A w t).label fFin q' = true →
        ∃ q, (rawRun A w (T j + 1)).label fFin q = true ∧ HasRunSeg A w (T j + 1) t q q') ∧
      (∀ c, (rawRun A w t).parent c = some fFin → ∀ q', (rawRun A w t).label c q' = true →
        ∃ q, (rawRun A w (T j + 1)).label fFin q = true ∧ HasAccSeg A w (T j + 1) t q q')
    have hstep_acc {t} (ht : T j + 1 ≤ t) (hi : Inv t) {c q'}
        (hpc : par1 (rawRun A w t) c = some (liftFin fFin))
        (hcq' : lbl2 A (rawRun A w t) (w t) c q' = true) :
        ∃ q, (rawRun A w (T j + 1)).label fFin q = true ∧ HasAccSeg A w (T j + 1) (t + 1) q q' := by
      rcases lbl1_of_par1_some A (w t) hpc (lbl2_sub_lbl1 A (rawRun_inv A w t) (w t) hcq') with
        ⟨c₀, hc₀p, q₁, hq₁, htr⟩ | ⟨q₁, hq₁, htr, ha⟩
      · exact (hi.2 c₀ hc₀p q₁ hq₁).imp fun _ ⟨hq, hs⟩ => ⟨hq, hasAccSeg_step hs htr⟩
      · exact (hi.1 q₁ hq₁).imp fun _ ⟨hq, hs⟩ => ⟨hq, hasAccSeg_of_run_step ht hs htr ha⟩
    have hwalk t (ht : T j + 1 ≤ t) : Inv t :=
      Nat.le_induction
        ⟨fun q' hq' => ⟨q', hq', hasRunSeg_refl A w (T j + 1) q'⟩, fun c hc =>
          absurd hc (no_child_of_isGreen A (rawRun_inv A w (T j)) (w (T j)) (hstay_f (T j) ht₁).1
            (hstay_f (T j) ht₁).2 (minPrioStep_eq_even_imp A (w (T j)) f (hT_prop j).2).2.2 c)⟩
        (fun t ht ih =>
          let ⟨hflt_t, hsu_t⟩ := hstay_f t (by omega)
          let rInv := rawRun_inv A w t
          ⟨fun q' hq' => (stable_step_postSet A rInv (w t) hflt_t hsu_t hq').elim
              fun _ ⟨hq₁, htr⟩ => (ih.1 _ hq₁).imp fun _ ⟨hq, hs⟩ => ⟨hq, hasRunSeg_step ht hs htr⟩,
            fun c hpc q' hq' => by
              obtain ⟨hc_lt, _, hpar⟩ := (stepRaw_parent_eq_some_iff A rInv (w t) c fFin).mp hpc
              rw [((stable_step_node A rInv (w t) hflt_t hsu_t).2.2 fFin le_rfl).2] at hpar
              exact hstep_acc ht ih hpar (by simpa [rawRun, stepRaw, hc_lt] using hq')⟩)
        t ht
    have hst2 := hstay_f (T (j + 1)) (by omega)
    obtain ⟨c, _, hpc, hcq'⟩ :=
      ((isGreen_eq_true_iff A).mp (minPrioStep_eq_even_imp A _ f (hT_prop (j + 1)).2).2.2).2.2 q'
        ((stable_step_node A (rawRun_inv A w (T (j + 1))) (w _) hst2.1 hst2.2).2.1 ▸ hq')
    exact hstep_acc (by omega) (hwalk (T (j + 1)) (by omega)) hpc hcq'
  obtain ⟨seq, hseq_mem, hseq_acc⟩ := exists_inf_chain
    (L := fun j => {q | (rawRun A w (T j + 1)).label fFin q = true})
    (E := fun j q q' => HasAccSeg A w (T j + 1) (T (j + 1) + 1) q q')
    (fun j => (rawRun_inv A w (T j + 1)).nonempty fFin
      (hstay_f (T j + 1) (Nat.le_trans (hT_mono.monotone (Nat.zero_le j)) (Nat.le_succ _))).1)
    hbetween
  obtain ⟨q₀, hq₀, hinit⟩ := rawRun_label_reachable A w (T 0 + 1) fFin (seq 0) (hseq_mem 0)
  exact run_of_inf_accSegs hq₀ hinit hseq_acc

/-- **Completeness of Piterman determinization**: if `A` accepts `w`, then `pitermanDetParity A`
accepts `w`. -/
private theorem pitermanDetParity_complete {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] {w : ωSequence Symbol} (hacc : w ∈ ωAcceptor.language A) :
    w ∈ ωAcceptor.language (pitermanDetParity A) := by
  classical
  rcases hacc with ⟨r, ⟨hr0, hrtr⟩, hrinf⟩
  suffices hdown : ∀ (rem : ℕ) (v : Fin n) (T_v : ℕ), n - v.val = rem →
      (∀ t ≥ T_v, v.val < (rawRun A w t).size.val ∧ (rawRun A w t).label v (r t) = true ∧
        ∀ i : Fin (rawRun A w t).size.val, i.val ≤ v.val →
          survives A (rawRun A w t) (w t) (liftIdx i) = true) →
      w ∈ ωAcceptor.language (pitermanDetParity A) from
    hdown n ⟨0, Fin.pos (r 0)⟩ 0 (Nat.sub_zero _) fun t _ =>
      let h := root_tracks_run A hr0 hrtr t
      ⟨h.1, h.2.1, fun i hi => by simpa only [liftIdx, Nat.eq_zero_of_le_zero hi] using h.2.2⟩
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro v T_v hrem hstab_v
    by_cases hno_gr : ∃ M₀, ∀ t ≥ max M₀ T_v, ∀ i : Fin (rawRun A w t).size.val,
        i.val ≤ v.val → isGreen A (rawRun A w t) (w t) (liftIdx i) = false
    · obtain ⟨M₀, hno_gr⟩ := hno_gr
      have hv_lbl2 t (ht : T_v ≤ t) : lbl2 A (rawRun A w t) (w t) (liftFin v) (r (t + 1)) = true :=
        (stable_step_node A (rawRun_inv A w t) (w t) (hstab_v t ht).1 (hstab_v t ht).2.2).2.1 ▸
          (hstab_v (t + 1) (by omega)).2.1
      obtain ⟨t₁_plus, ht₁_ge, ht₁_acc⟩ := frequently_atTop.mp hrinf (max M₀ T_v + 1)
      let t₁ := t₁_plus - 1
      let ChildAt d := {c : Fin n // c.val < (rawRun A w (t₁ + 1 + d)).size.val ∧
        (rawRun A w (t₁ + 1 + d)).parent c = some v ∧
        (rawRun A w (t₁ + 1 + d)).label c (r (t₁ + 1 + d)) = true}
      obtain ⟨hvk, hrv, hsu_v⟩ := hstab_v t₁ (by omega)
      obtain ⟨c₁, _, hlt, hpar, hlbl, _⟩ :=
        step_child_of_par1 A (rawRun_inv A w t₁) (w t₁) hvk hsu_v
          (hno_gr t₁ (by omega) ⟨v.val, hvk⟩ le_rfl) (hv_lbl2 t₁ (by omega)) (par1_spawn hvk)
          ((lbl1_spawn_iff A (w t₁) hvk).mpr
            ⟨⟨r t₁, hrv, hrtr t₁⟩, (show t₁ + 1 = t₁_plus by omega) ▸ ht₁_acc⟩)
      have hadvance d (x : ChildAt d) : ∃ y : ChildAt (d + 1), y.val.val ≤ x.val.val ∧
          (y.val.val = x.val.val → ∀ i : Fin (rawRun A w (t₁ + 1 + d)).size.val,
            i.val ≤ x.val.val →
            survives A (rawRun A w (t₁ + 1 + d)) (w (t₁ + 1 + d)) (liftIdx i) = true) :=
        let ⟨c, hclt, hpc, hclbl⟩ := x
        (step_child_of_par1 A (rawRun_inv A w (t₁ + 1 + d)) (w (t₁ + 1 + d)) (j0 := liftFin c)
          (hstab_v _ (by omega)).1 (hstab_v _ (by omega)).2.2
          (hno_gr _ (by omega) ⟨v.val, (hstab_v _ (by omega)).1⟩ le_rfl) (hv_lbl2 _ (by omega))
          (by simp [par1, hclt, hpc]) (by simpa [lbl1, hclt] using ⟨r _, hclbl, hrtr _⟩)).elim
          fun c' ⟨hle, hlt', hpar', hlbl', hsurv'⟩ =>
            ⟨⟨c', hlt', hpar', hlbl'⟩, hle, fun heq i hic => hsurv' heq i (heq.symm ▸ hic)⟩
      let cSeq : (d : ℕ) → ChildAt d :=
        Nat.rec ⟨c₁, hlt, hpar, hlbl⟩ fun d prev => (hadvance d prev).choose
      obtain ⟨d₀, hd₀⟩ := WellFoundedLT.antitone_chain_condition
        (antitone_nat_of_succ_le (f := fun d => (cSeq d).val.val)
          fun d => (hadvance d (cSeq d)).choose_spec.1)
      have := (rawRun_inv A w (t₁ + 1 + d₀)).parent_lt (cSeq d₀).val v (cSeq d₀).property.2.1
      refine ih (n - (cSeq d₀).val.val) (by have := (cSeq d₀).val.isLt; omega)
        (cSeq d₀).val (t₁ + 1 + d₀) rfl fun t ht => ?_
      have hcd_eq : (cSeq (t - (t₁ + 1))).val = (cSeq d₀).val :=
        Fin.ext (hd₀ (t - (t₁ + 1)) (by omega)).symm
      rw [show t = t₁ + 1 + (t - (t₁ + 1)) by omega]
      exact ⟨hcd_eq ▸ (cSeq _).property.1, hcd_eq ▸ (cSeq _).property.2.2, fun i hi =>
        (hadvance (t - (t₁ + 1)) (cSeq _)).choose_spec.2
          (by rw [← hd₀ (t - (t₁ + 1) + 1) (by omega), ← hd₀ (t - (t₁ + 1)) (by omega)])
          i (hcd_eq.symm ▸ hi)⟩
    · by_contra hnot_acc
      obtain ⟨m, _, hinf, hbd, hev⟩ := exists_limInf_minPrioStep A w
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hbd
      obtain ⟨t_a, hta, hma⟩ := frequently_atTop.mp hinf (max N₁ T_v)
      obtain ⟨t_b, htb, _, hiv, hgr⟩ : ∃ t ≥ max (max N₁ T_v) T_v,
          ∃ i : Fin (rawRun A w t).size.val,
            i.val ≤ v.val ∧ isGreen A (rawRun A w t) (w t) (liftIdx i) = true := by
        simpa only [not_forall, exists_prop, Bool.not_eq_false] using
          not_exists.mp hno_gr (max N₁ T_v)
      have := minPrioStep_odd_gt A (hstab_v t_a (by omega)).2.2 (hma.symm ▸ mt hev.mpr hnot_acc)
      have := minPrioStep_le_of_green A (hstab_v t_b (by omega)).2.2 hiv hgr
      have := hN₁ t_b (by omega)
      omega

/-- **Correctness of Piterman determinization** ([Piterman2006], [Safra1988]): `pitermanDetParity A`
accepts the exact ω-language of `A : NA.Buchi (Fin n) Symbol`, for every alphabet
`Symbol : Type u`. -/
theorem pitermanDetParity_language_eq {n : ℕ} {Symbol : Type u} (A : NA.Buchi (Fin n) Symbol)
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (A.Tr q a)] :
    ωAcceptor.language (pitermanDetParity A) = ωAcceptor.language A :=
  ωLanguage.mem_ext fun _ => ⟨pitermanDetParity_sound A, pitermanDetParity_complete A⟩

end Cslib.Automata.Omega
