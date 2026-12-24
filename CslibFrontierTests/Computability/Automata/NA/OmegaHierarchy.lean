/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import Cslib.Computability.Languages.ExampleEventuallyZero
public import CslibFrontier.Computability.Automata.NA.OmegaHierarchy
public import CslibFrontier.Computability.Automata.Omega.LAR
import CslibFrontier.Computability.Automata.DA.CoBuchi

/-!
# Client tests for `CslibFrontier.Computability.Automata.NA.OmegaHierarchy`

Concrete non-vacuous witnesses, computable `NA.Buchi.decideNonempty` and `NA.GenBuchi.toBuchi`
evaluations via `decide`, boundary cases (`Empty` state type, `Empty` alphabet, `k = 0` generalized
Büchi, unreachable accept cycle), asymmetric `(accept, reject)` Rabin-pair regression checks,
language-preservation checks for `DA.Rabin.toNARabin`, `DA.Streett.toNAStreett`, and
`DA.Parity.toNAParity`, and instantiations of all `IsRegular.iff_na_*` equivalences,
`coBuchi_strict_separation`, and `NA.Buchi.nonempty_iff_bounded_lasso`.
-/

public section

namespace CslibFrontierTests.Computability.Automata.NA.OmegaHierarchy

open Filter Cslib Cslib.Automata Cslib.Automata.NA Cslib.ωSequence Cslib.ωLanguage ωAcceptor

/-! ### Computable `NA.Buchi.decideNonempty` checks and boundary cases -/

private def eventuallyAllTrueNBA : NA.Buchi Bool Bool where
  Tr q a q' := if q = false then q' = false ∨ (a = true ∧ q' = true) else a = true ∧ q' = true
  start := {q | q = false}
  accept := {q | q = true}

private instance : DecidablePred (· ∈ eventuallyAllTrueNBA.start) := fun q =>
  inferInstanceAs (Decidable (q = false))

private instance : DecidablePred (· ∈ eventuallyAllTrueNBA.accept) := fun q =>
  inferInstanceAs (Decidable (q = true))

private instance (q a q' : Bool) : Decidable (eventuallyAllTrueNBA.Tr q a q') :=
  inferInstanceAs (Decidable (if q = false then q' = false ∨ (a = true ∧ q' = true)
    else a = true ∧ q' = true))

example : eventuallyAllTrueNBA.decideNonempty = true := by decide

example : (language eventuallyAllTrueNBA).toSet.Nonempty :=
  (NA.Buchi.decideNonempty_eq_true_iff eventuallyAllTrueNBA).mp (by decide)

private def noAcceptCycleNBA : NA.Buchi Bool Bool where
  Tr q _ q' := q = false ∧ q' = true
  start := {q | q = false}
  accept := {q | q = true}

private instance : DecidablePred (· ∈ noAcceptCycleNBA.start) := fun q =>
  inferInstanceAs (Decidable (q = false))

private instance : DecidablePred (· ∈ noAcceptCycleNBA.accept) := fun q =>
  inferInstanceAs (Decidable (q = true))

private instance (q a q' : Bool) : Decidable (noAcceptCycleNBA.Tr q a q') :=
  inferInstanceAs (Decidable (q = false ∧ q' = true))

example : noAcceptCycleNBA.decideNonempty = false := by decide

example : ¬ (language noAcceptCycleNBA).toSet.Nonempty := by
  intro h
  have hd := (NA.Buchi.decideNonempty_eq_true_iff noAcceptCycleNBA).mpr h
  exact Bool.false_ne_true ((by decide : noAcceptCycleNBA.decideNonempty = false).symm.trans hd)

private def emptyStateNBA : NA.Buchi Empty Bool where
  Tr _ _ _ := False
  start := ∅
  accept := ∅

private instance : DecidablePred (· ∈ emptyStateNBA.start) := fun _ => isFalse id
private instance : DecidablePred (· ∈ emptyStateNBA.accept) := fun _ => isFalse id
private instance (q : Empty) (a : Bool) (q' : Empty) : Decidable (emptyStateNBA.Tr q a q') :=
  q.elim

example : emptyStateNBA.decideNonempty = false := by decide

private def emptySymbolNBA : NA.Buchi Unit Empty where
  Tr _ _ _ := True
  start := Set.univ
  accept := Set.univ

private instance : DecidablePred (· ∈ emptySymbolNBA.start) := fun _ => isTrue trivial
private instance : DecidablePred (· ∈ emptySymbolNBA.accept) := fun _ => isTrue trivial
private instance (q : Unit) (a : Empty) (q' : Unit) : Decidable (emptySymbolNBA.Tr q a q') :=
  a.elim

example : emptySymbolNBA.decideNonempty = false := by decide

/-! ### Computable `NA.GenBuchi.toBuchi` forwarding (`k = 2` and `k = 0`) -/

private def alternatingGBA : NA.GenBuchi Bool (Fin 2) Bool where
  Tr q a q' := q' = a ∧ q' ≠ q
  start := {q | q = false}
  accept
    | ⟨0, _⟩ => {q | q = false}
    | ⟨1, _⟩ => {q | q = true}

private instance : DecidablePred (· ∈ alternatingGBA.start) := fun q =>
  inferInstanceAs (Decidable (q = false))

private instance (q a q' : Bool) : Decidable (alternatingGBA.Tr q a q') :=
  inferInstanceAs (Decidable (q' = a ∧ q' ≠ q))

private instance (i : Fin 2) : DecidablePred (· ∈ alternatingGBA.accept i) :=
  match i with
  | ⟨0, _⟩ => fun q => inferInstanceAs (Decidable (q = false))
  | ⟨1, _⟩ => fun q => inferInstanceAs (Decidable (q = true))

example : alternatingGBA.toBuchi.decideNonempty = true := by decide

private def unsatisfiableGBA : NA.GenBuchi Bool (Fin 2) Bool where
  Tr _ _ q' := q' = false
  start := {q | q = false}
  accept
    | ⟨0, _⟩ => {q | q = false}
    | ⟨1, _⟩ => {q | q = true}

private instance : DecidablePred (· ∈ unsatisfiableGBA.start) := fun q =>
  inferInstanceAs (Decidable (q = false))

private instance (q a q' : Bool) : Decidable (unsatisfiableGBA.Tr q a q') :=
  inferInstanceAs (Decidable (q' = false))

private instance (i : Fin 2) : DecidablePred (· ∈ unsatisfiableGBA.accept i) :=
  match i with
  | ⟨0, _⟩ => fun q => inferInstanceAs (Decidable (q = false))
  | ⟨1, _⟩ => fun q => inferInstanceAs (Decidable (q = true))

example : unsatisfiableGBA.toBuchi.decideNonempty = false := by decide

private def zeroCondGBA : NA.GenBuchi Unit (Fin 0) Bool where
  Tr _ _ _ := True
  start := Set.univ
  accept i := i.elim0

private instance : DecidablePred (· ∈ zeroCondGBA.start) := fun _ => isTrue trivial
private instance (q : Unit) (a : Bool) (q' : Unit) : Decidable (zeroCondGBA.Tr q a q') :=
  isTrue trivial
private instance (i : Fin 0) : DecidablePred (· ∈ zeroCondGBA.accept i) := i.elim0

example : zeroCondGBA.toBuchi.decideNonempty = true := by decide

/-! ### Non-vacuous witnesses for bounded lasso, co-Büchi, and hierarchy equivalences -/

example :
    ∃ (u v : List Bool) (hv : v ≠ []),
      u.length < Fintype.card Bool ∧ v.length ≤ Fintype.card Bool ∧
      u ++ω ωSequence.cycle v hv ∈ language eventuallyAllTrueNBA :=
  (NA.Buchi.nonempty_iff_bounded_lasso eventuallyAllTrueNBA).mp
    ((NA.Buchi.decideNonempty_eq_true_iff eventuallyAllTrueNBA).mp (by decide))

private def eventuallyTrueCoBuchi : NA.CoBuchi Bool Bool where
  Tr _ a q' := q' = a
  start := {q | q = false}
  safe := {q | q = true}

example :
    ωSequence.const true ∈ language eventuallyTrueCoBuchi.toBuchi := by
  rw [NA.CoBuchi.toBuchi_language_eq]
  refine ⟨⟨fun k => if k = 0 then false else true⟩, ⟨rfl, fun k => ?_⟩,
    eventually_atTop.mpr ⟨1, fun k hk => ?_⟩⟩
  · simp only [eventuallyTrueCoBuchi, ωSequence.get_fun, ωSequence.get_const,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  · have hk0 : k ≠ 0 := by omega
    simp only [eventuallyTrueCoBuchi, ωSequence.get_fun, hk0, ↓reduceIte, Set.mem_ofPred_eq]

example :
    language eventuallyTrueCoBuchi ≠ ⟨{xs : ωSequence Bool | ∃ᶠ k in atTop, xs k = true}⟩ :=
  coBuchi_strict_separation.2 Bool eventuallyTrueCoBuchi

example :
    ∀ (Q : Type*) [Finite Q] (D : DA.Buchi Q Bool),
      language D ≠ language eventuallyTrueCoBuchi := by
  intro Q _ D hD
  let D' : DA.Buchi Q Bool :=
    { tr := fun q a => D.tr q (!a)
      start := D.start
      accept := D.accept }
  have hrun (xs : ωSequence Bool) : D'.run xs = D.run (xs.map (!·)) :=
    ωSequence.ext fun k => by
      induction k with
      | zero => rfl
      | succ n ih => simp only [D', DA.run_succ, ωSequence.get_map, ih]
  have hlangE : language eventuallyTrueCoBuchi = ⟨{xs | ∀ᶠ k in atTop, xs k = true}⟩ :=
    ωLanguage.mem_ext fun xs =>
      ⟨fun ⟨ss, hrunE, hsafe⟩ => by
        rw [← Filter.map_add_atTop_eq_nat 1, Filter.eventually_map] at hsafe
        exact hsafe.mono fun k hk => (hrunE.trans k).symm.trans hk,
       fun hsafe =>
        ⟨⟨fun | 0 => false | k + 1 => xs k⟩, ⟨rfl, fun _ => rfl⟩, by
          rw [← Filter.map_add_atTop_eq_nat 1, Filter.eventually_map]
          exact hsafe⟩⟩
  refine coBuchi_strict_separation.2 Q D'.compl.toNACoBuchi (ωLanguage.mem_ext fun xs => ?_)
  rw [DA.CoBuchi.toNACoBuchi_language_eq, DA.Buchi.compl_language_eq, ωLanguage.mem_compl]
  have hrel : xs ∈ language D' ↔ xs.map (!·) ∈ language D := by
    change (∃ᶠ k in atTop, D'.run xs k ∈ D.accept) ↔
      ∃ᶠ k in atTop, D.run (xs.map (!·)) k ∈ D.accept
    rw [hrun]
  rw [hrel, hD, hlangE]
  change (¬ ∀ᶠ k in atTop, !(xs k) = true) ↔ ∃ᶠ k in atTop, xs k = true
  rw [Filter.not_eventually]
  exact frequently_congr (.of_forall fun k => by cases xs k <;> decide)

/-- Concrete non-vacuous witnesses instantiating every `IsRegular.iff_na_*` equivalence on
`Example.eventuallyZero`. -/
theorem eventuallyZero_hierarchy_witnesses :
    (∃ (State : Type) (_ : Finite State) (k : ℕ) (G : NA.GenBuchi State (Fin k) (Fin 2)),
      language G = Example.eventuallyZero) ∧
    (∃ (State : Type) (_ : Finite State) (P : NA.Parity State (Fin 2)),
      language P = Example.eventuallyZero) ∧
    (∃ (State : Type) (_ : Finite State) (R : NA.Rabin State (Fin 2)),
      language R = Example.eventuallyZero) ∧
    (∃ (State : Type) (_ : Finite State) (S : NA.Streett State (Fin 2)),
      language S = Example.eventuallyZero) ∧
    (∃ (State : Type) (_ : Finite State) (M : NA.Muller State (Fin 2)),
      language M = Example.eventuallyZero) := by
  have hreg : Example.eventuallyZero.IsRegular :=
    ⟨Fin 2, inferInstance, Example.eventuallyZeroNa, Example.eventuallyZero_accepted_by_na_buchi⟩
  exact ⟨IsRegular.iff_na_genBuchi.mp hreg, IsRegular.iff_na_parity.mp hreg,
    IsRegular.iff_na_rabin.mp hreg, IsRegular.iff_na_streett.mp hreg,
    IsRegular.iff_na_muller.mp hreg⟩

/-! ### Asymmetric `(accept, reject)` Rabin semantics and `DA.*.toNA*` embeddings -/

private def echoDA : DA Bool Bool where
  tr _ a := a
  start := false

private theorem echoDA_run_succ (xs : ωSequence Bool) (k : ℕ) :
    echoDA.run xs (k + 1) = xs k := rfl

/-- Asymmetric deterministic Rabin automaton with `accept = {true} ≠ {false} = reject`,
distinguishing the `(accept, reject)` = `(inf, fin)` convention from `(fin, inf)`. -/
private def asymDARabin : DA.Rabin Bool Bool where
  toDA := echoDA
  pairs := {({true}, {false})}

/-- Direct nondeterministic Rabin automaton with the same asymmetric pair `({true}, {false})`. -/
private def asymNARabin : NA.Rabin Bool Bool where
  Tr _ a q' := q' = a
  start := {false}
  pairs := {({true}, {false})}

private theorem asymNARabin_run_eq (xs : ωSequence Bool) (ss : ωSequence Bool)
    (hrun : asymNARabin.Run xs ss) (k : ℕ) : ss (k + 1) = xs k :=
  hrun.trans k

private def altWord : ωSequence Bool :=
  ωSequence.cycle [false, true] (by decide)

example : ωSequence.const true ∈ language asymNARabin := by
  refine ⟨⟨fun k => if k = 0 then false else true⟩, ⟨rfl, fun k => ?_⟩,
    ({true}, {false}), Set.mem_singleton _, ?_, ?_⟩
  · simp only [asymNARabin, ωSequence.get_fun, ωSequence.get_const,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  · rw [frequently_atTop]
    intro N
    exact ⟨N + 1, Nat.le_succ N, by simp only [ωSequence.get_fun, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Set.mem_singleton_iff]⟩
  · refine eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
    have hk0 : k ≠ 0 := by omega
    simp only [ωSequence.get_fun, hk0, ↓reduceIte, Set.mem_singleton_iff, Bool.true_eq_false,
      not_false_eq_true]

example : ωSequence.const false ∉ language asymNARabin := by
  rintro ⟨ss, hrun, p, hp, hinf, _⟩
  simp only [asymNARabin, Set.mem_singleton_iff] at hp
  subst hp
  obtain ⟨k, hk, htrue⟩ := frequently_atTop.mp hinf 1
  cases k with
  | zero => omega
  | succ k =>
    have hstep : ss (k + 1) = false := asymNARabin_run_eq (ωSequence.const false) ss hrun k
    simp only [Set.mem_singleton_iff] at htrue
    exact Bool.false_ne_true (hstep.symm.trans htrue)

example : altWord ∉ language asymNARabin := by
  rintro ⟨ss, hrun, p, hp, _, hnot⟩
  simp only [asymNARabin, Set.mem_singleton_iff] at hp
  subst hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
  have hmem := hN (2 * N + 1) (by omega)
  have hstep : ss (2 * N + 1) = altWord (2 * N) := asymNARabin_run_eq altWord ss hrun (2 * N)
  have halt : altWord (2 * N) = false := by
    simp only [altWord, ωSequence.get_cycle, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, Nat.mul_mod_right, List.getElem_cons_zero]
  exact hmem (by simp only [hstep, halt, Set.mem_singleton_iff])

example : ωSequence.const true ∈ language asymDARabin.toNARabin := by
  rw [DA.Rabin.toNARabin_language_eq]
  refine ⟨({true}, {false}), Set.mem_singleton _, ?_, ?_⟩
  · rw [frequently_atTop]
    intro N
    exact ⟨N + 1, Nat.le_succ N, by simp only [asymDARabin, echoDA_run_succ, ωSequence.get_const,
      Set.mem_singleton_iff]⟩
  · refine eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      simp only [asymDARabin, echoDA_run_succ, ωSequence.get_const, Set.mem_singleton_iff,
        Bool.true_eq_false, not_false_eq_true]

example : ωSequence.const false ∉ language asymDARabin.toNARabin := by
  rw [DA.Rabin.toNARabin_language_eq]
  rintro ⟨p, hp, hinf, _⟩
  simp only [asymDARabin, Set.mem_singleton_iff] at hp
  subst hp
  obtain ⟨k, hk, htrue⟩ := frequently_atTop.mp hinf 1
  cases k with
  | zero => omega
  | succ k =>
    simp only [asymDARabin, echoDA_run_succ, ωSequence.get_const, Set.mem_singleton_iff,
      Bool.false_eq_true] at htrue

example : altWord ∉ language asymDARabin.toNARabin := by
  rw [DA.Rabin.toNARabin_language_eq]
  rintro ⟨p, hp, _, hnot⟩
  simp only [asymDARabin, Set.mem_singleton_iff] at hp
  subst hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
  have hmem := hN (2 * N + 1) (by omega)
  have halt : altWord (2 * N) = false := by
    simp only [altWord, ωSequence.get_cycle, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, Nat.mul_mod_right, List.getElem_cons_zero]
  exact hmem (by simp only [asymDARabin, echoDA_run_succ, halt, Set.mem_singleton_iff])

/-- Asymmetric deterministic Streett automaton requiring infinitely many `true`s whenever `false`
occurs infinitely often. -/
private def asymDAStreett : DA.Streett Bool Bool where
  toDA := echoDA
  pairs := {({false}, {true})}

example : ωSequence.const true ∈ language asymDAStreett.toNAStreett := by
  rw [DA.Streett.toNAStreett_language_eq]
  intro p hp hreq
  simp only [asymDAStreett, Set.mem_singleton_iff] at hp
  subst hp
  obtain ⟨k, hk, hfalse⟩ := frequently_atTop.mp hreq 1
  cases k with
  | zero => omega
  | succ k =>
    simp only [asymDAStreett, echoDA_run_succ, ωSequence.get_const, Set.mem_singleton_iff,
      Bool.true_eq_false] at hfalse

example : altWord ∈ language asymDAStreett.toNAStreett := by
  rw [DA.Streett.toNAStreett_language_eq]
  intro p hp _
  simp only [asymDAStreett, Set.mem_singleton_iff] at hp
  subst hp
  rw [frequently_atTop]
  intro N
  refine ⟨2 * N + 2, by omega, ?_⟩
  have halt : altWord (2 * N + 1) = true := by
    simp only [altWord, ωSequence.get_cycle, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by decide : 1 < 2),
      List.getElem_cons_succ, List.getElem_cons_zero]
  simp only [asymDAStreett, echoDA_run_succ, halt, Set.mem_singleton_iff]

example : ωSequence.const false ∉ language asymDAStreett.toNAStreett := by
  rw [DA.Streett.toNAStreett_language_eq]
  intro hacc
  have htrue := hacc ({false}, {true}) (Set.mem_singleton _) (frequently_atTop.mpr fun N =>
    ⟨N + 1, Nat.le_succ N, by simp only [asymDAStreett, echoDA_run_succ, ωSequence.get_const,
      Set.mem_singleton_iff]⟩)
  obtain ⟨k, hk, hmem⟩ := frequently_atTop.mp htrue 1
  cases k with
  | zero => omega
  | succ k =>
    simp only [asymDAStreett, echoDA_run_succ, ωSequence.get_const, Set.mem_singleton_iff,
      Bool.false_eq_true] at hmem

/-- Deterministic max-parity automaton accepting words with infinitely many `true`s. -/
private def infTrueDAParity : DA.Parity Bool Bool where
  toDA := echoDA
  prio b := if b then 2 else 1

example : altWord ∈ language infTrueDAParity.toNAParity := by
  rw [DA.Parity.toNAParity_language_eq]
  refine ⟨2, ⟨1, rfl⟩, frequently_atTop.mpr fun N => ⟨2 * N + 2, by omega, ?_⟩,
    Eventually.of_forall fun k => by dsimp only [infTrueDAParity]; split_ifs <;> omega⟩
  have halt : altWord (2 * N + 1) = true := by
    simp only [altWord, ωSequence.get_cycle, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by decide : 1 < 2),
      List.getElem_cons_succ, List.getElem_cons_zero]
  simp only [infTrueDAParity, echoDA_run_succ, halt, ↓reduceIte]

example : ωSequence.const false ∉ language infTrueDAParity.toNAParity := by
  rw [DA.Parity.toNAParity_language_eq]
  rintro ⟨p, ⟨m, hm⟩, hinf, _⟩
  obtain ⟨k, hk, hpk⟩ := frequently_atTop.mp hinf 1
  cases k with
  | zero => omega
  | succ k =>
    simp only [infTrueDAParity, echoDA_run_succ, ωSequence.get_const, Bool.false_eq_true,
      ↓reduceIte] at hpk
    omega

end CslibFrontierTests.Computability.Automata.NA.OmegaHierarchy
