/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ReadOnceParity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.ReduceOption

/-!
# Replacing and cutting the tests of nondeterministic branching programs

This file gives three constructions and one decomposition for nondeterministic branching programs
`NBP`, phrased through their routes (`NBP.routes`).

* `NBP.mapTests τ` replaces each contact testing `p` by one wire to the same node for each label in
  `τ p`. This covers substituting a constant or a variable for an input coordinate: the nodes do not
  change, and the read-once condition is preserved when new tests on one coordinate come only from
  old tests on one coordinate (`NBP.IsReadOnce.mapTests`).
* Two instances pass between total inputs `ι → α` and partial inputs `ι → Option α`.
  `NBP.toPartial` lets a read-once program guess a total input extending a partial one
  (`NBP.accepts_toPartial_iff`), and `NBP.toTotal` restricts a program on partial inputs to total
  ones (`NBP.accepts_toTotal`). Both keep the nodes. This is the argument of
  [Glinskih, Theorem 23][Glinskih2024].
* A route can be cut at any of its contacts, at a node that has that contact
  (`NBP.exists_cut_of_mem_routes`): every path from that node to the target continues the beginning
  of the route. This is the step of bottleneck counting arguments.
* Every finite list of test sequences is the list of routes of a program with one contact for each
  test (`NBP.exists_routes_eq`). So a finite set of total inputs is accepted by a read-once program
  with one contact for each member and coordinate (`NBP.exists_isReadOnce_accepts_iff_mem`).
* `NBP.HasLiveBound P r` relaxes `NBP.IsReadOnce` to programs where at every prefix at most `r`
  signed tests from that prefix can have their coordinates queried again in any continuation. Bound
  `0` coincides with `NBP.IsReadOnce` (`NBP.hasLiveBound_zero_iff_isReadOnce`), and injective value
  relabelings preserve the bound (`NBP.HasLiveBound.mapValues`).

## Main definitions

* `Cslib.BranchingPrograms.NBP.mapTests`: replacing the tests of a program.
* `Cslib.BranchingPrograms.NBP.HasLiveBound`: bounded number of prior signed tests that can recur
  across all continuations of each prefix.
* `Cslib.BranchingPrograms.NBP.toPartial`, `Cslib.BranchingPrograms.NBP.toTotal`: from total to
  partial inputs and back.
* `Cslib.BranchingPrograms.NBP.contacts`: the contacts, each with the node it leaves.
* `Cslib.BranchingPrograms.NBP.contactNodes`, `Cslib.BranchingPrograms.NBP.IsQuerying`: the nodes
  with a contact, and the programs whose nodes query at most one coordinate.

## Main results

* `Cslib.BranchingPrograms.NBP.accepts_iff_exists_mem_routes`: acceptance by routes.
* `Cslib.BranchingPrograms.NBP.hasLiveBound_zero_iff_isReadOnce`,
  `Cslib.BranchingPrograms.NBP.HasLiveBound.mapValues`: equivalence with `IsReadOnce` at bound `0`
  and invariance under injective value relabeling.
* `Cslib.BranchingPrograms.NBP.accepts_mapTests_iff`,
  `Cslib.BranchingPrograms.NBP.accepts_mapTests_of_forall`: acceptance after replacing tests.
* `Cslib.BranchingPrograms.NBP.accepts_toPartial_iff`,
  `Cslib.BranchingPrograms.NBP.accepts_toTotal`: total and partial inputs.
* `Cslib.BranchingPrograms.NBP.exists_cut_of_mem_routes`: cutting a route at a contact.
* `Cslib.BranchingPrograms.NBP.exists_routes_eq`,
  `Cslib.BranchingPrograms.NBP.exists_isReadOnce_accepts_iff_mem`: programs with given routes and
  accepting given finite sets.

## References

* [L. Glinskih, *Circuits and branching programs in meta-complexity*, Chapter 3][Glinskih2024]
-/

public section

namespace Cslib.BranchingPrograms

namespace NBP

variable {ι α κ β : Type*}

/-! ### Acceptance by routes -/

/-- The target has one path to itself, with no tests. -/
@[simp] theorem tests_zero : ∀ {n : ℕ} (P : NBP ι α (n + 1)), P.tests 0 = [[]]
  | 0, target => rfl
  | _ + 1, node P wires => (tests_node_castSucc P wires 0).trans (tests_zero P)

/-- An input is accepted when it passes all tests of some route. -/
theorem accepts_iff_exists_mem_routes [DecidableEq α] {n : ℕ} (P : NBP ι α n) (x : ι → α) :
    P.Accepts x ↔ ∃ l ∈ P.routes, ∀ p ∈ l, x p.1 = p.2 := by
  rw [Accepts, pathCount_eq_countP, ← Nat.pos_iff_ne_zero, List.countP_pos_iff]
  simp

/-! ### Replacing tests -/

/-- Replace every contact of a program, testing `p`, by one wire to the same node for each label in
`τ p`: no wire if the list is empty, a rectifier for `none`, a contact for `some q`. Rectifiers
stay, and the nodes do not change. -/
def mapTests (τ : ι × α → List (Option (κ × β))) : {n : ℕ} → NBP ι α n → NBP κ β n
  | _, target => target
  | _, node P wires =>
    node (P.mapTests τ) (wires.flatMap fun w => (w.label.elim [none] τ).map (⟨w.head, ·⟩))

variable {τ : ι × α → List (Option (κ × β))}

private theorem mapTests_node {n : ℕ} (P : NBP ι α n) (wires : List (Wire ι α n)) :
    (P.node wires).mapTests τ =
      node (P.mapTests τ) (wires.flatMap fun w => (w.label.elim [none] τ).map (⟨w.head, ·⟩)) := by
  rw [mapTests]

private theorem reduceOption_cons (o : Option β) (c : List (Option β)) :
    (o :: c).reduceOption = o.toList ++ c.reduceOption := by
  cases o <;> simp [List.reduceOption_cons_of_none, List.reduceOption_cons_of_some]

/-- The paths of the new program are the paths of the old one, with a label chosen for each
test. -/
private theorem mem_tests_mapTests (τ : ι × α → List (Option (κ × β))) :
    ∀ {n : ℕ} (P : NBP ι α n) (v : Fin n) (l' : List (κ × β)),
      l' ∈ (P.mapTests τ).tests v ↔
        ∃ l ∈ P.tests v, ∃ c, List.Forall₂ (fun p o => o ∈ τ p) l c ∧ c.reduceOption = l'
  | _, target, _, l' => by simp [mapTests, tests, eq_comm]
  | _, node P wires, v, l' => by
    induction v using Fin.lastCases with
    | cast v => simp only [mapTests_node, tests_node_castSucc, mem_tests_mapTests τ P]
    | last =>
      have key (w : Wire ι α _) :
          (∃ o ∈ w.label.elim [none] τ, ∃ t ∈ (P.mapTests τ).tests w.head, o.toList ++ t = l') ↔
            ∃ t ∈ P.tests w.head, ∃ c,
              List.Forall₂ (fun p o => o ∈ τ p) (w.label.toList ++ t) c ∧ c.reduceOption = l' := by
        obtain ⟨h, _ | p⟩ := w
        · simpa using mem_tests_mapTests τ P h l'
        · simp only [Option.elim_some, Option.toList_some, List.singleton_append]
          refine ⟨fun ⟨o, ho, t, ht, hl⟩ => ?_, fun ⟨s, hs, c, hc, hl⟩ => ?_⟩
          · obtain ⟨s, hs, c, hc, rfl⟩ := (mem_tests_mapTests τ P h t).1 ht
            exact ⟨s, hs, o :: c, .cons ho hc, hl ▸ reduceOption_cons o c⟩
          · obtain ⟨o, c', ho, hc', rfl⟩ := List.forall₂_cons_left_iff.1 hc
            exact ⟨o, ho, c'.reduceOption, (mem_tests_mapTests τ P h _).2 ⟨s, hs, c', hc', rfl⟩,
              (reduceOption_cons o c').symm.trans hl⟩
      simp only [mapTests_node, tests_node_last, List.mem_flatMap, List.mem_map]
      refine ⟨fun ⟨_, ⟨w, hw, o, ho, rfl⟩, t, ht, e⟩ => ?_, fun ⟨_, ⟨w, hw, t', ht', rfl⟩, h⟩ => ?_⟩
      · obtain ⟨t', ht', h⟩ := (key w).1 ⟨o, ho, t, ht, e⟩
        exact ⟨_, ⟨w, hw, t', ht', rfl⟩, h⟩
      · obtain ⟨o, ho, t, ht, e⟩ := (key w).2 ⟨t', ht', h⟩
        exact ⟨⟨w.head, o⟩, ⟨w, hw, o, ho, rfl⟩, t, ht, e⟩

/-- The routes of the new program are the routes of the old one, with a label chosen for each
test. -/
private theorem mem_routes_mapTests {n : ℕ} (P : NBP ι α n) (l' : List (κ × β)) :
    l' ∈ (P.mapTests τ).routes ↔
      ∃ l ∈ P.routes, ∃ c, List.Forall₂ (fun p o => o ∈ τ p) l c ∧ c.reduceOption = l' := by
  cases P with
  | target => exact mem_tests_mapTests τ (target : NBP ι α 1) 0 l'
  | node P wires =>
    rw [routes_node P wires, mapTests_node, routes_node, ← mapTests_node]
    exact mem_tests_mapTests τ (P.node wires) _ l'

/-- At each prefix, at most `r` signed tests from that prefix can have their coordinates queried
again in any continuation to a route. The live set depends on the prefix, including its values,
but must cover all continuations. -/
@[expose] def HasLiveBound {n : ℕ} (P : NBP ι α n) (r : ℕ) : Prop :=
  ∀ a : List (ι × α), ∃ D : Finset (ι × α), (∀ p ∈ D, p ∈ a) ∧ D.card ≤ r ∧
    ∀ b, a ++ b ∈ P.routes → ∀ p ∈ a, p.1 ∈ b.map Prod.fst → p ∈ D

/-- A program has live-test bound `0` if and only if it is syntactically read-once. -/
theorem hasLiveBound_zero_iff_isReadOnce {n : ℕ} {P : NBP ι α n} :
    P.HasLiveBound 0 ↔ P.IsReadOnce := by
  refine ⟨fun h l hl => List.pairwise_iff_getElem.2 fun i j hi hj hlt heq => ?_,
    fun h a => ⟨∅, by simp, le_rfl, fun b hab p hp hpb =>
      ((List.nodup_append.1 (List.map_append ▸ h _ hab)).2.2 _
        (List.mem_map_of_mem hp) _ hpb rfl).elim⟩⟩
  obtain ⟨D, -, hcard, hlive⟩ := h (l.take (i + 1))
  have hi' : i < l.length := by simpa using hi
  have hj' : j < l.length := by simpa using hj
  have := Finset.card_pos.2 ⟨_, hlive _ (by rwa [List.take_append_drop]) _
    (List.mem_iff_getElem.2 ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩)
    (List.mem_map.2 ⟨l[j], List.mem_iff_getElem.2
      ⟨j - (i + 1), by rw [List.length_drop]; omega, by simp [Nat.add_sub_cancel' hlt]⟩,
      by simpa using heq.symm⟩)⟩
  omega

/-- Relabeling the values injectively preserves the live-test bound. -/
theorem HasLiveBound.mapValues {n r : ℕ} {P : NBP ι α n} (h : P.HasLiveBound r)
    {f : α → β} (hf : Function.Injective f) :
    (P.mapTests fun p => [some (p.1, f p.2)]).HasLiveBound r := by
  let g : ι × α ↪ ι × β :=
    ⟨fun p => (p.1, f p.2), fun _ _ h => Prod.ext (Prod.mk.inj h).1 (hf (Prod.mk.inj h).2)⟩
  have hg (p : ι × α) : g p = (p.1, f p.2) := rfl
  have hroutes {l' : List (ι × β)} (hl' : l' ∈ (P.mapTests fun p => [some (p.1, f p.2)]).routes) :
      ∃ l ∈ P.routes, l.map g = l' := by
    obtain ⟨l, hl, c, hc, rfl⟩ := (mem_routes_mapTests P _).1 hl'
    refine ⟨l, hl, ?_⟩
    clear hl hl'
    induction hc with
    | nil => rfl
    | @cons _ o _ _ ho _ ih =>
      rw [List.mem_singleton] at ho
      subst o
      simp [List.reduceOption_cons_of_some, ih, hg]
  intro a
  by_cases ha : ∃ a₀ : List (ι × α), a₀.map g = a
  · obtain ⟨a₀, rfl⟩ := ha
    obtain ⟨D, hsub, hcard, hlive⟩ := h a₀
    refine ⟨D.map g, fun p hp => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
        exact List.mem_map_of_mem (hsub q hq),
      (Finset.card_map g).trans_le hcard, fun b hab p hp hpb => ?_⟩
    obtain ⟨l, hl, hlg⟩ := hroutes hab
    have ha₀ : l.take a₀.length = a₀ := (List.map_injective_iff.2 g.injective) (by
      rw [List.map_take, hlg, ← List.length_map (f := g), List.take_left])
    have hdrop : (l.drop a₀.length).map g = b := by
      rw [List.map_drop, hlg, ← List.length_map (f := g), List.drop_left]
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    refine Finset.mem_map.2 ⟨q, hlive _
      (by rwa [← List.take_append_drop a₀.length l, ha₀] at hl) q hq ?_, rfl⟩
    simpa only [← hdrop, List.map_map, Function.comp_def, hg] using hpb
  · exact ⟨∅, by simp, Nat.zero_le _, fun b hab =>
      let ⟨l, _, hlg⟩ := hroutes hab
      (ha ⟨l.take a.length, by rw [List.map_take, hlg, List.take_left]⟩).elim⟩

-- Boundary witness: `HasLiveBound 1` strictly extends `IsReadOnce` (`HasLiveBound 0`) on an
-- input-reading program that rereads coordinate `0` after testing coordinate `1`.
private example :
    let P : NBP (Fin 2) Bool 4 :=
      NBP.target
        |>.node [⟨0, some (0, true)⟩]
        |>.node [⟨1, some (1, true)⟩]
        |>.node [⟨2, some (0, true)⟩, ⟨0, some (1, false)⟩]
    P.HasLiveBound 1 ∧ ¬ P.HasLiveBound 0 ∧
      P.Accepts (fun _ => true) ∧ ¬ P.Accepts (fun i => decide (i = 1)) := by
  intro P
  have hroutes : P.routes = [[(0, true), (1, true), (0, true)], [(1, false)]] := by decide
  have honly : ∀ a b, a ++ b ∈ P.routes → ∀ p ∈ a, p.1 ∈ b.map Prod.fst → p = (0, true) := by
    intro a b hab p hp hpb
    rw [hroutes] at hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with hab | hab
    · rcases a with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | w⟩⟩⟩ <;>
        simp only [List.cons_append, List.nil_append, List.cons.injEq, reduceCtorEq,
          and_false] at hab
      · simp_all
      · obtain ⟨rfl, rfl⟩ := hab
        simp_all
      · obtain ⟨rfl, rfl, rfl⟩ := hab
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil] at hp hpb
        rcases hp with rfl | rfl <;> simp_all
      · simp_all
    · rcases a with _ | ⟨x, _ | w⟩ <;> simp_all
  refine ⟨fun a => ?_, ?_, by decide, by decide⟩
  · by_cases hmem : ((0 : Fin 2), true) ∈ a
    · exact ⟨{(0, true)}, by simp [hmem], by simp, fun b hab p hp hpb =>
        Finset.mem_singleton.2 (honly a b hab p hp hpb)⟩
    · exact ⟨∅, by simp, Nat.zero_le _, fun b hab p hp hpb =>
        absurd (honly a b hab p hp hpb ▸ hp) hmem⟩
  · rw [hasLiveBound_zero_iff_isReadOnce]
    decide

private theorem exists_forall₂_iff (y : κ → β) (l : List (ι × α)) :
    (∃ c, List.Forall₂ (fun p o => o ∈ τ p) l c ∧ ∀ q ∈ c.reduceOption, y q.1 = q.2) ↔
      ∀ p ∈ l, ∃ o ∈ τ p, ∀ q ∈ o, y q.1 = q.2 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.forall_mem_cons, ← ih]
    constructor
    · rintro ⟨c, hc, h⟩
      obtain ⟨o, c', ho, hc', rfl⟩ := List.forall₂_cons_left_iff.1 hc
      rw [reduceOption_cons] at h
      obtain ⟨h₁, h₂⟩ := List.forall_mem_append.1 h
      exact ⟨⟨o, ho, fun q hq => h₁ q (Option.mem_toList.2 hq)⟩, c', hc', h₂⟩
    · rintro ⟨⟨o, ho, h₁⟩, c, hc, h₂⟩
      refine ⟨o :: c, .cons ho hc, ?_⟩
      rw [reduceOption_cons]
      exact List.forall_mem_append.2 ⟨fun q hq => h₁ q (Option.mem_toList.1 hq), h₂⟩

/-- The new program accepts `y` when some route of the old one has, for each of its tests, a chosen
label that `y` passes. -/
theorem accepts_mapTests_iff [DecidableEq β] {n : ℕ} (P : NBP ι α n) (y : κ → β) :
    (P.mapTests τ).Accepts y ↔ ∃ l ∈ P.routes, ∀ p ∈ l, ∃ o ∈ τ p, ∀ q ∈ o, y q.1 = q.2 := by
  rw [accepts_iff_exists_mem_routes]
  constructor
  · rintro ⟨l', hl', h⟩
    obtain ⟨l, hl, c, hc, rfl⟩ := (mem_routes_mapTests P _).1 hl'
    exact ⟨l, hl, (exists_forall₂_iff y l).1 ⟨c, hc, h⟩⟩
  · rintro ⟨l, hl, h⟩
    obtain ⟨c, hc, h⟩ := (exists_forall₂_iff y l).2 h
    exact ⟨_, (mem_routes_mapTests P _).2 ⟨l, hl, c, hc, rfl⟩, h⟩

/-- **Substitution.** If `y` passes some label in `τ p` exactly when `x` passes `p`, then the new
program accepts `y` exactly when the old one accepts `x`. -/
theorem accepts_mapTests_of_forall [DecidableEq α] [DecidableEq β] {x : ι → α} {y : κ → β}
    (h : ∀ p : ι × α, (∃ o ∈ τ p, ∀ q ∈ o, y q.1 = q.2) ↔ x p.1 = p.2) {n : ℕ}
    (P : NBP ι α n) : (P.mapTests τ).Accepts y ↔ P.Accepts x := by
  rw [accepts_mapTests_iff, accepts_iff_exists_mem_routes]
  simp only [h]

/-- Replacing tests preserves the read-once condition when new tests on one coordinate come only
from old tests on one coordinate. -/
theorem IsReadOnce.mapTests {n : ℕ} {P : NBP ι α n} (hP : P.IsReadOnce)
    (hτ : ∀ p p' q q', some q ∈ τ p → some q' ∈ τ p' → q.1 = q'.1 → p.1 = p'.1) :
    (P.mapTests τ).IsReadOnce := by
  intro l' hl'
  obtain ⟨l, hl, c, hc, rfl⟩ := (mem_routes_mapTests P _).1 hl'
  have h := hP l hl
  clear hl hl'
  induction hc with
  | nil => simp
  | @cons p o l c ho hc ih =>
    rw [List.map_cons, List.nodup_cons] at h
    cases o with
    | none => simpa [List.reduceOption_cons_of_none] using ih h.2
    | some q =>
      rw [List.reduceOption_cons_of_some, List.map_cons, List.nodup_cons]
      refine ⟨fun hq => ?_, ih h.2⟩
      obtain ⟨q', hq', e⟩ := List.mem_map.1 hq
      obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.1 (List.reduceOption_mem_iff.1 hq')
      exact h.1 (List.mem_map.2 ⟨l[i]'(hc.length_eq ▸ hi), List.getElem_mem _,
        hτ _ _ _ _ (hqi ▸ hc.get (hc.length_eq ▸ hi) hi) ho e⟩)

/-- If each test is replaced by at most `k` contacts, the size grows at most `k` times. -/
theorem size_mapTests_le {k : ℕ} (hτ : ∀ p, (τ p).countP Option.isSome ≤ k) :
    ∀ {n : ℕ} (P : NBP ι α n), (P.mapTests τ).size ≤ k * P.size
  | _, target => by simp [mapTests, size]
  | _, node P wires => by
    rw [mapTests_node]
    simp only [size, Nat.mul_add]
    refine Nat.add_le_add (size_mapTests_le hτ P) ?_
    induction wires with
    | nil => simp
    | cons w wires ih =>
      have h : ((w.label.elim [none] τ).map fun o => (⟨w.head, o⟩ : Wire κ β _)).countP
          (·.label.isSome) ≤ k * if w.label.isSome then 1 else 0 := by
        obtain ⟨h, _ | p⟩ := w
        · simp
        · simpa [List.countP_map, Function.comp_def] using hτ p
      rw [List.flatMap_cons, List.countP_append, List.countP_cons, Nat.mul_add]
      omega

/-! ### Total and partial inputs -/

/-- Let a program read partial inputs, `y i = none` standing for an undetermined value: each
contact testing `x i = a` becomes two contacts, testing `y i = some a` and `y i = none`. -/
def toPartial {n : ℕ} (P : NBP ι α n) : NBP ι (Option α) n :=
  P.mapTests fun p => [some (p.1, some p.2), some (p.1, none)]

/-- Restrict a program on partial inputs to total ones: a contact testing `y i = some a` becomes
the contact testing `x i = a`, and contacts testing `y i = none` are deleted. -/
def toTotal {n : ℕ} (Q : NBP ι (Option α) n) : NBP ι α n :=
  Q.mapTests fun p => p.2.elim [] fun a => [some (p.1, a)]

/-- Reading partial inputs preserves the read-once condition. -/
theorem IsReadOnce.toPartial {n : ℕ} {P : NBP ι α n} (hP : P.IsReadOnce) :
    P.toPartial.IsReadOnce :=
  hP.mapTests fun _ _ _ _ h h' e => by
    simp only [List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at h h'
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> exact e

/-- Restricting to total inputs preserves the read-once condition. -/
theorem IsReadOnce.toTotal {n : ℕ} {Q : NBP ι (Option α) n} (hQ : Q.IsReadOnce) :
    Q.toTotal.IsReadOnce :=
  hQ.mapTests fun ⟨_, a⟩ ⟨_, a'⟩ _ _ h h' e => by cases a <;> cases a' <;> simp_all

/-- Reading partial inputs at most doubles the size. -/
theorem size_toPartial_le {n : ℕ} (P : NBP ι α n) : P.toPartial.size ≤ 2 * P.size :=
  size_mapTests_le (fun _ => by simp) P

/-- Restricting to total inputs does not increase the size. -/
theorem size_toTotal_le {n : ℕ} (Q : NBP ι (Option α) n) : Q.toTotal.size ≤ Q.size :=
  (size_mapTests_le (k := 1) (fun ⟨_, a⟩ => by cases a <;> simp) Q).trans_eq (one_mul _)

/-- The restriction accepts a total input when the program accepts it as a partial input. -/
theorem accepts_toTotal [DecidableEq α] {n : ℕ} (Q : NBP ι (Option α) n) (x : ι → α) :
    Q.toTotal.Accepts x ↔ Q.Accepts (some ∘ x) :=
  accepts_mapTests_of_forall (fun ⟨_, a⟩ => by cases a <;> simp) Q

/-- **Guessing an extension** [Glinskih, Theorem 23][Glinskih2024]: for a read-once program, the
program on partial inputs accepts `y` exactly when the original accepts some total input extending
`y`. -/
theorem accepts_toPartial_iff [DecidableEq α] [Nonempty α] {n : ℕ} {P : NBP ι α n}
    (hP : P.IsReadOnce) (y : ι → Option α) :
    P.toPartial.Accepts y ↔ ∃ x : ι → α, (∀ i a, y i = some a → x i = a) ∧ P.Accepts x := by
  rw [toPartial, accepts_mapTests_iff]
  simp only [show ∀ p : ι × α, (∃ o ∈ [some (p.1, some p.2), some (p.1, none)],
      ∀ q ∈ o, y q.1 = q.2) ↔ y p.1 = some p.2 ∨ y p.1 = none from fun p => by simp,
    accepts_iff_exists_mem_routes]
  refine ⟨fun ⟨l, hl, h⟩ => by
    classical
    refine ⟨fun i => (y i).getD (if e : ∃ a, (i, a) ∈ l then e.choose else Classical.arbitrary α),
      fun i a e => by simp [e], l, hl, fun p hp => ?_⟩
    rcases h p hp with e | e
    · simp [e]
    · have e' : ∃ a, (p.1, a) ∈ l := ⟨p.2, hp⟩
      simp only [e, Option.getD_none, dite_eq_left e']
      exact congrArg Prod.snd (List.inj_on_of_nodup_map (hP l hl) e'.choose_spec hp rfl),
    fun ⟨x, hx, l, hl, h⟩ => ⟨l, hl, fun p hp => by
      cases e : y p.1 with
      | none => exact .inr rfl
      | some a => exact .inl (congrArg some ((hx _ _ e).symm.trans (h p hp)))⟩⟩

/-! ### Contacts and cuts -/

/-- The contacts of a program, each with the node it leaves. -/
@[expose] def contacts : {n : ℕ} → NBP ι α n → List (Fin n × (ι × α))
  | _, target => []
  | _, node P wires =>
    P.contacts.map (Prod.map Fin.castSucc id) ++
      wires.filterMap fun w => w.label.map (Fin.last _, ·)

/-- The size of a program is its number of contacts. -/
theorem length_contacts : ∀ {n : ℕ} (P : NBP ι α n), P.contacts.length = P.size
  | _, target => by simp [contacts, size]
  | _, node P wires => by
    simp [contacts, size, length_contacts P, List.length_filterMap_eq_countP]

private theorem exists_cut_of_mem_tests :
    ∀ {n : ℕ} (P : NBP ι α n) (u : Fin n) {a b : List (ι × α)} {p : ι × α},
      a ++ p :: b ∈ P.tests u →
        ∃ v, (v, p) ∈ P.contacts ∧ p :: b ∈ P.tests v ∧ ∀ c ∈ P.tests v, a ++ c ∈ P.tests u
  | _, target, _, a, b, p, h => by simp [tests] at h
  | _, node P wires, u, a, b, p, h => by
    induction u using Fin.lastCases with
    | cast u =>
      obtain ⟨v, h₁, h₂, h₃⟩ := exists_cut_of_mem_tests P u (tests_node_castSucc P wires u ▸ h)
      exact ⟨v.castSucc, List.mem_append_left _ (List.mem_map.2 ⟨_, h₁, rfl⟩), by simpa using h₂,
        fun c hc => by rw [tests_node_castSucc] at hc ⊢; exact h₃ c hc⟩
    | last =>
      obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 (tests_node_last P wires ▸ h)
      obtain ⟨t, ht, e⟩ := List.mem_map.1 h
      have deeper (a' : List (ι × α)) (ht' : t = a' ++ p :: b)
          (ha : ∀ s, w.label.toList ++ (a' ++ s) = a ++ s) :
          ∃ v, (v, p) ∈ (P.node wires).contacts ∧ p :: b ∈ (P.node wires).tests v ∧
            ∀ c ∈ (P.node wires).tests v, a ++ c ∈ (P.node wires).tests (Fin.last _) := by
        subst ht'
        obtain ⟨v, h₁, h₂, h₃⟩ := exists_cut_of_mem_tests P w.head ht
        exact ⟨v.castSucc, List.mem_append_left _ (List.mem_map.2 ⟨_, h₁, rfl⟩),
          by simpa using h₂, fun c hc => by
            rw [tests_node_castSucc] at hc
            rw [tests_node_last, ← ha]
            exact List.mem_flatMap.2 ⟨w, hw, List.mem_map_of_mem (h₃ c hc)⟩⟩
      cases hl : w.label with
      | none => exact deeper a (by simpa [hl] using e) (by simp [hl])
      | some q =>
        cases a with
        | nil =>
          obtain ⟨rfl, rfl⟩ : q = p ∧ t = b := by simpa [hl] using e
          exact ⟨Fin.last _, List.mem_append_right _ (List.mem_filterMap.2 ⟨w, hw, by simp [hl]⟩),
            tests_node_last P wires ▸
              List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨t, ht, by simp [hl]⟩⟩,
            fun _ hc => hc⟩
        | cons q' a =>
          obtain ⟨rfl, e'⟩ : q = q' ∧ t = a ++ p :: b := by simpa [hl] using e
          exact deeper a e' (by simp [hl])

/-- **Cutting a route at a contact.** If a route runs through the tests `a`, then `p`, then `b`,
then some node with a contact testing `p` has a path to the target with the tests `p :: b`, and
every path from that node to the target continues the beginning `a` to a route. -/
theorem exists_cut_of_mem_routes {n : ℕ} (P : NBP ι α n) {a b : List (ι × α)} {p : ι × α}
    (h : a ++ p :: b ∈ P.routes) :
    ∃ v, (v, p) ∈ P.contacts ∧ p :: b ∈ P.tests v ∧ ∀ c ∈ P.tests v, a ++ c ∈ P.routes := by
  cases P with
  | target => simp [routes] at h
  | node P wires =>
    rw [routes_node] at h ⊢
    exact exists_cut_of_mem_tests _ _ h

/-! ### Querying nodes -/

/-- The number of nodes of a program that have a contact. -/
@[expose] def contactNodes : {n : ℕ} → NBP ι α n → ℕ
  | _, target => 0
  | _, node P wires => P.contactNodes + if wires.any (·.label.isSome) then 1 else 0

/-- The contacts of each node test one coordinate, with a different letter each, as at a node that
queries a variable and has one edge for each of its values. A program made of such querying nodes
and unlabelled guessing nodes, with the edges to a rejecting sink left out, has this form, and
`NBP.contactNodes` is at most its number of querying nodes. -/
@[expose] def IsQuerying : {n : ℕ} → NBP ι α n → Prop
  | _, target => True
  | _, node P wires =>
    P.IsQuerying ∧ (wires.filterMap (·.label)).Pairwise fun p q => p.1 = q.1 ∧ p.2 ≠ q.2

/-- A querying program has at most one contact for each letter at each node that has contacts. -/
theorem IsQuerying.size_le [Fintype α] :
    ∀ {n : ℕ} {P : NBP ι α n}, P.IsQuerying → P.size ≤ Fintype.card α * P.contactNodes
  | _, target, _ => by simp [size]
  | _, node P wires, h => by
    rw [IsQuerying] at h
    obtain ⟨hP, hw⟩ := h
    have key : wires.countP (·.label.isSome) ≤
        Fintype.card α * if wires.any (·.label.isSome) then 1 else 0 := by
      split
      · have hnd : ((wires.filterMap (·.label)).map Prod.snd).Nodup :=
          List.pairwise_map.2 (hw.imp fun h => h.2)
        simpa [List.length_filterMap_eq_countP] using hnd.length_le_card
      · rename_i hany
        simp only [List.any_eq_true, not_exists, not_and] at hany
        simp [List.countP_eq_zero.2 hany]
    simp only [size, contactNodes, Nat.mul_add]
    exact Nat.add_le_add hP.size_le key

/-- No program has more nodes with contacts than contacts. -/
theorem contactNodes_le_size : ∀ {n : ℕ} (P : NBP ι α n), P.contactNodes ≤ P.size
  | _, target => by simp [contactNodes, size]
  | _, node P wires => Nat.add_le_add (contactNodes_le_size P) (by
      split
      · exact List.countP_pos_iff.2 (List.any_eq_true.1 ‹_›)
      · exact Nat.zero_le _)

/-! ### Programs with given routes -/

/-- A program can be extended by a chain of contacts testing a given sequence. -/
private theorem exists_chain {n : ℕ} (P : NBP ι α (n + 1)) (l : List (ι × α)) :
    ∃ (m : ℕ) (Q : NBP ι α (m + 1)) (e : Fin (n + 1) → Fin (m + 1)) (top : Fin (m + 1)),
      (∀ v, Q.tests (e v) = P.tests v) ∧ Q.tests top = [l] ∧ Q.size = P.size + l.length ∧
        (P.IsQuerying → Q.IsQuerying) := by
  induction l with
  | nil => exact ⟨n, P, id, 0, fun _ => rfl, tests_zero P, rfl, id⟩
  | cons p l ih =>
    obtain ⟨m, Q, e, top, he, htop, hsize, hq⟩ := ih
    exact ⟨m + 1, Q.node [⟨top, some p⟩], fun v => (e v).castSucc, Fin.last _,
      fun v => (tests_node_castSucc ..).trans (he v), by simp [htop],
      by simp [size, hsize, Nat.add_assoc], fun h => by simp [IsQuerying, hq h]⟩

/-- A program can be built with a node for each of the given sequences. -/
private theorem exists_tops (L : List (List (ι × α))) :
    ∃ (n : ℕ) (P : NBP ι α (n + 1)) (tops : List (Fin (n + 1))),
      tops.map P.tests = L.map (fun l => [l]) ∧ P.size = (L.map List.length).sum ∧
        P.IsQuerying := by
  induction L with
  | nil => exact ⟨0, target, [], rfl, by simp [size], by simp [IsQuerying]⟩
  | cons l L ih =>
    obtain ⟨n, P, tops, ht, hs, hq⟩ := ih
    obtain ⟨m, Q, e, top, he, htop, hsize, hq'⟩ := exists_chain P l
    refine ⟨m, Q, top :: tops.map e, ?_, by simp [hsize, hs, Nat.add_comm], hq' hq⟩
    rw [List.map_cons, List.map_cons, htop, List.map_map, ← ht]
    exact congrArg _ (List.map_congr_left fun v _ => he v)

/-- Every finite list of test sequences is the list of routes of a program with one contact for
each test: a source with a rectifier to a chain of contacts for each sequence. -/
theorem exists_routes_eq (L : List (List (ι × α))) :
    ∃ (n : ℕ) (P : NBP ι α n), P.routes = L ∧ P.size = (L.map List.length).sum ∧
      P.IsQuerying := by
  obtain ⟨n, P, tops, ht, hs, hq⟩ := exists_tops L
  refine ⟨n + 2, P.node (tops.map (⟨·, none⟩)), ?_, ?_,
    by simp [IsQuerying, hq, List.filterMap_map]⟩
  · rw [routes_node, tests_node_last, List.flatMap_map]
    simp only [Option.toList_none, List.nil_append, List.map_id']
    rw [List.flatMap_def, ht, ← List.flatMap_def, List.flatMap_singleton']
  · simp [size, hs, List.countP_map, Function.comp_def]

/-- A finite set of inputs is accepted by a read-once program with one contact for each of its
members and each coordinate. -/
theorem exists_isReadOnce_accepts_iff_mem [Fintype ι] [DecidableEq α] (F : Finset (ι → α)) :
    ∃ (n : ℕ) (P : NBP ι α n), P.IsReadOnce ∧ P.size = F.card * Fintype.card ι ∧
      P.IsQuerying ∧ ∀ x, P.Accepts x ↔ x ∈ F := by
  obtain ⟨n, P, hr, hs, hq⟩ := exists_routes_eq
    (F.toList.map fun f => (Finset.univ : Finset ι).toList.map fun i => (i, f i))
  refine ⟨n, P, fun l hl => ?_, by simp [hs, Function.comp_def, List.map_const', Finset.card_univ],
    hq, fun x => ?_⟩
  · obtain ⟨f, -, rfl⟩ := List.mem_map.1 (hr ▸ hl)
    simpa [Function.comp_def] using Finset.nodup_toList _
  · rw [accepts_iff_exists_mem_routes, hr]
    refine ⟨fun ⟨l, hl, h⟩ => ?_, fun hx => ⟨_, List.mem_map.2 ⟨x, Finset.mem_toList.2 hx, rfl⟩,
      fun p hp => let ⟨_, _, h⟩ := List.mem_map.1 hp; h ▸ rfl⟩⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hl
    have : x = f := funext fun i =>
      h (i, f i) (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩)
    exact this ▸ Finset.mem_toList.1 hf

end NBP

end Cslib.BranchingPrograms
