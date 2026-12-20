/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ControlledGrammar.Parallel
public import CslibFrontier.Computability.Languages.ET0L
import Mathlib.Data.Finset.Union

/-!
# Indian parallel languages are ET0L languages

[Dassow, Păun, and Salomaa, Theorem 2.9 iii)][DassowPaunSalomaa1997] proves
`L(IP) ⊆ L(EDT0L)`: for an Indian parallel grammar `G`, each production `p = A → w` becomes the
table `h_p` with `h_p(A) = w` and `h_p(x) = x` for every other symbol `x`. The source states that
a step `u ⇒_p v` of `G` is exactly `h_p(u) = v`; this relies on its convention that a step
rewrites all `n ≥ 0` occurrences of `A`, so a step with `n = 0` leaves `u` unchanged.

This module carries out that construction with the repository's `ET0LSystem`. The working
alphabet consists of the start symbol and every symbol occurring in a production, and one extra
identity table makes `numTables` positive.

**Deviation from the source's one-step correspondence.** The repository's
`ContextFreeRule.IndianParallelStep` requires at least one occurrence of `A`, so here a step
`u ⇒_p v` implies `h_p(u) = v`, but not conversely: if `A` does not occur in `u`, then
`h_p(u) = u` while `G` has no `p`-step from `u`. For example, with `S → AA` the table
`h_{S → AA}` fixes the reachable word `AA`, but no `S → AA` step applies to `AA` since `S` is
absent. Such applications, and every application of the extra identity table, leave the word
unchanged, so the backward simulation skips them. The generated languages are therefore still
equal (`language_indianParallelET0L`), although single table steps and single grammar steps do
not correspond one-to-one.

**ET0L versus EDT0L.** Every table of the constructed system has exactly one rule per symbol
(`indianParallelET0L_deterministic`), so it is an EDT0L system. The repository defines no
separate EDT0L family. The class-level statement `IsIndianParallel.isET0L` therefore states only
membership in the larger `ET0L` family. The source's inclusion `L(IP) ⊆ L(EDT0L)` follows from
`language_indianParallelET0L` and `indianParallelET0L_deterministic` together, which concern the
same exported system `indianParallelET0L g` for every grammar `g`, erasing productions included.
Properness of the inclusion is not formalized.

## Main definitions

* `Cslib.Language.indianParallelET0L`: the `ET0LSystem` simulating Indian parallel derivations
  of `G`.

## Main results

* `Cslib.Language.language_indianParallelET0L`: the system generates `G.indianParallelLanguage`.
* `Cslib.Language.indianParallelET0L_deterministic`: every table of the system has exactly one
  rule per symbol of its alphabet.
* `Cslib.Language.IsIndianParallel.isET0L`: every Indian parallel language is ET0L.

## References

* [J. Dassow, G. Păun, and A. Salomaa, *Grammars with Controlled Derivations*, Handbook of Formal
  Languages, Vol. 2, Ch. 3][DassowPaunSalomaa1997]
-/

public section

/-! The construction's helpers are private and stay in `ContextFreeGrammar` for dot notation; the
exported system and its theorems live in `Cslib.Language`. -/

namespace ContextFreeGrammar

open Cslib Cslib.Language

variable {T : Type*} (g : ContextFreeGrammar T)

open Classical in
/-- The working alphabet: the start symbol and every symbol occurring in a production. -/
private noncomputable def ipAlphabet : Finset (Symbol T g.NT) :=
  insert (.nonterminal g.initial)
    (g.rules.biUnion fun r => insert (.nonterminal r.input) r.output.toFinset)

open Classical in
/-- The deterministic table `h_p` of a production `p = A → w`: `A ↦ w`, every other symbol of
the working alphabet is copied. -/
private noncomputable def ipTable (p : ContextFreeRule T g.NT) : Finset (ET0LRule T g.NT) :=
  g.ipAlphabet.image fun s => if s = .nonterminal p.input then ⟨s, p.output⟩ else ⟨s, [s]⟩

/-- The identity pseudo-production `S → S`, used for the extra identity table. -/
private def ipIdRule : ContextFreeRule T g.NT := ⟨g.initial, [.nonterminal g.initial]⟩

/-- The production behind table `j`: the `j`-th production, or `ipIdRule` past the end. -/
private noncomputable def ipRuleAt (j : ℕ) : ContextFreeRule T g.NT :=
  (g.rules.toList[j]?).getD g.ipIdRule

open Classical in
/-- The substitution `h_p` as a function on symbols. -/
private noncomputable def ipSubst (p : ContextFreeRule T g.NT) (s : Symbol T g.NT) :
    List (Symbol T g.NT) :=
  if s = .nonterminal p.input then p.output else [s]

/-- The symbols of a production occur in the working alphabet. -/
private theorem mem_ipAlphabet_of_mem_rules {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
    Symbol.nonterminal r.input ∈ g.ipAlphabet ∧ ∀ s ∈ r.output, s ∈ g.ipAlphabet := by
  classical
  refine ⟨?_, fun s hs => ?_⟩ <;>
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩)
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hs)

private theorem ipRuleAt_cases (j : ℕ) : g.ipRuleAt j ∈ g.rules ∨ g.ipRuleAt j = g.ipIdRule := by
  unfold ipRuleAt
  rcases h : g.rules.toList[j]? with _ | p
  · exact Or.inr rfl
  · exact Or.inl (Finset.mem_toList.mp (List.mem_of_getElem? h))

private theorem ipRuleAt_output_mem (j : ℕ) : ∀ s ∈ (g.ipRuleAt j).output, s ∈ g.ipAlphabet := by
  rcases g.ipRuleAt_cases j with h | h
  · exact (g.mem_ipAlphabet_of_mem_rules h).2
  · rw [h]
    simp [ipIdRule, ipAlphabet]

/-- The `ET0LSystem` simulating the Indian parallel derivations of `g`: one table `h_p` for
each production `p`, plus one identity table. -/
noncomputable def _root_.Cslib.Language.indianParallelET0L : ET0LSystem T where
  NT := g.NT
  alphabet := g.ipAlphabet
  initial := [.nonterminal g.initial]
  numTables := g.rules.toList.length + 1
  numTables_pos := Nat.succ_pos _
  tables j := g.ipTable (g.ipRuleAt j)
  initial_mem s hs := by
    classical
    rw [List.mem_singleton.mp hs]
    exact Finset.mem_insert_self _ _
  rules_mem j r hr := by
    classical
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    split_ifs with h
    · exact ⟨hs, g.ipRuleAt_output_mem j⟩
    · exact ⟨hs, by simpa using hs⟩
  complete j s hs := by
    classical
    refine ⟨_, Finset.mem_image_of_mem _ hs, ?_⟩
    split_ifs <;> rfl

/-! ### Table steps are applications of `h_p` -/

private theorem ipTable_mem_iff {p : ContextFreeRule T g.NT} {r : ET0LRule T g.NT} :
    r ∈ g.ipTable p ↔ r.input ∈ g.ipAlphabet ∧ r.output = g.ipSubst p r.input := by
  classical
  constructor
  · intro hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    unfold ipSubst
    split_ifs <;> simp_all
  · rintro ⟨hs, ho⟩
    refine Finset.mem_image.mpr ⟨r.input, hs, ?_⟩
    cases r
    unfold ipSubst at ho
    split_ifs at ho ⊢ <;> simp_all

/-- Each symbol of the alphabet has exactly one rule in `h_p`. -/
private theorem ipTable_deterministic (p : ContextFreeRule T g.NT) {s : Symbol T g.NT}
    (hs : s ∈ g.ipAlphabet) : ∃! r, r ∈ g.ipTable p ∧ r.input = s := by
  refine ⟨⟨s, g.ipSubst p s⟩, ⟨g.ipTable_mem_iff.mpr ⟨hs, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨s', o⟩ ⟨hr, rfl⟩
  rw [g.ipTable_mem_iff] at hr
  simp only at hr
  rw [hr.2]

private theorem eq_flatMap_of_tableStep {p : ContextFreeRule T g.NT} {u v : List (Symbol T g.NT)}
    (h : ET0LRule.TableStep (g.ipTable p) u v) : v = u.flatMap (g.ipSubst p) := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    rw [ih, List.flatMap_cons, (g.ipTable_mem_iff.mp hr).2]

private theorem tableStep_of_subset {p : ContextFreeRule T g.NT} {u : List (Symbol T g.NT)}
    (hu : ∀ s ∈ u, s ∈ g.ipAlphabet) :
    ET0LRule.TableStep (g.ipTable p) u (u.flatMap (g.ipSubst p)) := by
  induction u with
  | nil => exact .nil
  | cons s u ih =>
    rw [List.flatMap_cons]
    exact .cons (r := ⟨s, g.ipSubst p s⟩)
      (g.ipTable_mem_iff.mpr ⟨hu s (by simp), rfl⟩) (ih fun t ht => hu t (by simp [ht]))

private theorem flatMap_ipSubst_of_notMem {p : ContextFreeRule T g.NT} {u : List (Symbol T g.NT)}
    (hu : Symbol.nonterminal p.input ∉ u) : u.flatMap (g.ipSubst p) = u := by
  classical
  induction u with
  | nil => rfl
  | cons s u ih =>
    rw [List.mem_cons, not_or] at hu
    rw [List.flatMap_cons, ih hu.2]
    simp [ipSubst, Ne.symm hu.1]

private theorem flatMap_ipSubst_ipIdRule (u : List (Symbol T g.NT)) :
    u.flatMap (g.ipSubst g.ipIdRule) = u := by
  classical
  induction u with
  | nil => rfl
  | cons s u ih =>
    rw [List.flatMap_cons, ih]
    unfold ipSubst
    split_ifs with h <;> simp [ipIdRule, h]

private theorem replaceAll_iff_eq_flatMap_ipSubst {p : ContextFreeRule T g.NT}
    {u v : List (Symbol T g.NT)} :
    ReplaceAll (.nonterminal p.input) p.output u v ↔ v = u.flatMap (g.ipSubst p) := by
  classical
  rw [ReplaceAll.iff_eq_flatMap]
  rfl

/-! ### Language equality -/

private theorem toET0L_derives_of_indianParallelDerives {x : List (Symbol T g.NT)}
    (h : g.IndianParallelDerives [.nonterminal g.initial] x) :
    (indianParallelET0L g).Derives [.nonterminal g.initial] x ∧ ∀ s ∈ x, s ∈ g.ipAlphabet := by
  induction h with
  | refl =>
    classical
    refine ⟨.refl, fun s hs => ?_⟩
    rw [List.mem_singleton.mp hs]
    exact Finset.mem_insert_self _ _
  | @tail y z _ hstep ih =>
    obtain ⟨r, hr, _, hrep⟩ := hstep
    obtain ⟨hder, hy⟩ := ih
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp (Finset.mem_toList.mpr hr)
    have hlt : n < g.rules.toList.length := (List.getElem?_eq_some_iff.mp hn).1
    have hrule : g.ipRuleAt n = r := by simp [ipRuleAt, hn]
    rw [g.replaceAll_iff_eq_flatMap_ipSubst] at hrep
    subst hrep
    refine ⟨hder.tail ⟨⟨n, Nat.lt_succ_of_lt hlt⟩, ?_⟩, ?_⟩
    · change ET0LRule.TableStep (g.ipTable (g.ipRuleAt n)) _ _
      rw [hrule]
      exact g.tableStep_of_subset hy
    · intro s hs
      obtain ⟨t, ht, hst⟩ := List.mem_flatMap.mp hs
      classical
      unfold ipSubst at hst
      split_ifs at hst
      · exact (g.mem_ipAlphabet_of_mem_rules hr).2 s hst
      · rw [List.mem_singleton.mp hst]
        exact hy t ht

private theorem indianParallelDerives_of_toET0L_derives {x : List (Symbol T g.NT)}
    (h : (indianParallelET0L g).Derives [.nonterminal g.initial] x) :
    g.IndianParallelDerives [.nonterminal g.initial] x := by
  classical
  induction h with
  | refl => exact .refl
  | @tail y z _ hstep ih =>
    obtain ⟨j, hj⟩ := hstep
    have hz := g.eq_flatMap_of_tableStep hj
    subst hz
    rcases g.ipRuleAt_cases j with hp | hp
    · by_cases hmem : Symbol.nonterminal (g.ipRuleAt j).input ∈ y
      · exact ih.tail ⟨_, hp, hmem, g.replaceAll_iff_eq_flatMap_ipSubst.mpr rfl⟩
      · rwa [g.flatMap_ipSubst_of_notMem hmem]
    · change g.IndianParallelDerives _ (y.flatMap (g.ipSubst (g.ipRuleAt j)))
      rwa [hp, g.flatMap_ipSubst_ipIdRule]

/-- **The `ET0L` system `h_p` simulates `g`** ([Dassow, Păun, and Salomaa, proof of Theorem 2.9
iii)][DassowPaunSalomaa1997]): `L(G') = L(G)`. -/
theorem _root_.Cslib.Language.language_indianParallelET0L :
    (indianParallelET0L g).language = g.indianParallelLanguage := by
  ext w
  exact ⟨indianParallelDerives_of_toET0L_derives g,
    fun h => (toET0L_derives_of_indianParallelDerives g h).1⟩

/-- **The simulating system is deterministic** ([Dassow, Păun, and Salomaa, proof of
Theorem 2.9 iii)][DassowPaunSalomaa1997]): every table of `indianParallelET0L g` has exactly one
rule for each symbol of its alphabet, so it is an EDT0L system. -/
theorem _root_.Cslib.Language.indianParallelET0L_deterministic
    (j : Fin (indianParallelET0L g).numTables) {s : Symbol T (indianParallelET0L g).NT}
    (hs : s ∈ (indianParallelET0L g).alphabet) :
    ∃! r, r ∈ (indianParallelET0L g).tables j ∧ r.input = s :=
  g.ipTable_deterministic (g.ipRuleAt j) hs

/-- **Every Indian parallel language is an ET0L language** ([Dassow, Păun, and Salomaa,
Theorem 2.9 iii)][DassowPaunSalomaa1997], with deterministic tables, see
`indianParallelET0L_deterministic`). -/
theorem _root_.Cslib.Language.IsIndianParallel.isET0L {L : Language T}
    (h : IsIndianParallel L) : IsET0L L := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨indianParallelET0L g, language_indianParallelET0L g⟩

end ContextFreeGrammar
