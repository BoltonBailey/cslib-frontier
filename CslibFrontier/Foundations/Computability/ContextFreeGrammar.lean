/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/ContextFreeGrammar.lean`)

public import CslibFrontier.Init
public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Set.Countable
import Cslib.Foundations.Relation.Termination

/-!
# Derivations from concatenations and from single nonterminals

Mathlib's `ContextFreeGrammar.Derives` is closed under adding context on either side
(`Derives.append_left`, `Derives.append_right`). This file proves the converse decomposition:
a derivation from a concatenation `u ++ v` splits into independent derivations from `u` and
from `v`, the basic fact behind parse trees and the CYK algorithm. It also describes the
derivations from a terminal word (there are none but the trivial one) and from a single
nonterminal (the trivial one, or a first step by a rule).

Splitting lemmas of this kind appear in unmerged Mathlib work: `DerivesIn.append_split`, for
derivations of bounded length, in Loitzl and Dvořák's leanprover-community/mathlib4#19943
(closed), and the private special case `head_tail_split` (for `s :: ss`) in Mündler-Sasahara's
open leanprover-community/mathlib4#33601.

## Main definitions

* `ContextFreeGrammar.UnitStep`: one-step unit-rule reachability `A → B` on nonterminals.
* `Cslib.ForMathlib.Symbol.equivSum`: equivalence between `Symbol T N` and `T ⊕ N`.

## Main results

* `ContextFreeGrammar.relatesInSteps_append_split`: step-counting decomposition of derivations
  from `u ++ v` into derivations from `u` and `v`.
* `Cslib.ForMathlib.ContextFreeGrammar.derives_append_iff`: `u ++ v` derives `w` iff
  `w = x ++ y` with `u` deriving `x` and `v` deriving `y`; `Derives.append_split` is the forward
  direction and `Derives.append` the converse.
* `ContextFreeGrammar.relatesInSteps_map_terminal_iff`,
  `ContextFreeGrammar.derives_map_terminal_iff`: a word of terminals derives only itself (in `0`
  steps).
* `ContextFreeGrammar.normal_produces_iff`: a sentential form is normal (blocked) for `g` iff no
  rule of `g` has its left-hand side occurring in it.
* `ContextFreeGrammar.produces_nonterminal_iff`, `ContextFreeGrammar.derives_nonterminal_iff`:
  one-step rewrites and derivations from a single nonterminal.
* `ContextFreeGrammar.derives_of_unitReach`: reflexive-transitive unit-rule reachability implies
  derivation.
* `ContextFreeGrammar.exists_finset_terminal`: every context-free grammar generates words over a
  finite sub-alphabet of terminals.
* `Symbol.flatMap_terminal_eq`: flattening a terminal-preserving symbol-to-word map over a terminal
  word leaves it unchanged.
* `Symbol.map`, `ContextFreeRule.map`, `ContextFreeGrammar.produces_map_iff`,
  `ContextFreeGrammar.derives_map_iff`, `ContextFreeGrammar.derives_map_terminal_iff_of_closed`,
  `ContextFreeGrammar.language_eq_map`:
  invariance of derivations and generated languages under an arbitrary terminal map and an
  injective nonterminal map, including closed-subgrammar embeddings.
* `ContextFreeGrammar.Derives.terminal_mem`: terminals are never erased during a derivation.
* `Language.IsContextFree.of_finite`: every finite language is context-free.
* `Language.IsContextFree.exists_restrict_terminals`: restricting a context-free language whose
  words lie in a subalphabet `S` to a context-free language over `S`.
* `Language.countable_isContextFree`, `Language.countable_isContextFree_of_subset`: countability
  of context-free languages over a countable alphabet or countable subalphabet.
-/

public section

namespace ContextFreeGrammar

variable {T : Type*} {g : ContextFreeGrammar T}

/-- Step-counting version of `ContextFreeGrammar.Derives.append_split`: a derivation of length `n`
from `u ++ v` splits into derivations from `u` and `v` whose step counts sum to `n`. -/
theorem relatesInSteps_append_split {u v w : List (Symbol T g.NT)} {n : ℕ}
    (h : Relation.RelatesInSteps g.Produces (u ++ v) w n) :
    ∃ x y n₁ n₂, Relation.RelatesInSteps g.Produces u x n₁ ∧
      Relation.RelatesInSteps g.Produces v y n₂ ∧ n₁ + n₂ = n ∧ w = x ++ y := by
  induction h with
  | refl => exact ⟨u, v, 0, 0, .refl _, .refl _, rfl, rfl⟩
  | tail _ _ _ _ hp ih =>
    obtain ⟨x, y, n₁, n₂, hx, hy, hsum, rfl⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    rw [List.append_assoc, List.singleton_append, List.append_eq_append_iff] at hpq
    rcases hpq with ⟨c, rfl, rfl⟩ | ⟨_ | ⟨d, c⟩, rfl, hc⟩
    · refine ⟨x, c ++ r.output ++ q, n₁, n₂ + 1, hx, .tail _ _ _ _ hy ⟨r, hr, ?_⟩, by omega,
        by simp⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts r c q
    · rw [List.nil_append] at hc
      subst hc
      refine ⟨p, r.output ++ q, n₁, n₂ + 1, by simpa using hx, .tail _ _ _ _ hy ⟨r, hr, ?_⟩,
        by omega, by simp⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts r [] q
    · rw [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      refine ⟨p ++ r.output ++ c, y, n₁ + 1, n₂, .tail _ _ _ _ hx ⟨r, hr, ?_⟩, hy, by omega,
        by simp⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts r p c

/-- A derivation from a concatenation splits into derivations from the two parts. -/
theorem Derives.append_split {u v w : List (Symbol T g.NT)} (h : g.Derives (u ++ v) w) :
    ∃ x y, g.Derives u x ∧ g.Derives v y ∧ w = x ++ y := by
  obtain ⟨n, hn⟩ := h.relatesInSteps
  obtain ⟨x, y, _, _, hx, hy, -, rfl⟩ := relatesInSteps_append_split hn
  exact ⟨x, y, hx.reflTransGen, hy.reflTransGen, rfl⟩

/-- Derivations from two words combine into a derivation from their concatenation. -/
theorem Derives.append {u v x y : List (Symbol T g.NT)} (hu : g.Derives u x)
    (hv : g.Derives v y) : g.Derives (u ++ v) (x ++ y) :=
  (hu.append_right v).trans (hv.append_left x)

end ContextFreeGrammar

section

open ContextFreeGrammar

namespace Cslib.ForMathlib.ContextFreeGrammar

/-- `u ++ v` derives `w` exactly when `w` splits into a word derived from `u` followed by a word
derived from `v`. -/
theorem derives_append_iff {T : Type*} {g : ContextFreeGrammar T}
    {u v w : List (Symbol T g.NT)} :
    g.Derives (u ++ v) w ↔ ∃ x y, g.Derives u x ∧ g.Derives v y ∧ w = x ++ y :=
  ⟨Derives.append_split, fun ⟨_, _, hx, hy, h⟩ => h ▸ hx.append hy⟩

end Cslib.ForMathlib.ContextFreeGrammar

end

namespace ContextFreeGrammar

variable {T : Type*} {g : ContextFreeGrammar T}

/-- A word of terminals rewrites in `n` steps only to itself in `0` steps. -/
theorem relatesInSteps_map_terminal_iff {w : List T} {v : List (Symbol T g.NT)} {n : ℕ} :
    Relation.RelatesInSteps g.Produces (w.map Symbol.terminal) v n ↔
      v = w.map Symbol.terminal ∧ n = 0 := by
  constructor
  · intro h
    cases n with
    | zero => exact ⟨h.zero.symm, rfl⟩
    | succ _ =>
      obtain ⟨_, hu, -⟩ := h.succ'
      obtain ⟨r, -, hr⟩ := hu.exists_nonterminal_input_mem
      simp at hr
  · rintro ⟨rfl, rfl⟩
    exact .refl _

/-- A word of terminals derives only itself. -/
theorem derives_map_terminal_iff {w : List T} {v : List (Symbol T g.NT)} :
    g.Derives (w.map Symbol.terminal) v ↔ v = w.map Symbol.terminal := by
  refine ⟨fun h => ?_, fun h => h ▸ .refl _⟩
  obtain ⟨n, hn⟩ := h.relatesInSteps
  exact (relatesInSteps_map_terminal_iff.mp hn).1

/-- A sentential form `v` is normal (blocked) for `g` iff no rule of `g` has its left-hand side
occurring in `v`. -/
theorem normal_produces_iff (v : List (Symbol T g.NT)) :
    Relation.Normal g.Produces v ↔ ∀ r ∈ g.rules, Symbol.nonterminal r.input ∉ v := by
  rw [Relation.normal_iff]
  constructor
  · intro hnorm r hr hmem
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hmem
    have hrw := ContextFreeRule.rewrites_of_exists_parts r p q
    exact hnorm (p ++ r.output ++ q) ⟨r, hr, by simpa [List.append_assoc] using hrw⟩
  · intro hno w ⟨r, hr, hrw⟩
    exact hno r hr hrw.nonterminal_input_mem

/-- A single nonterminal `A` rewrites in one step to `v` exactly when `v` is the output of a rule
with input `A`. -/
theorem produces_nonterminal_iff {A : g.NT} {v : List (Symbol T g.NT)} :
    g.Produces [Symbol.nonterminal A] v ↔ ∃ r ∈ g.rules, r.input = A ∧ v = r.output := by
  constructor
  · rintro ⟨r, hr, hrw⟩
    obtain ⟨_ | ⟨_, _⟩, q, hpq, rfl⟩ := hrw.exists_parts
    · simp only [List.nil_append, List.singleton_append, List.cons.injEq,
        Symbol.nonterminal.injEq] at hpq
      obtain ⟨rfl, rfl⟩ := hpq
      exact ⟨r, hr, rfl, by simp⟩
    · simp at hpq
  · rintro ⟨r, hr, rfl, rfl⟩
    exact ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

/-- A single nonterminal `A` derives `w` exactly when `w = [A]` or some rule with input `A` has an
output deriving `w`. -/
theorem derives_nonterminal_iff {A : g.NT} {w : List (Symbol T g.NT)} :
    g.Derives [Symbol.nonterminal A] w ↔
      w = [Symbol.nonterminal A] ∨ ∃ r ∈ g.rules, r.input = A ∧ g.Derives r.output w := by
  rw [derives_iff_eq_or_head]
  refine or_congr eq_comm ⟨fun ⟨v, hv, hvw⟩ => ?_, fun ⟨r, hr, hA, hw⟩ => ?_⟩
  · obtain ⟨r, hr, hA, rfl⟩ := produces_nonterminal_iff.mp hv
    exact ⟨r, hr, hA, hvw⟩
  · exact ⟨r.output, produces_nonterminal_iff.mpr ⟨r, hr, hA, rfl⟩, hw⟩

/-- One-step unit-rule reachability on nonterminals of `g`: `g` has the unit rule `A → B`. -/
@[expose] def UnitStep (g : ContextFreeGrammar T) (A B : g.NT) : Prop :=
  ⟨A, [.nonterminal B]⟩ ∈ g.rules

/-- Reflexive-transitive unit-rule reachability implies derivation in `g`. -/
theorem derives_of_unitReach {A B : g.NT}
    (h : Relation.ReflTransGen (UnitStep g) A B) :
    g.Derives [.nonterminal A] [.nonterminal B] := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih =>
    exact ih.trans_produces (produces_nonterminal_iff.mpr ⟨_, hstep, rfl, rfl⟩)

/-- Every context-free grammar generates words over a finite sub-alphabet of terminals. -/
theorem exists_finset_terminal (g : ContextFreeGrammar T) :
    ∃ S : Finset T, ∀ w ∈ g.language, ∀ a ∈ w, a ∈ S := by
  classical
  let S : Finset T := (g.rules.toList.flatMap fun r =>
    r.output.filterMap fun s =>
      match s with | .terminal a => some a | .nonterminal _ => none).toFinset
  have hinv : ∀ {u v : List (Symbol T g.NT)}, g.Derives u v →
      (∀ a, Symbol.terminal a ∈ u → a ∈ S) → ∀ a, Symbol.terminal a ∈ v → a ∈ S := by
    intro u v hder hu
    induction hder with
    | refl => exact hu
    | tail _ hstep ih =>
      intro a ha
      obtain ⟨r, hr, hrw⟩ := hstep
      obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
      simp only [List.mem_append] at ha
      rcases ha with (hap | har) | haq
      · exact ih a (by rw [hpq]; simp [hap])
      · exact List.mem_toFinset.mpr (List.mem_flatMap.mpr
          ⟨r, Finset.mem_toList.mpr hr, List.mem_filterMap.mpr ⟨.terminal a, har, rfl⟩⟩)
      · exact ih a (by rw [hpq]; simp [haq])
  exact ⟨S, fun w hw a ha => hinv hw (fun _ hb => by simp at hb) a (List.mem_map_of_mem ha)⟩

end ContextFreeGrammar

namespace Symbol

/-- Flattening a terminal-preserving symbol-to-word map over a terminal word leaves the word
unchanged. -/
theorem flatMap_terminal_eq {T N₁ N₂ : Type*}
    (f : Symbol T N₁ → List (Symbol T N₂)) (ht : ∀ a, f (.terminal a) = [.terminal a])
    (w : List T) : (w.map Symbol.terminal).flatMap f = w.map Symbol.terminal := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ht, ih]

end Symbol

/-- Equivalence between `Symbol T N` and `T ⊕ N`. -/
@[expose] def Cslib.ForMathlib.Symbol.equivSum {T N : Type*} : Symbol T N ≃ T ⊕ N where
  toFun
    | .terminal a => .inl a
    | .nonterminal n => .inr n
  invFun
    | .inl a => .terminal a
    | .inr n => .nonterminal n
  left_inv s := by cases s <;> rfl
  right_inv x := by cases x <;> rfl

variable {T : Type*}

/-- Every finite language is context-free, generated by one nonterminal with a rule `S → w` for
each word `w` of the language. -/
theorem Language.IsContextFree.of_finite {L : Language T} (h : Set.Finite (α := List T) L) :
    L.IsContextFree := by
  classical
  obtain ⟨s, hs⟩ := Set.Finite.exists_finset_coe h
  refine ⟨⟨Unit, (), s.image fun w => ⟨(), w.map Symbol.terminal⟩⟩, Language.ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff, ← hs]
  change _ ↔ w ∈ s
  constructor
  · rintro (h | ⟨r, hr, -, hd⟩)
    · cases w <;> simp at h
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
      have hwv := ContextFreeGrammar.derives_map_terminal_iff.mp hd
      rwa [(List.map_injective_iff.mpr fun _ _ h => Symbol.terminal.inj h) hwv]
  · exact fun hw => .inr ⟨_, Finset.mem_image_of_mem _ hw, rfl, .refl _⟩

/-! ### Renaming symbols, terminal restriction, and countability -/

namespace Symbol

/-- Map terminals by `f` and nonterminals by `h`. -/
@[expose] def map {T₁ T₂ N₁ N₂ : Type*} (f : T₁ → T₂) (h : N₁ → N₂) :
    Symbol T₁ N₁ → Symbol T₂ N₂
  | .terminal t => .terminal (f t)
  | .nonterminal A => .nonterminal (h A)

end Symbol

namespace ContextFreeRule

/-- Map the terminals and nonterminals of a context-free rule. -/
@[expose] def map {T₁ T₂ N₁ N₂ : Type*} (f : T₁ → T₂) (h : N₁ → N₂)
    (r : ContextFreeRule T₁ N₁) : ContextFreeRule T₂ N₂ :=
  ⟨h r.input, r.output.map (Symbol.map f h)⟩

end ContextFreeRule

namespace ContextFreeGrammar

/-- A terminal symbol appearing in a sentential form is preserved by every derivation. -/
theorem Derives.terminal_mem {T : Type*} {g : ContextFreeGrammar T}
    {u v : List (Symbol T g.NT)} (h : g.Derives u v) {t : T} (ht : Symbol.terminal t ∈ u) :
    Symbol.terminal t ∈ v := by
  induction h with
  | refl => exact ht
  | tail _ hp ih =>
    obtain ⟨r, -, hrw⟩ := hp
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    rw [hpq] at ih
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at ih ⊢
    rcases ih with hp_mem | hq_mem
    · exact .inl (.inl hp_mem)
    · exact .inr hq_mem

private theorem produces_map_iff_of_closed {T₁ T₂ : Type*} {g₁ : ContextFreeGrammar T₁}
    {g₂ : ContextFreeGrammar T₂} {f : T₁ → T₂} {h : g₁.NT → g₂.NT} (hh : Function.Injective h)
    (hsub : ∀ r₁ ∈ g₁.rules, r₁.map f h ∈ g₂.rules)
    (hclosed : ∀ r₂ ∈ g₂.rules, ∀ A : g₁.NT, r₂.input = h A →
      ∃ r₁ ∈ g₁.rules, r₁.map f h = r₂)
    {u : List (Symbol T₁ g₁.NT)} {v' : List (Symbol T₂ g₂.NT)} :
    g₂.Produces (u.map (Symbol.map f h)) v' ↔
      ∃ v, v' = v.map (Symbol.map f h) ∧ g₁.Produces u v := by
  constructor
  · rintro ⟨r₂, hr₂, hrw⟩
    obtain ⟨p', q', hpq, rfl⟩ := hrw.exists_parts
    rw [List.append_assoc] at hpq
    obtain ⟨p, rest, rfl, rfl, hrest⟩ := List.map_eq_append_iff.mp hpq
    obtain ⟨mid, q, rfl, hmid, rfl⟩ := List.map_eq_append_iff.mp hrest
    obtain ⟨s, rfl, hs⟩ := List.map_eq_singleton_iff.mp hmid
    cases s with
    | terminal t => cases hs
    | nonterminal A =>
      have hinp : r₂.input = h A := (Symbol.nonterminal.inj hs).symm
      obtain ⟨r₁, hr₁, rfl⟩ := hclosed r₂ hr₂ A hinp
      obtain rfl : A = r₁.input := (hh hinp).symm
      exact ⟨p ++ r₁.output ++ q, by simp [ContextFreeRule.map], r₁, hr₁,
        by rw [← List.append_assoc]; exact ContextFreeRule.rewrites_of_exists_parts r₁ p q⟩
  · rintro ⟨v, rfl, r₁, hr₁, hrw⟩
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    exact ⟨r₁.map f h, hsub r₁ hr₁, by
      simpa [ContextFreeRule.map, Symbol.map, List.map_append] using
        ContextFreeRule.rewrites_of_exists_parts (r₁.map f h)
          (p.map (Symbol.map f h)) (q.map (Symbol.map f h))⟩

/-- Under an arbitrary terminal map `f` and an injective nonterminal map `h` matching the rule
sets, one-step production on a mapped sentential form corresponds bijectively to one-step
production in the source grammar. -/
theorem produces_map_iff {T₁ T₂ : Type*} {g₁ : ContextFreeGrammar T₁} {g₂ : ContextFreeGrammar T₂}
    {f : T₁ → T₂} {h : g₁.NT → g₂.NT} (hh : Function.Injective h)
    (hrules : ∀ r₂, r₂ ∈ g₂.rules ↔ ∃ r₁ ∈ g₁.rules, r₁.map f h = r₂)
    {u : List (Symbol T₁ g₁.NT)} {v' : List (Symbol T₂ g₂.NT)} :
    g₂.Produces (u.map (Symbol.map f h)) v' ↔
      ∃ v, v' = v.map (Symbol.map f h) ∧ g₁.Produces u v :=
  produces_map_iff_of_closed hh (fun r₁ hr₁ => (hrules _).mpr ⟨r₁, hr₁, rfl⟩)
    (fun r₂ hr₂ _ _ => (hrules r₂).mp hr₂)

private theorem derives_map_iff_of_closed {T₁ T₂ : Type*} {g₁ : ContextFreeGrammar T₁}
    {g₂ : ContextFreeGrammar T₂} {f : T₁ → T₂} {h : g₁.NT → g₂.NT} (hh : Function.Injective h)
    (hsub : ∀ r₁ ∈ g₁.rules, r₁.map f h ∈ g₂.rules)
    (hclosed : ∀ r₂ ∈ g₂.rules, ∀ A : g₁.NT, r₂.input = h A →
      ∃ r₁ ∈ g₁.rules, r₁.map f h = r₂)
    {u : List (Symbol T₁ g₁.NT)} {v' : List (Symbol T₂ g₂.NT)} :
    g₂.Derives (u.map (Symbol.map f h)) v' ↔
      ∃ v, v' = v.map (Symbol.map f h) ∧ g₁.Derives u v := by
  constructor
  · intro hd
    have key : ∀ {u' v'}, g₂.Derives u' v' →
        ∀ u, u' = u.map (Symbol.map f h) → ∃ v, v' = v.map (Symbol.map f h) ∧ g₁.Derives u v := by
      intro u' v' hder
      induction hder using Relation.ReflTransGen.head_induction_on with
      | refl => exact fun u hu => ⟨u, hu, .refl u⟩
      | head hp _ ih =>
        intro u hu
        obtain ⟨u₁, rfl, hp₁⟩ := (produces_map_iff_of_closed hh hsub hclosed).mp (hu ▸ hp)
        obtain ⟨v, hv, hrest⟩ := ih u₁ rfl
        exact ⟨v, hv, hp₁.trans_derives hrest⟩
    exact key hd u rfl
  · rintro ⟨v, rfl, hd⟩
    exact Relation.ReflTransGen.lift (List.map (Symbol.map f h))
      (fun _ _ hp => (produces_map_iff_of_closed hh hsub hclosed).mpr ⟨_, rfl, hp⟩) _ _ hd

/-- Under an arbitrary terminal map `f` and an injective nonterminal map `h` matching the rule
sets, derivations from a mapped sentential form correspond bijectively to derivations in the source
grammar. -/
theorem derives_map_iff {T₁ T₂ : Type*} {g₁ : ContextFreeGrammar T₁} {g₂ : ContextFreeGrammar T₂}
    {f : T₁ → T₂} {h : g₁.NT → g₂.NT} (hh : Function.Injective h)
    (hrules : ∀ r₂, r₂ ∈ g₂.rules ↔ ∃ r₁ ∈ g₁.rules, r₁.map f h = r₂)
    {u : List (Symbol T₁ g₁.NT)} {v' : List (Symbol T₂ g₂.NT)} :
    g₂.Derives (u.map (Symbol.map f h)) v' ↔
      ∃ v, v' = v.map (Symbol.map f h) ∧ g₁.Derives u v :=
  derives_map_iff_of_closed hh (fun r₁ hr₁ => (hrules _).mpr ⟨r₁, hr₁, rfl⟩)
    (fun r₂ hr₂ _ _ => (hrules r₂).mp hr₂)

/-- Under an injective nonterminal embedding `h` whose image forms a closed subgrammar of `g₂`,
a mapped sentential form derives a terminal word `w` in `g₂` iff the original sentential form
derives `w` in `g₁`. -/
theorem derives_map_terminal_iff_of_closed {T : Type*} {g₁ g₂ : ContextFreeGrammar T}
    {h : g₁.NT → g₂.NT} (hh : Function.Injective h)
    (hsub : ∀ r₁ ∈ g₁.rules, r₁.map id h ∈ g₂.rules)
    (hclosed : ∀ r₂ ∈ g₂.rules, ∀ A : g₁.NT, r₂.input = h A →
      ∃ r₁ ∈ g₁.rules, r₁.map id h = r₂)
    {u : List (Symbol T g₁.NT)} {w : List T} :
    g₂.Derives (u.map (Symbol.map id h)) (w.map Symbol.terminal) ↔
      g₁.Derives u (w.map Symbol.terminal) := by
  rw [derives_map_iff_of_closed hh hsub hclosed]
  have hterm : (w.map (Symbol.terminal (N := g₁.NT))).map (Symbol.map id h) =
      w.map Symbol.terminal := by
    simp [Symbol.map, Function.comp_def]
  constructor
  · rintro ⟨v, hv, hder⟩
    have hsym : Function.Injective (Symbol.map (T₁ := T) id h) := by
      rintro (_ | _) (_ | _) heq <;>
        simp only [Symbol.map, reduceCtorEq, Symbol.terminal.injEq, Symbol.nonterminal.injEq] at heq
      · exact congrArg Symbol.terminal heq
      · exact congrArg Symbol.nonterminal (hh heq)
    have hveq : v = w.map Symbol.terminal :=
      List.map_injective_iff.mpr hsym (hv.symm.trans hterm.symm)
    exact hveq ▸ hder
  · intro hder
    exact ⟨w.map Symbol.terminal, hterm.symm, hder⟩

/-- Mapping terminals by an arbitrary function `f` and nonterminals by an injective function `h`
maps the generated language along `f`. -/
theorem language_eq_map {T₁ T₂ : Type*} {g₁ : ContextFreeGrammar T₁}
    {g₂ : ContextFreeGrammar T₂} {f : T₁ → T₂} {h : g₁.NT → g₂.NT}
    (hh : Function.Injective h) (hinit : h g₁.initial = g₂.initial)
    (hrules : ∀ r₂, r₂ ∈ g₂.rules ↔ ∃ r₁ ∈ g₁.rules, r₁.map f h = r₂) :
    g₂.language = Language.map f g₁.language := by
  ext w₂
  rw [mem_language_iff, show [Symbol.nonterminal g₂.initial] =
      ([Symbol.nonterminal g₁.initial]).map (Symbol.map f h) by simp [Symbol.map, hinit],
    derives_map_iff hh hrules]
  constructor
  · rintro ⟨v, hv, hder⟩
    have hterm : ∀ s ∈ v, ∃ t, s = Symbol.terminal t := fun s hs => by
      have hmem : Symbol.map f h s ∈ w₂.map Symbol.terminal := hv ▸ List.mem_map_of_mem hs
      obtain ⟨t₂, -, ht₂⟩ := List.mem_map.mp hmem
      cases s with
      | terminal t => exact ⟨t, rfl⟩
      | nonterminal A => cases ht₂
    let w₁ : List T₁ := v.filterMap fun | .terminal t => some t | .nonterminal _ => none
    have hv_eq : v = w₁.map Symbol.terminal := by
      clear hder hv
      induction v with
      | nil => rfl
      | cons s ss ih =>
        obtain ⟨t, rfl⟩ := hterm s List.mem_cons_self
        simpa [w₁] using ih fun s' hs' => hterm s' (List.mem_cons_of_mem _ hs')
    refine ⟨w₁, show g₁.Generates (w₁.map Symbol.terminal) from hv_eq ▸ hder, ?_⟩
    rw [hv_eq, List.map_map] at hv
    exact (List.map_injective_iff.mpr fun _ _ heq => Symbol.terminal.inj heq)
      (by simpa [Function.comp_def, Symbol.map] using hv.symm)
  · rintro ⟨w₁, hw₁, rfl⟩
    exact ⟨w₁.map Symbol.terminal, by simp [Function.comp_def, Symbol.map], hw₁⟩

end ContextFreeGrammar

/-- A context-free language whose words only use letters from `S` is the image of a context-free
language over the subtype `S`. -/
theorem Language.IsContextFree.exists_restrict_terminals {T : Type*} {S : Set T} {L : Language T}
    (hL : L.IsContextFree) (hS : ∀ w ∈ L, ∀ t ∈ w, t ∈ S) :
    ∃ L' : Language S, L'.IsContextFree ∧ Language.map Subtype.val L' = L := by
  classical
  obtain ⟨g, rfl⟩ := hL
  let rulesS : Finset (ContextFreeRule T g.NT) :=
    g.rules.filter fun r => ∀ t, Symbol.terminal t ∈ r.output → t ∈ S
  let gFilt : ContextFreeGrammar T := ⟨g.NT, g.initial, rulesS⟩
  have hFilt_eq : gFilt.language = g.language := by
    ext w
    simp only [ContextFreeGrammar.mem_language_iff]
    refine ⟨fun h => Relation.ReflTransGen.mono
        (fun _ _ ⟨r, hr, hrw⟩ => ⟨r, (Finset.mem_filter.mp hr).1, hrw⟩) _ _ h,
      fun hd => ?_⟩
    have hwS : ∀ t ∈ w, t ∈ S := hS w hd
    have key : ∀ {u}, g.Derives u (w.map Symbol.terminal) →
        gFilt.Derives u (w.map Symbol.terminal) := by
      intro u hder
      induction hder using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl _
      | head hp hrest ih =>
        obtain ⟨r, hr, hrw⟩ := hp
        obtain ⟨p, q, -, hq⟩ := hrw.exists_parts
        have hrS : r ∈ rulesS := Finset.mem_filter.mpr ⟨hr, fun t ht => by
          have htv : Symbol.terminal t ∈ _ :=
            hq ▸ List.mem_append_left q (List.mem_append_right p ht)
          have htw := ContextFreeGrammar.Derives.terminal_mem hrest htv
          obtain ⟨t', ht'w, ht'eq⟩ := List.mem_map.mp htw
          exact Symbol.terminal.inj ht'eq ▸ hwS t' ht'w⟩
        exact ContextFreeGrammar.Produces.trans_derives ⟨r, hrS, hrw⟩ ih
    exact key hd
  let toSubRule : {r // r ∈ rulesS} → ContextFreeRule S g.NT := fun ⟨r, hr⟩ =>
    ⟨r.input, r.output.attach.map fun ⟨s, hs⟩ =>
      match s with
      | .terminal t => .terminal ⟨t, (Finset.mem_filter.mp hr).2 t hs⟩
      | .nonterminal A => .nonterminal A⟩
  let gSub : ContextFreeGrammar S := ⟨g.NT, g.initial, rulesS.attach.image toSubRule⟩
  have hround (r : {r // r ∈ rulesS}) : (toSubRule r).map Subtype.val id = r.val := by
    rcases r with ⟨⟨inp, out⟩, hr⟩
    simp only [toSubRule, ContextFreeRule.map, id_eq, List.map_map, ContextFreeRule.mk.injEq,
      true_and]
    conv_rhs => rw [← List.map_id out, ← List.attach_map_val (l := out) (f := id)]
    exact List.map_congr_left fun ⟨s, _⟩ _ => by cases s <;> rfl
  refine ⟨gSub.language, ⟨gSub, rfl⟩, ?_⟩
  rw [← hFilt_eq]
  refine (ContextFreeGrammar.language_eq_map (g₁ := gSub) (g₂ := gFilt) (f := Subtype.val)
    Function.injective_id rfl fun r₂ => ?_).symm
  constructor
  · intro hr₂
    exact ⟨toSubRule ⟨r₂, hr₂⟩,
      Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hround ⟨r₂, hr₂⟩⟩
  · rintro ⟨r₁, hr₁, rfl⟩
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hr₁
    rw [hround r]
    exact r.property

/-- Over any countable alphabet, the set of context-free languages is countable. -/
theorem Language.countable_isContextFree {T : Type*} [Countable T] :
    Set.Countable {L : Language T | L.IsContextFree} := by
  classical
  have : ∀ n : ℕ, Countable (Symbol T (Fin n)) := fun n =>
    Countable.of_equiv (T ⊕ Fin n)
      ⟨fun | .inl t => .terminal t | .inr A => .nonterminal A,
       fun | .terminal t => .inl t | .nonterminal A => .inr A,
       fun | .inl _ => rfl | .inr _ => rfl,
       fun | .terminal _ => rfl | .nonterminal _ => rfl⟩
  have : ∀ n : ℕ, Countable (ContextFreeRule T (Fin n)) := fun n =>
    Countable.of_equiv (Fin n × List (Symbol T (Fin n)))
      ⟨fun p => ⟨p.1, p.2⟩, fun r => (r.input, r.output), fun _ => rfl, fun _ => rfl⟩
  let mkG : (Σ n : ℕ, Fin n × Finset (ContextFreeRule T (Fin n))) → Language T :=
    fun ⟨n, init, rules⟩ => (⟨Fin n, init, rules⟩ : ContextFreeGrammar T).language
  refine (Set.countable_range mkG).mono ?_
  rintro L ⟨g, rfl⟩
  let used : Finset g.NT :=
    insert g.initial (g.rules.biUnion fun r =>
      insert r.input (r.output.filterMap fun
        | .terminal _ => none | .nonterminal A => some A).toFinset)
  let e : used ≃ Fin used.card := Fintype.equivFinOfCardEq (Fintype.card_coe used)
  let h : Fin used.card → g.NT := fun i => (e.symm i).val
  have hh : Function.Injective h := Subtype.val_injective.comp e.symm.injective
  let toFinRule : {r // r ∈ g.rules} → ContextFreeRule T (Fin used.card) := fun ⟨r, hr⟩ =>
    ⟨e ⟨r.input, Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_self _ _⟩)⟩,
     r.output.attach.map fun ⟨s, hs⟩ =>
      match s with
      | .terminal t => .terminal t
      | .nonterminal A => .nonterminal (e ⟨A, Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_of_mem
            (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.nonterminal A, hs, rfl⟩))⟩)⟩)⟩
  have hround (r : {r // r ∈ g.rules}) : (toFinRule r).map id h = r.val := by
    rcases r with ⟨⟨inp, out⟩, hr⟩
    simp only [toFinRule, ContextFreeRule.map, h, Equiv.symm_apply_apply, List.map_map,
      ContextFreeRule.mk.injEq, true_and]
    conv_rhs => rw [← List.map_id out, ← List.attach_map_val (l := out) (f := id)]
    exact List.map_congr_left fun ⟨s, _⟩ _ => by cases s <;> simp [Symbol.map]
  let gFin : ContextFreeGrammar T :=
    ⟨Fin used.card, e ⟨g.initial, Finset.mem_insert_self _ _⟩, g.rules.attach.image toFinRule⟩
  refine ⟨⟨used.card, gFin.initial, gFin.rules⟩, ?_⟩
  have heq := ContextFreeGrammar.language_eq_map (g₁ := gFin) (g₂ := g)
    hh (by simp [gFin, h]) fun r₂ => ⟨
      fun hr₂ => ⟨toFinRule ⟨r₂, hr₂⟩,
        Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hround ⟨r₂, hr₂⟩⟩,
      fun ⟨r₁, hr₁, hEq⟩ => by
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hr₁
        exact hEq ▸ hround r ▸ r.property⟩
  simpa [mkG, gFin] using heq.symm

/-- Over any alphabet (possibly uncountable), the context-free languages whose words use only
letters from a countable subset `S` form a countable set. -/
theorem Language.countable_isContextFree_of_subset {T : Type*} {S : Set T} (hS : S.Countable) :
    Set.Countable {L : Language T | L.IsContextFree ∧ ∀ w ∈ L, ∀ t ∈ w, t ∈ S} := by
  have : Countable S := hS.to_subtype
  refine ((Language.countable_isContextFree (T := S)).image (Language.map Subtype.val)).mono ?_
  rintro L ⟨hcf, hsub⟩
  exact hcf.exists_restrict_terminals hsub
