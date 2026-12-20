/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.DPLL
public import CslibFrontier.Algorithms.Lean.ParameterizedMatching.Basic
public import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
import CslibFrontier.Algorithms.Lean.ParameterizedMatching.Search
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Compatibility-Tolerant Parameterized Matching and CNF/LRUP Reduction

Extends pure-parameter matching (`IsIsomorph`) from exact equality to an arbitrary ternary
compatibility relation `compat : α → β → γ → Prop` relating pattern letters `α`, latent target
symbols `β`, and observed text symbols `γ` (library-original infrastructure motivating noisy
substitution, per-letter structural side conditions, and multi-transcription crib analysis).

Given a pattern `pat : List α`, a candidate target alphabet `dom : List β`, and a window
`sub : List γ`, `IsCompatibleIsomorphIn compat dom pat sub` holds when `|pat| = |sub|` and there
is an injective assignment `f : {a // a ∈ pat} → β` taking values in `dom` such that
`compat pat[k] (f pat[k]) sub[k]` holds at every position `k < |pat|`. Pure observation noise
`R : β → γ → Prop` is the special case `compat := fun _ => R`, while combining a per-letter
side condition `side : α → β → Prop` with `R` is `compat := fun a b c => side a b ∧ R b c`. When
`compat` is not an equivalence relation (for example, nearest-neighbor `±1` jitter on a cycle),
`prev`-encoding no longer applies because compatibility is not transitive.

At equal lengths, `IsCompatibleIsomorphIn` asks for a matching that saturates the distinct
pattern symbols in the bipartite graph joining a symbol `a` to each target `b ∈ dom` with
`validTargetFor compat pat sub a b`. `Cslib.Algorithms.Lean.MaxFlow` solves that matching problem
over `Fin`-indexed graphs with vertex-cover certificates; this module instead works directly over
arbitrary symbol types, and its CNF encoding feeds `DPLL.solve` and LRUP certificate checking, so
refutations are checked by the kernel without first building the graph.

This module provides two verified, kernel-reducible decision and refutation paths:

1. **Candidate-pruned backtracking search** (`hasCompatibleIsomorph`,
   `compatibleIsomorphMatches`): searches injective assignments of the distinct pattern symbols
   by structural recursion, trying for each symbol only the targets of `dom` that are valid at
   all of that symbol's occurrences in the window.
2. **Propositional CNF encoding** (`compatibleIsomorphCNF`): `CNF.atLeastOne` per symbol and
   `CNF.atMostOne` per target over (symbol, target) pairs, proved equisatisfiable with
   `IsCompatibleIsomorphIn` so `Cslib.Algorithms.Lean.DPLL.solve` and
   `Cslib.Logic.PL.CNF.checkLRUP` decide it and check LRUP refutation certificates.

## Implementation notes

Kernel reduction of many full-text searches in one `decide +kernel` declaration can exhaust
memory; split large sweeps across declarations, or export the CNF instances to an external SAT
solver and check its LRUP certificates with `not_isCompatibleIsomorphIn_of_checkLRUP`.

## Main definitions

* `Cslib.Algorithms.Lean.ParameterizedMatching.IsCompatibleIsomorphIn`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.IsCompatibleIsomorph`: domain-restricted and
  unconstrained compatibility-tolerant isomorph predicates.
* `Cslib.Algorithms.Lean.ParameterizedMatching.hasCompatibleIsomorph`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.compatibleIsomorphMatches`: candidate-pruned
  executable window checker and substring matcher.
* `Cslib.Algorithms.Lean.ParameterizedMatching.validTargetFor`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.searchInjAssign`: the per-symbol target filter and
  the injective-assignment search behind `hasCompatibleIsomorph`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.compatPairCNF`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.compatibleIsomorphCNF`: the index-level clauses
  and the equisatisfiable `CNF ℕ` encoding of `IsCompatibleIsomorphIn`.

## Main results

* `Cslib.Algorithms.Lean.ParameterizedMatching.isCompatibleIsomorph_eq_iff`: for
  `compat = fun _ => Eq`, `IsCompatibleIsomorph (fun _ => Eq) pat sub ↔ IsIsomorph pat sub`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.hasCompatibleIsomorph_eq_true_iff` and
  `Cslib.Algorithms.Lean.ParameterizedMatching.mem_compatibleIsomorphMatches_iff`: unconditional
  soundness and completeness of candidate-pruned backtracking search.
* `Cslib.Algorithms.Lean.ParameterizedMatching.no_compatible_injOn_infix_of_eq_nil` and
  `Cslib.Algorithms.Lean.ParameterizedMatching.no_compatible_injOn_infix_of_forall₂`:
  refutation of noisy and side-constrained injective occurrences across all shifts, including a
  direct bridge from `List.Forall₂ R ct obs`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.satisfiable_compatibleIsomorphCNF_iff`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.isSat_solve_compatibleIsomorphCNF_iff`, and
  `Cslib.Algorithms.Lean.ParameterizedMatching.not_isCompatibleIsomorphIn_of_checkLRUP`:
  equisatisfiability of the CNF encoding and soundness of LRUP refutation certificates.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ParameterizedMatching

open Cslib.Logic.PL Cslib.Logic.PL.CNF
open Std.Tactic.BVDecide (LRAT.IntAction)

/-! ## Specifications and structural laws -/

/-- `pat` matches `sub` up to injective assignment into `dom : List β` under ternary compatibility
relation `compat : α → β → γ → Prop`. -/
def IsCompatibleIsomorphIn {α β γ : Type*} (compat : α → β → γ → Prop) (dom : List β)
    (pat : List α) (sub : List γ) : Prop :=
  pat.length = sub.length ∧
    ∃ f : {a : α // a ∈ pat} → β,
      Function.Injective f ∧
      (∀ x : {a : α // a ∈ pat}, f x ∈ dom) ∧
      (∀ (k : ℕ) (hk : k < pat.length) (hsub : k < sub.length),
        compat (pat[k]'hk) (f ⟨pat[k]'hk, List.getElem_mem hk⟩) (sub[k]'hsub))

/-- Unconstrained compatibility-tolerant isomorph over all of `β`. -/
def IsCompatibleIsomorph {α β γ : Type*} (compat : α → β → γ → Prop)
    (pat : List α) (sub : List γ) : Prop :=
  pat.length = sub.length ∧
    ∃ f : {a : α // a ∈ pat} → β,
      Function.Injective f ∧
      (∀ (k : ℕ) (hk : k < pat.length) (hsub : k < sub.length),
        compat (pat[k]'hk) (f ⟨pat[k]'hk, List.getElem_mem hk⟩) (sub[k]'hsub))

/-- When `dom` enumerates every element of `β` (for instance `List.finRange n` on `Fin n`),
`IsCompatibleIsomorphIn` coincides with `IsCompatibleIsomorph`. -/
theorem isCompatibleIsomorphIn_iff_of_forall_mem {α β γ : Type*} (compat : α → β → γ → Prop)
    {dom : List β} (hdom : ∀ b : β, b ∈ dom) (pat : List α) (sub : List γ) :
    IsCompatibleIsomorphIn compat dom pat sub ↔ IsCompatibleIsomorph compat pat sub := by
  unfold IsCompatibleIsomorphIn IsCompatibleIsomorph
  exact and_congr_right fun _ => exists_congr fun f => and_congr_right fun _ =>
    ⟨And.right, fun h => ⟨fun x => hdom (f x), h⟩⟩

theorem IsCompatibleIsomorphIn.mono {α β γ : Type*} {compat₁ compat₂ : α → β → γ → Prop}
    (himp : ∀ a b c, compat₁ a b c → compat₂ a b c) {dom₁ dom₂ : List β}
    (hdom : ∀ b ∈ dom₁, b ∈ dom₂) {pat : List α} {sub : List γ}
    (h : IsCompatibleIsomorphIn compat₁ dom₁ pat sub) :
    IsCompatibleIsomorphIn compat₂ dom₂ pat sub := by
  rcases h with ⟨hlen, f, hinj, hfdom, hcomp⟩
  exact ⟨hlen, f, hinj, fun x => hdom _ (hfdom x),
    fun k hk hsub => himp _ _ _ (hcomp k hk hsub)⟩

theorem IsCompatibleIsomorph.mono {α β γ : Type*} {compat₁ compat₂ : α → β → γ → Prop}
    (himp : ∀ a b c, compat₁ a b c → compat₂ a b c) {pat : List α} {sub : List γ}
    (h : IsCompatibleIsomorph compat₁ pat sub) :
    IsCompatibleIsomorph compat₂ pat sub := by
  rcases h with ⟨hlen, f, hinj, hcomp⟩
  exact ⟨hlen, f, hinj, fun k hk hsub => himp _ _ _ (hcomp k hk hsub)⟩

/-- Under exact equality `fun _ => Eq`, `IsCompatibleIsomorph` reduces to `IsIsomorph`. -/
theorem isCompatibleIsomorph_eq_iff {α β : Type*} (pat : List α) (sub : List β) :
    IsCompatibleIsomorph (fun _ => Eq) pat sub ↔ IsIsomorph pat sub := by
  constructor
  · rintro ⟨hlen, f, hinj, hcomp⟩
    rw [isIsomorph_iff_exists_equiv]
    have hmem (x : {a : α // a ∈ pat}) : f x ∈ sub := by
      obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp x.property
      have hsub : k < sub.length := hlen ▸ hk
      have heq : f ⟨pat[k]'hk, List.getElem_mem hk⟩ = sub[k]'hsub := hcomp k hk hsub
      have hsub_ext : (⟨pat[k]'hk, List.getElem_mem hk⟩ : {a // a ∈ pat}) = x := Subtype.ext hxk
      rw [hsub_ext] at heq
      rw [heq]
      exact List.getElem_mem hsub
    have hsurj : ∀ y : {b : β // b ∈ sub}, ∃ x : {a : α // a ∈ pat}, f x = y.val := by
      rintro ⟨b, hb⟩
      obtain ⟨k, hsub, hbk⟩ := List.mem_iff_getElem.mp hb
      have hk : k < pat.length := hlen.symm ▸ hsub
      exact ⟨⟨pat[k]'hk, List.getElem_mem hk⟩, (hcomp k hk hsub).trans hbk⟩
    classical
    let e : {a : α // a ∈ pat} ≃ {b : β // b ∈ sub} :=
      Equiv.ofBijective (fun x => ⟨f x, hmem x⟩)
        ⟨fun x₁ x₂ h => hinj (congrArg Subtype.val h),
          fun y => let ⟨x, hx⟩ := hsurj y; ⟨x, Subtype.ext hx⟩⟩
    refine ⟨e, List.ext_getElem (by simp only [List.length_map, List.length_attach, hlen])
      fun k hk1 hk2 => ?_⟩
    have hk : k < pat.length := by simpa only [List.length_map, List.length_attach] using hk1
    have hka : k < pat.attach.length := by rw [List.length_attach]; exact hk
    have hatt : pat.attach[k]'hka = ⟨pat[k]'hk, List.getElem_mem hk⟩ :=
      Subtype.ext (congrArg Subtype.val (List.getElem_attach hka))
    simp only [List.getElem_map, hatt, e]
    exact hcomp k hk hk2
  · intro hiso
    obtain ⟨e, he⟩ := (isIsomorph_iff_exists_equiv pat sub).mp hiso
    refine ⟨hiso.1, fun x => (e x).val, Subtype.val_injective.comp e.injective,
      fun k hk hsub => ?_⟩
    have hget := congrArg (fun l => l[k]?) he
    have hkm : k < (pat.attach.map fun x => (e x).val).length := by
      simp only [List.length_map, List.length_attach]; exact hk
    have hka : k < pat.attach.length := by rw [List.length_attach]; exact hk
    have hatt : pat.attach[k]'hka = ⟨pat[k]'hk, List.getElem_mem hk⟩ :=
      Subtype.ext (congrArg Subtype.val (List.getElem_attach hka))
    rw [List.getElem?_eq_getElem hkm, List.getElem?_eq_getElem hsub, Option.some.injEq,
      List.getElem_map, hatt] at hget
    exact hget

/-- A total map `f : α → β` injective on `pat`'s letters and compatible pointwise with `sub`
witnesses `IsCompatibleIsomorphIn`. -/
theorem isCompatibleIsomorphIn_of_injOn {α β γ : Type*} {compat : α → β → γ → Prop}
    {dom : List β} {pat : List α} {sub : List γ} {f : α → β}
    (hlen : pat.length = sub.length)
    (hinj : Set.InjOn f {a : α | a ∈ pat})
    (hdom : ∀ a ∈ pat, f a ∈ dom)
    (hcomp : ∀ (k : ℕ) (hk : k < pat.length) (hsub : k < sub.length),
      compat (pat[k]'hk) (f (pat[k]'hk)) (sub[k]'hsub)) :
    IsCompatibleIsomorphIn compat dom pat sub :=
  ⟨hlen, fun x => f x.val, fun x₁ x₂ h => Subtype.ext (hinj x₁.property x₂.property h),
    fun x => hdom x.val x.property, fun k hk hsub => hcomp k hk hsub⟩

/-! ## Candidate-pruned backtracking search -/

/-- Check whether assigning pattern symbol `a` to target `b` satisfies `compat a b sub[k]` at every
position `k < sub.length` where `pat[k] = a`. -/
def validTargetFor {α β γ : Type*} [DecidableEq α] (compat : α → β → γ → Prop)
    [∀ a b c, Decidable (compat a b c)] (pat : List α) (sub : List γ) (a : α) (b : β) : Bool :=
  (List.range pat.length).all fun k =>
    match pat[k]?, sub[k]? with
    | some a', some c => !decide (a' = a) || decide (compat a b c)
    | _, _ => true

theorem validTargetFor_eq_true_iff {α β γ : Type*} [DecidableEq α]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    {pat : List α} {sub : List γ} (a : α) (b : β) :
    validTargetFor compat pat sub a b = true ↔
      ∀ (k : ℕ) (hk : k < pat.length) (hsub : k < sub.length),
        pat[k]'hk = a → compat a b (sub[k]'hsub) := by
  simp only [validTargetFor, List.all_eq_true, List.mem_range]
  refine ⟨fun h k hk hsub hka => ?_, fun h k hk => ?_⟩
  · simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hsub, hka] using h k hk
  · rw [List.getElem?_eq_getElem hk]
    by_cases hsub : k < sub.length
    · rw [List.getElem?_eq_getElem hsub]
      by_cases hka : pat[k]'hk = a
      · simpa [hka] using h k hk hsub hka
      · simp [hka]
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hsub)]

/-- `IsCompatibleIsomorphIn` as an injective assignment of valid targets. -/
private theorem isCompatibleIsomorphIn_iff_exists_valid {α β γ : Type*} [DecidableEq α]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (sub : List γ) :
    IsCompatibleIsomorphIn compat dom pat sub ↔ pat.length = sub.length ∧
      ∃ f : {a : α // a ∈ pat} → β, Function.Injective f ∧
        ∀ x, f x ∈ dom ∧ validTargetFor compat pat sub x.val (f x) = true := by
  refine and_congr_right fun _ => exists_congr fun f => and_congr_right fun _ =>
    ⟨fun ⟨hdom, hc⟩ x => ⟨hdom x, (validTargetFor_eq_true_iff compat _ _).mpr
      fun k hk hsub hka => ?_⟩, fun h => ⟨fun x => (h x).1, fun k hk hsub =>
      (validTargetFor_eq_true_iff compat _ _).mp (h ⟨pat[k], List.getElem_mem hk⟩).2 k hk hsub rfl⟩⟩
  obtain ⟨a, ha⟩ := x
  subst hka
  exact hc k hk hsub

/-- Backtracking search over duplicate-free remaining pattern symbols `rem`, avoiding `used`
targets. -/
def searchInjAssign {α β : Type*} [DecidableEq β] (cands : α → List β)
    (used : List β) : List α → Bool
  | [] => true
  | a :: as =>
    ((cands a).filter fun b => !decide (b ∈ used)).any fun b =>
      searchInjAssign cands (b :: used) as

/-- `searchInjAssign` succeeds iff there is an injective assignment of unused candidates to the
remaining symbols. -/
theorem searchInjAssign_eq_true_iff {α β : Type*} [DecidableEq β]
    (cands : α → List β) (used : List β) {rem : List α} (hnd : rem.Nodup) :
    searchInjAssign cands used rem = true ↔
      ∃ g : {a : α // a ∈ rem} → β,
        Function.Injective g ∧
        ∀ x : {a : α // a ∈ rem}, g x ∈ cands x.val ∧ g x ∉ used := by
  classical
  induction rem generalizing used with
  | nil =>
    simp only [searchInjAssign, true_iff]
    exact ⟨fun x => absurd x.property List.not_mem_nil, fun x => absurd x.property List.not_mem_nil,
      fun x => absurd x.property List.not_mem_nil⟩
  | cons a as ih =>
    obtain ⟨ha_not_mem, hnd_as⟩ := List.nodup_cons.mp hnd
    simp only [searchInjAssign, List.any_eq_true, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not, ih (used := _ :: used) hnd_as]
    constructor
    · rintro ⟨b, ⟨hb_cand, hb_unused⟩, g', hg'_inj, hg'_spec⟩
      let g : {x : α // x ∈ a :: as} → β := fun x =>
        if hxa : x.val = a then b
        else g' ⟨x.val, (List.mem_cons.mp x.property).resolve_left hxa⟩
      have hspec (x : {x : α // x ∈ as}) := hg'_spec x
      refine ⟨g, fun x₁ x₂ hgeq => ?_, fun x => ?_⟩
      · by_cases h1 : x₁.val = a <;> by_cases h2 : x₂.val = a <;>
          simp only [g, h1, h2, ↓reduceDIte] at hgeq
        · exact Subtype.ext (h1.trans h2.symm)
        · exact absurd (List.mem_cons.mpr (Or.inl hgeq.symm)) (hspec ⟨_, _⟩).2
        · exact absurd (List.mem_cons.mpr (Or.inl hgeq)) (hspec ⟨_, _⟩).2
        · exact Subtype.ext (Subtype.mk.inj (hg'_inj hgeq))
      · by_cases hxa : x.val = a
        · simpa only [g, hxa, ↓reduceDIte] using And.intro hb_cand hb_unused
        · simp only [g, hxa, ↓reduceDIte]
          have hsp := hspec ⟨x.val, (List.mem_cons.mp x.property).resolve_left hxa⟩
          exact ⟨hsp.1, fun hmem => hsp.2 (List.mem_cons_of_mem b hmem)⟩
    · rintro ⟨g, hg_inj, hg_spec⟩
      refine ⟨g ⟨a, List.mem_cons_self⟩, hg_spec _,
        fun y => g ⟨y.val, List.mem_cons_of_mem a y.property⟩,
        fun y₁ y₂ hyeq => Subtype.ext (Subtype.mk.inj (hg_inj hyeq)), fun y => ?_⟩
      have hsp := hg_spec ⟨y.val, List.mem_cons_of_mem a y.property⟩
      refine ⟨hsp.1, fun hmem => ?_⟩
      rcases List.mem_cons.mp hmem with hgb | hused
      · exact ha_not_mem (Subtype.mk.inj (hg_inj hgb) ▸ y.property)
      · exact hsp.2 hused

/-- Executable check for `IsCompatibleIsomorphIn compat dom pat sub`: backtracking over the
distinct pattern symbols, each restricted to its valid targets among the distinct elements of
`dom`. -/
def hasCompatibleIsomorph {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (sub : List γ) : Bool :=
  decide (pat.length = sub.length) &&
    searchInjAssign (fun a => dom.eraseDups.filter (validTargetFor compat pat sub a)) []
      pat.eraseDups

theorem hasCompatibleIsomorph_eq_true_iff {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (sub : List γ) :
    hasCompatibleIsomorph compat dom pat sub = true ↔
      IsCompatibleIsomorphIn compat dom pat sub := by
  rw [isCompatibleIsomorphIn_iff_exists_valid, hasCompatibleIsomorph, Bool.and_eq_true,
    decide_eq_true_eq, searchInjAssign_eq_true_iff _ [] List.nodup_eraseDups]
  refine and_congr_right fun _ => ?_
  let e : {a // a ∈ pat.eraseDups} ≃ {a // a ∈ pat} :=
    Equiv.subtypeEquivRight fun _ => List.mem_eraseDups
  constructor
  · rintro ⟨g, hg, hgs⟩
    refine ⟨g ∘ e.symm, hg.comp e.symm.injective, fun x => ?_⟩
    simpa [List.mem_eraseDups, e] using (hgs (e.symm x)).1
  · rintro ⟨f, hf, hfs⟩
    refine ⟨f ∘ e, hf.comp e.injective, fun x => ⟨?_, List.not_mem_nil⟩⟩
    simpa [List.mem_eraseDups, e] using hfs (e x)

/-- Return all `0`-indexed shifts `s` where `pat` has a `compat`-tolerant match in `ct` over
target domain `dom`, in strictly increasing order. -/
def compatibleIsomorphMatches {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (ct : List γ) : List ℕ :=
  (List.range (ct.length + 1)).filter fun s =>
    decide (s + pat.length ≤ ct.length) &&
      hasCompatibleIsomorph compat dom pat ((ct.drop s).take pat.length)

theorem mem_compatibleIsomorphMatches_iff {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (ct : List γ) (s : ℕ) :
    s ∈ compatibleIsomorphMatches compat dom pat ct ↔
      s + pat.length ≤ ct.length ∧
        IsCompatibleIsomorphIn compat dom pat ((ct.drop s).take pat.length) := by
  simp only [compatibleIsomorphMatches, List.mem_filter, List.mem_range, Nat.lt_succ_iff,
    Bool.and_eq_true, decide_eq_true_eq, hasCompatibleIsomorph_eq_true_iff]
  exact ⟨And.right, fun ⟨hle, hm⟩ => ⟨by omega, hle, hm⟩⟩

theorem pairwise_lt_compatibleIsomorphMatches {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (ct : List γ) :
    (compatibleIsomorphMatches compat dom pat ct).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem nodup_compatibleIsomorphMatches {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (ct : List γ) :
    (compatibleIsomorphMatches compat dom pat ct).Nodup :=
  (pairwise_lt_compatibleIsomorphMatches compat dom pat ct).imp fun h => Nat.ne_of_lt h

/-- **Noise-tolerant crib refutation**: if `compatibleIsomorphMatches compat dom pat ct = []`,
then no `f : α → β` injective on `pat` with `f '' pat ⊆ dom` can map `pat` to a `compat`-noisy
window anywhere inside `ct`. -/
theorem no_compatible_injOn_infix_of_eq_nil {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {compat : α → β → γ → Prop} [∀ a b c, Decidable (compat a b c)]
    {dom : List β} {pat : List α} {ct : List γ}
    (hempty : compatibleIsomorphMatches compat dom pat ct = []) :
    ¬ ∃ (f : α → β) (pre sub suf : List γ),
        Set.InjOn f {a : α | a ∈ pat} ∧
        (∀ a ∈ pat, f a ∈ dom) ∧
        ct = pre ++ sub ++ suf ∧
        pat.length = sub.length ∧
        ∀ (k : ℕ) (hk : k < pat.length) (hsub : k < sub.length),
          compat (pat[k]'hk) (f (pat[k]'hk)) (sub[k]'hsub) := by
  rintro ⟨f, pre, sub, suf, hinj, hdom, rfl, hlen, hcomp⟩
  have hbound : pre.length + pat.length ≤ (pre ++ sub ++ suf).length := by
    simp only [List.length_append, hlen]
    omega
  have hslice : (((pre ++ sub ++ suf).drop pre.length).take pat.length) = sub := by
    rw [List.append_assoc, List.drop_left, List.take_left' hlen.symm]
  have hmem : pre.length ∈ compatibleIsomorphMatches compat dom pat (pre ++ sub ++ suf) := by
    rw [mem_compatibleIsomorphMatches_iff, hslice]
    exact ⟨hbound, isCompatibleIsomorphIn_of_injOn hlen hinj hdom hcomp⟩
  rw [hempty] at hmem
  exact List.not_mem_nil hmem

/-- **Noise- and side-condition-tolerant crib refutation via `List.Forall₂`**: if `ct` is
pointwise `R`-related to `obs` (`List.Forall₂ R ct obs`), `side a b` and `R b c` imply
`compat a b c`, and `compatibleIsomorphMatches compat dom pat obs = []` over a target domain
`dom` containing every letter of `ct`, then no injective map `f : α → β` satisfying `side` on
`pat` realizes `pat.map f` as an infix of `ct`. -/
theorem no_compatible_injOn_infix_of_forall₂ {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    {R : β → γ → Prop} {side : α → β → Prop}
    (hcompat : ∀ a b c, side a b → R b c → compat a b c)
    {pat : List α} {ct : List β} {obs : List γ} {dom : List β} (hdom : ∀ b ∈ ct, b ∈ dom)
    (hrel : List.Forall₂ R ct obs)
    (hempty : compatibleIsomorphMatches compat dom pat obs = []) :
    ¬ ∃ (f : α → β) (pre suf : List β),
        Set.InjOn f {a : α | a ∈ pat} ∧
        (∀ a ∈ pat, side a (f a)) ∧
        ct = pre ++ pat.map f ++ suf := by
  rintro ⟨f, pre, suf, hinj, hside, hct⟩
  have hlen_obs : ct.length = obs.length := hrel.length_eq
  have hbound : pre.length + pat.length ≤ obs.length := by
    rw [← hlen_obs, hct]
    simp only [List.length_append, List.length_map]
    omega
  have hsub_len : pat.length = ((obs.drop pre.length).take pat.length).length := by
    simp only [List.length_take, List.length_drop]
    omega
  have hmem : pre.length ∈ compatibleIsomorphMatches compat dom pat obs := by
    rw [mem_compatibleIsomorphMatches_iff]
    refine ⟨hbound, isCompatibleIsomorphIn_of_injOn hsub_len hinj (fun a ha => hdom _
      (hct ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ha))))
      fun k hk hsub => ?_⟩
    have hct_k : pre.length + k < ct.length := by omega
    have hobs_k : pre.length + k < obs.length := by omega
    have hR : R (ct[pre.length + k]'hct_k) (obs[pre.length + k]'hobs_k) :=
      hrel.get hct_k hobs_k
    have hct_eq : ct[pre.length + k]'hct_k = f (pat[k]'hk) := by
      subst hct
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_map]; omega),
        List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, List.getElem_map]
    have hobs_eq : ((obs.drop pre.length).take pat.length)[k]'hsub =
        obs[pre.length + k]'hobs_k := by
      rw [List.getElem_take, List.getElem_drop]
    rw [hobs_eq]
    exact hcompat (pat[k]'hk) (f (pat[k]'hk)) (obs[pre.length + k]'hobs_k)
      (hside _ (List.getElem_mem hk)) (hct_eq ▸ hR)
  rw [hempty] at hmem
  exact List.not_mem_nil hmem

/-- **Noise-tolerant crib refutation via `List.Forall₂`**: specializes
`no_compatible_injOn_infix_of_forall₂` to a pure observation relation `R : β → γ → Prop` with no
per-letter side condition. -/
theorem no_injOn_infix_of_forall₂_of_eq_nil {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {R : β → γ → Prop} [DecidableRel R]
    {pat : List α} {ct : List β} {obs : List γ} {dom : List β} (hdom : ∀ b ∈ ct, b ∈ dom)
    (hrel : List.Forall₂ R ct obs)
    (hempty : compatibleIsomorphMatches (fun _ => R) dom pat obs = []) :
    ¬ ∃ (f : α → β) (pre suf : List β),
        Set.InjOn f {a : α | a ∈ pat} ∧
        ct = pre ++ pat.map f ++ suf := by
  rintro ⟨f, pre, suf, hinj, hct⟩
  exact no_compatible_injOn_infix_of_forall₂ (fun _ => R) (side := fun _ _ => True)
    (fun _ _ _ _ hr => hr) hdom hrel hempty ⟨f, pre, suf, hinj, fun _ _ => trivial, hct⟩

/-! ## Equisatisfiable propositional CNF encoding and LRUP refutation -/

/-- CNF over pairs `(i, j)` meaning "the `i`-th symbol of `syms` takes the `j`-th target of
`dom'`": each symbol takes at least one valid target (`CNF.atLeastOne`), and each target is taken
by at most one symbol for which it is valid (`CNF.atMostOne`). -/
def compatPairCNF {α β γ : Type*} [DecidableEq α]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (syms : List α) (dom' : List β) (pat : List α) (sub : List γ) :
    CNF (Fin syms.length × Fin dom'.length) :=
  (List.finRange syms.length).flatMap (fun i => CNF.atLeastOne
      (((List.finRange dom'.length).filter fun j =>
        validTargetFor compat pat sub syms[i] dom'[j]).map (i, ·))) ++
    (List.finRange dom'.length).flatMap fun j => CNF.atMostOne
      (((List.finRange syms.length).filter fun i =>
        validTargetFor compat pat sub syms[i] dom'[j]).map (·, j))

private theorem satisfiable_compatPairCNF_iff {α β γ : Type*} [DecidableEq α]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (syms : List α) (dom' : List β) (pat : List α) (sub : List γ) :
    (compatPairCNF compat syms dom' pat sub).Satisfiable ↔
      ∃ g : Fin syms.length → Fin dom'.length, Function.Injective g ∧
        ∀ i, validTargetFor compat pat sub syms[i] dom'[g i] = true := by
  simp only [CNF.Satisfiable, compatPairCNF, CNF.eval_append, Bool.and_eq_true,
    CNF.eval_flatMap_eq_true_iff, CNF.eval_atLeastOne, CNF.eval_atMostOne, List.mem_map,
    exists_exists_and_eq_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    List.mem_filter, List.mem_finRange, true_and, true_implies, Prod.mk.injEq, and_true]
  constructor
  · rintro ⟨σ, hal, ham⟩
    choose g hv hσ using hal
    exact ⟨g, fun i₁ i₂ h => ham _ i₁ (hv i₁) i₂ (h ▸ hv i₂) (hσ i₁) (h ▸ hσ i₂), hv⟩
  · rintro ⟨g, hg, hv⟩
    refine ⟨fun p => decide (g p.1 = p.2), fun i => ⟨g i, hv i, by simp⟩, ?_⟩
    intro j i₁ _ i₂ _ h₁ h₂
    simp only [decide_eq_true_eq] at h₁ h₂
    exact hg (h₁.trans h₂.symm)

/-- Propositional CNF formula equisatisfiable with `IsCompatibleIsomorphIn compat dom pat sub`:
`compatPairCNF` over the distinct symbols of `pat` and `dom`, with the pair `(i, j)` numbered
`i * dom.eraseDups.length + j`. -/
def compatibleIsomorphCNF {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (sub : List γ) : CNF ℕ :=
  if pat.length = sub.length then
    (compatPairCNF compat pat.eraseDups dom.eraseDups pat sub).relabel fun p =>
      p.1.val * dom.eraseDups.length + p.2.val
  else
    [[]]

/-- **Equisatisfiability of `compatibleIsomorphCNF`**: the generated `CNF ℕ` formula is
satisfiable if and only if `IsCompatibleIsomorphIn compat dom pat sub` holds. -/
theorem satisfiable_compatibleIsomorphCNF_iff {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (sub : List γ) :
    (compatibleIsomorphCNF compat dom pat sub).Satisfiable ↔
      IsCompatibleIsomorphIn compat dom pat sub := by
  rw [isCompatibleIsomorphIn_iff_exists_valid, compatibleIsomorphCNF]
  split_ifs with hlen
  swap
  · exact iff_of_false (fun ⟨σ, hσ⟩ => by simp at hσ) fun h => hlen h.1
  rw [CNF.satisfiable_relabel fun p q h => Prod.ext_iff.mpr (List.fin_mul_add_inj.mp h),
    satisfiable_compatPairCNF_iff, and_iff_right hlen]
  let es : Fin pat.eraseDups.length ≃ {a // a ∈ pat} :=
    (List.Nodup.getEquiv _ List.nodup_eraseDups).trans
      (Equiv.subtypeEquivRight fun _ => List.mem_eraseDups)
  let ed : Fin dom.eraseDups.length ≃ {b // b ∈ dom.eraseDups} :=
    List.Nodup.getEquiv _ List.nodup_eraseDups
  have hes (x : {a // a ∈ pat}) : pat.eraseDups[es.symm x] = x.val :=
    congrArg Subtype.val (es.apply_symm_apply x)
  constructor
  · rintro ⟨g, hg, hv⟩
    refine ⟨fun x => dom.eraseDups[g (es.symm x)], fun x₁ x₂ h => ?_, fun x =>
      ⟨List.mem_eraseDups.mp (List.getElem_mem _), by rw [← hes x]; exact hv _⟩⟩
    exact es.symm.injective (hg (Fin.ext ((List.Nodup.getElem_inj_iff List.nodup_eraseDups).mp h)))
  · rintro ⟨f, hf, hfs⟩
    refine ⟨fun i => ed.symm ⟨f (es i), List.mem_eraseDups.mpr (hfs (es i)).1⟩,
      fun i₁ i₂ h => es.injective (hf (Subtype.ext_iff.mp (ed.symm.injective h))), fun i => ?_⟩
    have hd : dom.eraseDups[ed.symm ⟨f (es i), List.mem_eraseDups.mpr (hfs (es i)).1⟩] =
        f (es i) := congrArg Subtype.val (ed.apply_symm_apply _)
    rw [hd]
    exact (hfs (es i)).2

/-- Running `DPLL.solve` on `compatibleIsomorphCNF` decides `IsCompatibleIsomorphIn`. -/
theorem isSat_solve_compatibleIsomorphCNF_iff {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (sub : List γ) :
    (DPLL.solve (compatibleIsomorphCNF compat dom pat sub)).isSat = true ↔
      IsCompatibleIsomorphIn compat dom pat sub :=
  (DPLL.isSat_solve_iff _).trans (satisfiable_compatibleIsomorphCNF_iff compat dom pat sub)

/-- Any LRUP certificate accepted by `CNF.checkLRUP` on `compatibleIsomorphCNF` refutes
`IsCompatibleIsomorphIn`. -/
theorem not_isCompatibleIsomorphIn_of_checkLRUP {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {compat : α → β → γ → Prop} [∀ a b c, Decidable (compat a b c)]
    {dom : List β} {pat : List α} {sub : List γ} {cert : Array LRAT.IntAction}
    (hcert : (compatibleIsomorphCNF compat dom pat sub).checkLRUP cert = true) :
    ¬ IsCompatibleIsomorphIn compat dom pat sub :=
  fun h => not_satisfiable_of_checkLRUP hcert
    ((satisfiable_compatibleIsomorphCNF_iff compat dom pat sub).mpr h)

/-! ### Boundary sanity checks -/

-- Reflexive, symmetric, non-transitive `±1` circular compatibility on `Fin 8`.
private def near8 (b c : Fin 8) : Prop :=
  b = c ∨ (b.val + 1) % 8 = c.val ∨ (c.val + 1) % 8 = b.val

private instance : DecidableRel near8 := fun b c =>
  inferInstanceAs (Decidable (b = c ∨ (b.val + 1) % 8 = c.val ∨ (c.val + 1) % 8 = b.val))

-- Exact matching rejects `['A', 'B', 'A']` on `[0, 4, 1]` (`0 ≠ 1`), whereas `near8` finds shift 0
-- via `A ↦ 0, B ↦ 4` (`near8 0 1`).
private example :
    isomorphMatchesList ['A', 'B', 'A'] ([0, 4, 1] : List (Fin 8)) = [] ∧
      compatibleIsomorphMatches (fun _ => near8) (List.finRange 8) ['A', 'B', 'A'] [0, 4, 1] =
        [0] :=
  ⟨by rw [isomorphMatchesList_eq_filter_range]; decide, by decide⟩

-- Per-letter side condition + `List.Forall₂` bridge: requiring `'A'` to map to `≥ 4` rules out
-- the common `near8` neighbors `{7, 0, 1} ∩ {0, 1, 2} = {0, 1}` of `0` and `1`, refuting
-- `['A', 'B', 'A']` in one line even though `near8` alone matched at shift 0 above.
private example {ct : List (Fin 8)} (hrel : List.Forall₂ near8 ct [0, 4, 1]) :
    ¬ ∃ (f : Char → Fin 8) (pre suf : List (Fin 8)),
      Set.InjOn f {a : Char | a ∈ ['A', 'B', 'A']} ∧
      (∀ a ∈ ['A', 'B', 'A'], (a = 'A' → 4 ≤ (f a).val)) ∧
      ct = pre ++ ['A', 'B', 'A'].map f ++ suf :=
  no_compatible_injOn_infix_of_forall₂
    (fun a b c => (a = 'A' → 4 ≤ b.val) ∧ near8 b c)
    (fun _ _ _ hs hr => ⟨hs, hr⟩) (fun _ _ => List.mem_finRange _) hrel (by decide)

-- Pure-observation `List.Forall₂` refutation one-liner (no side condition): `['A', 'A']` cannot
-- occur in any `near8`-noisy realization of `[0, 4]`.
private example {ct : List (Fin 8)} (hrel : List.Forall₂ near8 ct [0, 4]) :
    ¬ ∃ (f : Char → Fin 8) (pre suf : List (Fin 8)),
      Set.InjOn f {a : Char | a ∈ ['A', 'A']} ∧
      ct = pre ++ ['A', 'A'].map f ++ suf :=
  no_injOn_infix_of_forall₂_of_eq_nil (fun _ _ => List.mem_finRange _) hrel (by decide)

-- Non-trivial pigeonhole CNF/LRUP refutation: 4 distinct letters `['A', 'B', 'C', 'D']` against
-- `[0, 0, 0, 0]` under `near8`, where every letter has 3 valid candidates `{7, 0, 1}` (no empty
-- unary domain), yet `DPLL.solve` reports the CNF encoding unsatisfiable.
private example :
    ¬ IsCompatibleIsomorph (fun _ => near8) ['A', 'B', 'C', 'D']
      ([0, 0, 0, 0] : List (Fin 8)) := by
  rw [← isCompatibleIsomorphIn_iff_of_forall_mem (fun _ => near8) List.mem_finRange]
  let φ := compatibleIsomorphCNF (fun _ => near8) (List.finRange 8) ['A', 'B', 'C', 'D']
    [0, 0, 0, 0]
  have hunsat : (DPLL.solve φ).isSat = false := by decide
  intro h
  have hsat := (isSat_solve_compatibleIsomorphCNF_iff (fun _ => near8) (List.finRange 8)
    ['A', 'B', 'C', 'D'] [0, 0, 0, 0]).mpr h
  rw [hunsat] at hsat
  cases hsat

end Cslib.Algorithms.Lean.ParameterizedMatching
