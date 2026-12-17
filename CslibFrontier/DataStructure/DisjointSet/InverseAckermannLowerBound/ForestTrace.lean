/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.ColoredForest
import Mathlib.Data.Fin.Basic

/-!
# Adversarial Policies, Ranked Forest Traces, Tournaments, and Lifting

This module defines memoryless-on-forest-state adversarial policies (`AdversaryPolicy`), the
operational execution relations (`IsValidForestExec`, `IsValidRankedForestExec`), and the
ghost-ranked trace calculus (`ForestTrace`) used to compose multi-level lower-bound schedules:

* **Root-linking tournaments:** `linkTwoRoots`, `pairRound`, and `tournament` pair `2 ^ m`
  equal-rank roots into a single root of rank `r₀ + m` while guaranteeing at least `2 ^ (m - 1)`
  losing colors have no incoming pointers from other colors.
* **Color lifting:** `ForestTrace.starLift` lifts a coarse-block trace to fine colors with `+1`
  extra crossing per distinct-color find via `colorCrossings_coarse_chain_le`, and
  `ForestTrace.blockLift` embeds a single-block trace into a multi-block forest.
* **Multi-token patching:** `patchPolicy` and `ForestTrace.toExec_patch` transfer any token-only
  `ForestTrace` onto an arbitrary initial multi-token forest `F₀` with arbitrary non-token pointers.

## Main definitions

* `Cslib.DataStructure.DisjointSet.LowerBound.AdversaryPolicy`: adversarial root-link tie-breaker
  paired with a valid path rewirer.
* `Cslib.DataStructure.DisjointSet.LowerBound.IsValidForestExec`: operational trace of root links
  and find queries tracking link count, query count, and color crossings.
* `Cslib.DataStructure.DisjointSet.LowerBound.IsValidRankedForestExec`: refined operational trace
  also tracking equal-ghost-rank linking.
* `Cslib.DataStructure.DisjointSet.LowerBound.ForestTrace`: ranked execution trace tracking active
  root pool, ghost ranks, link count, query list, and color crossings.
* `Cslib.DataStructure.DisjointSet.LowerBound.blockColor`: single-block restriction of a fine color
  assignment in `Fin (K * S)`.
* `Cslib.DataStructure.DisjointSet.LowerBound.recolorPolicy`,
  `Cslib.DataStructure.DisjointSet.LowerBound.patchPolicy`: policy adapters for color coarsening /
  block restriction and multi-token forest patching.

## Main results

* `Cslib.DataStructure.DisjointSet.LowerBound.tournament`: equal-rank pairing tournament on `2 ^ m`
  roots producing `2 ^ (m - 1)` non-entered loser colors.
* `Cslib.DataStructure.DisjointSet.LowerBound.ForestTrace.starLift`: lifts coarse traces to fine
  traces with `cCoarse + qs.length ≤ cFine`.
* `Cslib.DataStructure.DisjointSet.LowerBound.ForestTrace.blockLift`: embeds single-block traces
  into a product coloring `Fin (K * S)`.
* `Cslib.DataStructure.DisjointSet.LowerBound.ForestTrace.refineColor`: lifts a trace for a merged
  coloring `g ∘ col₀` to the finer coloring `col₀` without losing color crossings.
* `Cslib.DataStructure.DisjointSet.LowerBound.ForestTrace.toExec`: forgets the active root pool,
  giving an `IsValidRankedForestExec`.
* `Cslib.DataStructure.DisjointSet.LowerBound.ForestTrace.toExec_patch`: translates a token-active
  `ForestTrace` under `patchPolicy` into an `IsValidRankedForestExec` from any multi-token forest.

## Implementation notes

Multi-component linking invariants (`LinkOutcome`, `PairOutcome`, `TournamentOutcome`) are modeled
as `Prop`-valued `structure`s with named fields rather than nested conjunction chains, eliminating
positional projections in `tournament` and downstream schedule constructions.

## References

* [Tarjan1977]
* [Tarjan1979]
* [TarjanVanLeeuwen1984]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.DisjointSet.LowerBound

/-! ### Adversarial policies and execution traces -/

/-- Memoryless-on-forest-state adversarial policy packaging a root-link tie-breaker (function of
current parent pointers) and a strict-ancestor find-path rewirer (`IsValidPathRewire`). Compared
with general separable pointer machines in [Tarjan1979], this restricts restructuring to ancestor
rewiring without auxiliary state; note the adversarial schedule only links roots of equal ghost
rank `r` (so each merged root combines `2 ^ r` original root tokens, even when a host forest has
differing pre-existing physical sizes or heights). -/
structure AdversaryPolicy (K V : ℕ) where
  /-- Tie-breaker given current parent pointers and two distinct component roots. -/
  firstWins : (Fin V → Fin V) → Fin V → Fin V → Bool
  /-- Find-path ancestor rewirer applied whenever node `v` is queried. -/
  rewire : ColoredPointerForest K V → Fin V → ColoredPointerForest K V
  /-- Every rewiring step satisfies `IsValidPathRewire`. -/
  valid_rewire : ∀ F v, IsValidPathRewire F (rewire F v) v

/-- Operational trace of root links (governed by `pol.firstWins`) and find queries (governed by
`pol.rewire`), recording exact link count, query count, and total `colorCrossings` traversed. -/
inductive IsValidForestExec {K V : ℕ} (pol : AdversaryPolicy K V) :
    ColoredPointerForest K V → ColoredPointerForest K V → ℕ → ℕ → ℕ → Prop
  /-- Empty execution with `0` links, `0` queries, and `0` color crossings. -/
  | refl (F : ColoredPointerForest K V) : IsValidForestExec pol F F 0 0 0
  /-- Link two distinct current roots according to `pol.firstWins F.parent r₁ r₂`. -/
  | link {F F₁ F₂ : ColoredPointerForest K V} {r₁ r₂ : Fin V} {nl q c : ℕ}
      (hr₁ : F.parent r₁ = r₁) (hr₂ : F.parent r₂ = r₂) (hne : r₁ ≠ r₂)
      (hcol : F₁.col = F.col)
      (hpar : F₁.parent = if pol.firstWins F.parent r₁ r₂ then Function.update F.parent r₂ r₁
        else Function.update F.parent r₁ r₂)
      (hrest : IsValidForestExec pol F₁ F₂ nl q c) :
      IsValidForestExec pol F F₂ (nl + 1) q c
  /-- Query `v`, charging `colorCrossings F.col (rootChain F V v)` and rewiring via
  `pol.rewire`. -/
  | find {F F₂ : ColoredPointerForest K V} (v : Fin V) {nl q c : ℕ}
      (hrest : IsValidForestExec pol (pol.rewire F v) F₂ nl q c) :
      IsValidForestExec pol F F₂ nl (q + 1) (colorCrossings F.col (rootChain F V v) + c)

/-- Refined operational trace tracking link count, query count, total `colorCrossings`, and
ghost union-by-rank `grk` so every link merges two roots of equal ghost rank (`grk r₁ = grk r₂`),
hence combining `2 ^ r` initial root tokens at ghost rank `r` when initialized at
`grk₀ = fun _ => 0`. -/
inductive IsValidRankedForestExec {K V : ℕ} (pol : AdversaryPolicy K V) :
    ColoredPointerForest K V → (Fin V → ℕ) → ColoredPointerForest K V → (Fin V → ℕ) →
    ℕ → ℕ → ℕ → Prop
  /-- Empty execution with `0` links, `0` queries, and `0` color crossings. -/
  | refl (F : ColoredPointerForest K V) (grk : Fin V → ℕ) :
      IsValidRankedForestExec pol F grk F grk 0 0 0
  /-- Link two distinct current roots of equal ghost rank, incrementing the winner's rank. -/
  | link {F F₁ F₂ : ColoredPointerForest K V} {grk grk₂ : Fin V → ℕ}
      {r₁ r₂ : Fin V} {nl q c : ℕ}
      (hr₁ : F.parent r₁ = r₁) (hr₂ : F.parent r₂ = r₂) (hne : r₁ ≠ r₂)
      (hgrk : grk r₁ = grk r₂) (hcol : F₁.col = F.col)
      (hpar : F₁.parent = if pol.firstWins F.parent r₁ r₂ then Function.update F.parent r₂ r₁
        else Function.update F.parent r₁ r₂)
      (hrest : IsValidRankedForestExec pol F₁
        (let w := if pol.firstWins F.parent r₁ r₂ then r₁ else r₂
         Function.update grk w (grk w + 1)) F₂ grk₂ nl q c) :
      IsValidRankedForestExec pol F grk F₂ grk₂ (nl + 1) q c
  /-- Query `v`, charging `colorCrossings F.col (rootChain F V v)` and rewiring via
  `pol.rewire`. -/
  | find {F F₂ : ColoredPointerForest K V} {grk grk₂ : Fin V → ℕ}
      (v : Fin V) {nl q c : ℕ}
      (hrest : IsValidRankedForestExec pol (pol.rewire F v) grk F₂ grk₂ nl q c) :
      IsValidRankedForestExec pol F grk F₂ grk₂ nl (q + 1)
        (colorCrossings F.col (rootChain F V v) + c)

/-- Forget ghost ranks from `IsValidRankedForestExec` to recover `IsValidForestExec`. -/
theorem IsValidRankedForestExec.toExec {K V : ℕ} {pol : AdversaryPolicy K V}
    {F₀ F₁ : ColoredPointerForest K V} {grk₀ grk₁ : Fin V → ℕ} {nl q c : ℕ}
    (ht : IsValidRankedForestExec pol F₀ grk₀ F₁ grk₁ nl q c) :
    IsValidForestExec pol F₀ F₁ nl q c := by
  induction ht with
  | refl F => exact .refl F
  | link hr₁ hr₂ hne _ hcol hpar _ ih => exact .link hr₁ hr₂ hne hcol hpar ih
  | find v _ ih => exact .find v ih

/-- Rich execution trace recording active root pool `R`, ghost union-by-rank array `grk`, link
count, exact queried-node list, and total `colorCrossings`. -/
inductive ForestTrace {K V : ℕ} (pol : AdversaryPolicy K V) (R : Fin V → Prop) :
    ColoredPointerForest K V → (Fin V → ℕ) → ColoredPointerForest K V → (Fin V → ℕ) →
    ℕ → List (Fin V) → ℕ → Prop
  /-- Empty trace with `0` links, no queries, and `0` crossings. -/
  | refl (F : ColoredPointerForest K V) (grk : Fin V → ℕ) :
      ForestTrace pol R F grk F grk 0 [] 0
  /-- Equal-rank link of two distinct roots in the active pool `R`. -/
  | link {F F₁ F₂ : ColoredPointerForest K V} {grk grk₂ : Fin V → ℕ}
      {r₁ r₂ : Fin V} {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
      (hR₁ : R r₁) (hR₂ : R r₂)
      (hr₁ : F.parent r₁ = r₁) (hr₂ : F.parent r₂ = r₂) (hne : r₁ ≠ r₂)
      (hgrk : grk r₁ = grk r₂) (hcol : F₁.col = F.col)
      (hpar : F₁.parent = if pol.firstWins F.parent r₁ r₂ then Function.update F.parent r₂ r₁
        else Function.update F.parent r₁ r₂)
      (hrest : ForestTrace pol R F₁
        (let w := if pol.firstWins F.parent r₁ r₂ then r₁ else r₂
         Function.update grk w (grk w + 1)) F₂ grk₂ nl qs c) :
      ForestTrace pol R F grk F₂ grk₂ (nl + 1) qs c
  /-- Non-trivial find query on `v` whose root has a distinct color from `v`. -/
  | find {F F₂ : ColoredPointerForest K V} {grk grk₂ : Fin V → ℕ}
      (v : Fin V) {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
      (hne_root : F.col (F.parent^[V] v) ≠ F.col v)
      (hrest : ForestTrace pol R (pol.rewire F v) grk F₂ grk₂ nl qs c) :
      ForestTrace pol R F grk F₂ grk₂ nl (v :: qs)
        (colorCrossings F.col (rootChain F V v) + c)

/-- Single-block coloring restricting fine colors in block `B` to `Fin S` and sending all other
blocks to `⟨0, hS⟩`. -/
@[expose] def blockColor {K S V : ℕ} (col₀ : Fin V → Fin (K * S)) (B : Fin K) (hS : 0 < S)
    (u : Fin V) : Fin S :=
  if (col₀ u).val / S = B.val then ⟨(col₀ u).val % S, Nat.mod_lt _ hS⟩ else ⟨0, hS⟩

/-! ### Root-linking primitives and `ForestTrace` combinators -/

section TracePrimitives

variable {K V : ℕ}

/-- Linking a distinct root `lose` under another root `win` preserves acyclicity. -/
private theorem linkParent_acyclic_of_roots (F : ColoredPointerForest K V)
    {win lose : Fin V} (hwin : F.parent win = win) (hlose : F.parent lose = lose)
    (hne : win ≠ lose) :
    ∀ u : Fin V,
      Function.update F.parent lose win ((Function.update F.parent lose win)^[V] u) =
        (Function.update F.parent lose win)^[V] u := by
  have hposV : 1 ≤ V := Nat.one_le_of_lt win.isLt
  refine acyclic_of_measure (Function.update F.parent lose win)
    (fun u => (rootChain F V u).length + if F.parent^[V] u = lose then V else 0) fun u => ?_
  by_cases hul : u = lose
  · subst hul
    refine Or.inr ?_
    simp only [Function.update_self, Function.iterate_fixed hwin V,
      Function.iterate_fixed hlose V, hne, ↓reduceIte, Nat.add_zero,
      rootChain_eq_of_parent_eq F hwin, List.length_singleton]
    have hlen := rootChain_length_pos F V u
    omega
  · rw [Function.update_of_ne hul]
    by_cases hpu : F.parent u = u
    · exact Or.inl hpu
    · refine Or.inr ?_
      rw [iterate_parent_step F u]
      conv_rhs => rw [rootChain_eq_cons_of_ne F hpu]
      simp only [List.length_cons]
      omega

/-- After linking root `lose` under root `win`, every node in `lose`'s component reaches `win` and
all other nodes keep their root. -/
private theorem linkParent_iterate_root (F F' : ColoredPointerForest K V)
    {win lose : Fin V} (hwin : F.parent win = win) (hlose : F.parent lose = lose)
    (hne : win ≠ lose) (hpar : F'.parent = Function.update F.parent lose win) :
    ∀ u : Fin V, F'.parent^[V] u = if F.parent^[V] u = lose then win else F.parent^[V] u := by
  have hwin' : F'.parent win = win := by
    rw [hpar, Function.update_of_ne hne, hwin]
  have hlose' : F'.parent lose = win := by
    rw [hpar, Function.update_self]
  suffices ∀ (m : ℕ) (u : Fin V), (rootChain F V u).length ≤ m →
      F'.parent^[V] u = if F.parent^[V] u = lose then win else F.parent^[V] u from
    fun u => this _ u (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro u hle
    exact absurd (rootChain_length_pos F V u) (Nat.not_lt_of_ge hle)
  | succ m ih =>
    intro u hle
    by_cases hul : u = lose
    · subst hul
      cases V with
      | zero => exact Fin.elim0 u
      | succ f =>
        rw [Function.iterate_succ_apply, hlose', Function.iterate_fixed hwin',
          Function.iterate_fixed hlose, ite_eq_left rfl]
    · have hpu' : F'.parent u = F.parent u := by rw [hpar, Function.update_of_ne hul]
      by_cases hpu : F.parent u = u
      · rw [Function.iterate_fixed (hpu'.trans hpu), Function.iterate_fixed hpu,
          ite_eq_right hul]
      · have hlen' : (rootChain F V (F.parent u)).length ≤ m := by
          rw [rootChain_eq_cons_of_ne F hpu, List.length_cons] at hle
          omega
        rw [← iterate_parent_step F' u, hpu', ih _ hlen', iterate_parent_step F u]

/-- A root link between two nodes in `S` preserves parent-closure of `S`. -/
private theorem linkStep_preserve {p p' : Fin V → Fin V} {r₁ r₂ : Fin V} {fw : Bool}
    {S : Fin V → Prop}
    (hpar : p' = if fw then Function.update p r₂ r₁ else Function.update p r₁ r₂)
    (h₁ : S r₁) (h₂ : S r₂) (hcl : ∀ u, S u → S (p u)) :
    ∀ u, S u → S (p' u) := by
  intro u hu
  rw [hpar]
  cases fw <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases h : u = r₁
    · subst h
      rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact hcl u hu
  · by_cases h : u = r₂
    · subst h
      rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact hcl u hu

/-- Updating `lose`'s parent to `win` preserves no-entry for every color `c ≠ col win`. -/
private theorem update_no_enter {p p' : Fin V → Fin V} {col : Fin V → Fin K}
    {lose win : Fin V} {c : Fin K} (hp : p' = Function.update p lose win) (hwin : col win ≠ c)
    (hno : ∀ u : Fin V, col u ≠ c → col (p u) ≠ c) :
    ∀ u : Fin V, col u ≠ c → col (p' u) ≠ c := by
  rw [hp]
  intro u hu
  by_cases hul : u = lose
  · subst hul
    simpa only [Function.update_self] using hwin
  · rw [Function.update_of_ne hul]
    exact hno u hu

/-- After linking `lose` under `win`, `win` stays a root and both `win` and `lose` reach `win`. -/
private theorem linkParent_both_root (F F' : ColoredPointerForest K V)
    {win lose : Fin V} (hwin : F.parent win = win) (hne : win ≠ lose)
    (hpar : F'.parent = Function.update F.parent lose win) :
    F'.parent win = win ∧ F'.parent^[V] win = win ∧ F'.parent^[V] lose = win := by
  have hwin' : F'.parent win = win := by
    rw [hpar, Function.update_of_ne hne, hwin]
  have hwin_it : F'.parent^[V] win = win := Function.iterate_fixed hwin' V
  have hlose_it : F'.parent^[V] lose = win := by
    cases V with
    | zero => exact Fin.elim0 lose
    | succ f =>
      have hl : F'.parent lose = win := by rw [hpar, Function.update_self]
      rw [Function.iterate_succ_apply, hl, Function.iterate_fixed hwin']
  exact ⟨hwin', hwin_it, hlose_it⟩

section ForestTraceProps

variable {pol : AdversaryPolicy K V} {R : Fin V → Prop}
  {F₀ F₁ F₂ : ColoredPointerForest K V} {grk₀ grk₁ grk₂ : Fin V → ℕ}
  {nl nl₁ nl₂ c c₁ c₂ : ℕ} {qs qs₁ qs₂ : List (Fin V)}

/-- Every `ForestTrace` leaves the node coloring unchanged. -/
theorem ForestTrace.col_eq (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl qs c) :
    F₁.col = F₀.col := by
  induction ht with
  | refl => rfl
  | link _ _ _ _ _ _ hcol _ _ ih => exact ih.trans hcol
  | @find F _ _ _ v _ _ _ _ _ ih => exact ih.trans (pol.valid_rewire F v).col_eq

/-- Forget the active root pool and the identities of the queried nodes of a `ForestTrace`. -/
theorem ForestTrace.toExec (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl qs c) :
    IsValidRankedForestExec pol F₀ grk₀ F₁ grk₁ nl qs.length c := by
  induction ht with
  | refl F grk => exact .refl F grk
  | link _ _ hr₁ hr₂ hne hgrk hcol hpar _ ih => exact .link hr₁ hr₂ hne hgrk hcol hpar ih
  | find v _ _ ih => exact .find v ih

/-- Widening the allowed active root pool preserves `ForestTrace`. -/
theorem ForestTrace.mono {R₁ R₂ : Fin V → Prop} (hR : ∀ u, R₁ u → R₂ u)
    (ht : ForestTrace pol R₁ F₀ grk₀ F₁ grk₁ nl qs c) :
    ForestTrace pol R₂ F₀ grk₀ F₁ grk₁ nl qs c := by
  induction ht with
  | refl F grk => exact .refl F grk
  | link hR₁ hR₂ hr₁ hr₂ hne hgrk hcol hpar _ ih =>
    exact .link (hR _ hR₁) (hR _ hR₂) hr₁ hr₂ hne hgrk hcol hpar ih
  | find v hne_root _ ih => exact .find v hne_root ih

/-- Sequential composition of `ForestTrace`s adds links and crossings and appends queries. -/
theorem ForestTrace.trans (h₁ : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl₁ qs₁ c₁)
    (h₂ : ForestTrace pol R F₁ grk₁ F₂ grk₂ nl₂ qs₂ c₂) :
    ForestTrace pol R F₀ grk₀ F₂ grk₂ (nl₁ + nl₂) (qs₁ ++ qs₂) (c₁ + c₂) := by
  induction h₁ with
  | refl =>
    simpa only [Nat.zero_add, List.nil_append] using h₂
  | link hR₁ hR₂ hr₁ hr₂ hne hgrk hcol hpar _ ih =>
    rw [Nat.succ_add]
    exact .link hR₁ hR₂ hr₁ hr₂ hne hgrk hcol hpar (ih h₂)
  | find v hne_root _ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .find v hne_root (ih h₂)

/-- Nodes sharing a root before a `ForestTrace` still share a root afterwards. -/
theorem ForestTrace.same_root (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl qs c)
    {a b : Fin V} (hab : F₀.parent^[V] a = F₀.parent^[V] b) :
    F₁.parent^[V] a = F₁.parent^[V] b := by
  induction ht with
  | refl => exact hab
  | @link F F_mid _ _ _ r₁ r₂ _ _ _ _ _ hr₁ hr₂ hne _ _ hpar _ ih =>
    apply ih
    cases hfw : pol.firstWins F.parent r₁ r₂
    · simp only [hfw, Bool.false_eq_true, ↓reduceIte] at hpar
      rw [linkParent_iterate_root F F_mid hr₂ hr₁ hne.symm hpar a,
        linkParent_iterate_root F F_mid hr₂ hr₁ hne.symm hpar b, hab]
    · simp only [hfw, ↓reduceIte] at hpar
      rw [linkParent_iterate_root F F_mid hr₁ hr₂ hne hpar a,
        linkParent_iterate_root F F_mid hr₁ hr₂ hne hpar b, hab]
  | @find F _ _ _ v _ _ _ _ _ ih =>
    apply ih
    rw [(pol.valid_rewire F v).iterate_root_eq a,
      (pol.valid_rewire F v).iterate_root_eq b, hab]

/-- A pure-find trace (empty active root pool) preserves every node's root. -/
theorem ForestTrace.iterate_root_eq_of_empty
    (ht : ForestTrace pol (fun _ => False) F₀ grk₀ F₁ grk₁ nl qs c) (u : Fin V) :
    F₁.parent^[V] u = F₀.parent^[V] u := by
  induction ht with
  | refl => rfl
  | link hR₁ => exact False.elim hR₁
  | @find F _ _ _ v _ _ _ _ _ ih =>
    exact ih.trans ((pol.valid_rewire F v).iterate_root_eq u)

/-- Ghost ranks outside the active root pool `R` are untouched by a `ForestTrace`. -/
theorem ForestTrace.grk_of_not_R (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl qs c)
    {u : Fin V} (hu : ¬ R u) : grk₁ u = grk₀ u := by
  induction ht with
  | refl => rfl
  | @link F _ _ _ _ r₁ r₂ _ _ _ hR₁ hR₂ _ _ _ _ _ _ _ ih =>
    rw [ih]
    cases pol.firstWins F.parent r₁ r₂
    · exact Function.update_of_ne (fun h => hu (by rwa [h])) _ _
    · exact Function.update_of_ne (fun h => hu (by rwa [h])) _ _
  | find _ _ _ ih => exact ih

/-- If no active root maps to `c₀`, a `ForestTrace` preserves the no-entry invariant into `c₀`. -/
theorem ForestTrace.no_enter {α : Type} (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl qs c)
    (f : Fin K → α) (c₀ : α)
    (hR : ∀ r, R r → f (F₀.col r) ≠ c₀)
    (hno : ∀ u : Fin V, f (F₀.col u) ≠ c₀ → f (F₀.col (F₀.parent u)) ≠ c₀) :
    ∀ u : Fin V, f (F₁.col u) ≠ c₀ → f (F₁.col (F₁.parent u)) ≠ c₀ := by
  induction ht with
  | refl => exact hno
  | link hR₁ hR₂ _ _ _ _ hcol hpar _ ih =>
    refine ih (by rwa [hcol]) fun u hu => ?_
    rw [hcol] at hu ⊢
    exact linkStep_preserve hpar (hR _ hR₁) (hR _ hR₂) hno u hu
  | @find F _ _ _ v _ _ _ _ _ ih =>
    exact ih (by rwa [(pol.valid_rewire F v).col_eq])
      ((pol.valid_rewire F v).no_enter f c₀ hno)

/-- When all active roots and queried nodes lie in a parent-closed set `S`, `S` stays parent-closed
and nodes outside `S` keep their original parent pointers. -/
theorem ForestTrace.closed_outside {S : Fin V → Prop}
    (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl qs c)
    (hclosed : ∀ u, S u → S (F₀.parent u))
    (hR : ∀ r, R r → S r) (hqs : ∀ v ∈ qs, S v) :
    (∀ u, S u → S (F₁.parent u)) ∧ (∀ u, ¬ S u → F₁.parent u = F₀.parent u) := by
  induction ht with
  | refl => exact ⟨hclosed, fun _ _ => rfl⟩
  | @link F F_mid _ _ _ r₁ r₂ _ _ _ hR₁ hR₂ _ _ _ _ _ hpar _ ih =>
    have hstep_cl := linkStep_preserve hpar (hR _ hR₁) (hR _ hR₂) hclosed
    have hstep_out : ∀ u, ¬ S u → F_mid.parent u = F.parent u := fun u hu => by
      rw [hpar]
      cases pol.firstWins F.parent r₁ r₂
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Function.update_of_ne (fun (h : u = r₁) => hu (h.symm ▸ hR r₁ hR₁)) _ _
      · simp only [↓reduceIte]
        exact Function.update_of_ne (fun (h : u = r₂) => hu (h.symm ▸ hR r₂ hR₂)) _ _
    obtain ⟨hcl₁, hout₁⟩ := ih hstep_cl hqs
    exact ⟨hcl₁, fun u hu => (hout₁ u hu).trans (hstep_out u hu)⟩
  | @find F _ _ _ v _ qs' _ _ _ ih =>
    have hv : S v := hqs v List.mem_cons_self
    have hrw := pol.valid_rewire F v
    have hstep_cl := hrw.preserve hclosed hv
    have hstep_out : ∀ u, ¬ S u → (pol.rewire F v).parent u = F.parent u := fun u hu =>
      hrw.parent_eq_of_notMem u fun hm => hu (mem_rootChain_closed F hclosed hv hm)
    obtain ⟨hcl₁, hout₁⟩ := ih hstep_cl (fun w hw => hqs w (List.mem_cons_of_mem v hw))
    exact ⟨hcl₁, fun u hu => (hout₁ u hu).trans (hstep_out u hu)⟩

/-- A link-only trace leaves the parent of every node outside the active root pool `R` unchanged. -/
private theorem ForestTrace.parent_of_not_R_nil (ht : ForestTrace pol R F₀ grk₀ F₁ grk₁ nl [] c)
    {u : Fin V} (hu : ¬ R u) : F₁.parent u = F₀.parent u := by
  generalize hqs : ([] : List (Fin V)) = qs at ht
  induction ht with
  | refl => rfl
  | @link F _ _ _ _ r₁ r₂ _ _ _ hR₁ hR₂ _ _ _ _ _ hpar _ ih =>
    rw [ih hqs, hpar]
    cases pol.firstWins F.parent r₁ r₂
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Function.update_of_ne (fun h => hu (by rwa [h])) _ _
    · simp only [↓reduceIte]
      exact Function.update_of_ne (fun h => hu (by rwa [h])) _ _
  | find _ _ _ _ => cases hqs

end ForestTraceProps

/-! ### Recoloring and lifting combinators -/

/-- Adapt an adversarial policy from coloring `col₀ : Fin V → Fin K₁` to any target color space
`Fin K₂` while applying the same parent-pointer rewirings. -/
@[expose] def recolorPolicy {K₁ K₂ V : ℕ} (pol : AdversaryPolicy K₁ V) (col₀ : Fin V → Fin K₁) :
    AdversaryPolicy K₂ V where
  firstWins := pol.firstWins
  rewire G v :=
    let F' := pol.rewire ⟨G.parent, col₀, G.acyclic⟩ v
    ⟨F'.parent, G.col, F'.acyclic⟩
  valid_rewire G v := by
    let F : ColoredPointerForest K₁ V := ⟨G.parent, col₀, G.acyclic⟩
    have hrw := pol.valid_rewire F v
    have hch : rootChain G V v = rootChain F V v := rootChain_parent_independent G F rfl V v
    refine ⟨rfl, hrw.parent_root, fun u hu => hrw.parent_eq_of_notMem u (hch ▸ hu), fun i hi => ?_⟩
    obtain ⟨j, hj, hij, hpij⟩ := hrw.reparent_strict_ancestor i (hch ▸ hi)
    refine ⟨j, hch.symm ▸ hj, hij, ?_⟩
    simpa only [hch] using hpij

/-- Lift a trace under `recolorPolicy pol col₀` whose coloring is a merging `g ∘ col₀` back to the
finer coloring `col₀`, with the same links and queries and at least as many color crossings. -/
theorem ForestTrace.refineColor {K₁ K₂ V : ℕ} (pol : AdversaryPolicy K₁ V)
    (col₀ : Fin V → Fin K₁) (g : Fin K₁ → Fin K₂) {R : Fin V → Prop}
    {G₀ G₁ : ColoredPointerForest K₂ V} {grk₀ grk₁ : Fin V → ℕ}
    {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
    (ht : ForestTrace (recolorPolicy pol col₀) R G₀ grk₀ G₁ grk₁ nl qs c)
    (hG₀ : G₀.col = g ∘ col₀) :
    ∃ c' : ℕ, ForestTrace pol R ⟨G₀.parent, col₀, G₀.acyclic⟩ grk₀
      ⟨G₁.parent, col₀, G₁.acyclic⟩ grk₁ nl qs c' ∧ c ≤ c' := by
  induction ht with
  | refl G grk => exact ⟨0, .refl _ grk, Nat.le_refl 0⟩
  | @link _ G_mid _ _ _ _ _ _ _ _ hR₁ hR₂ hr₁ hr₂ hne hgrk hcol hpar _ ih =>
    obtain ⟨c', htr, hle⟩ := ih (hcol.trans hG₀)
    exact ⟨c', .link (F₁ := ⟨G_mid.parent, col₀, G_mid.acyclic⟩)
      hR₁ hR₂ hr₁ hr₂ hne hgrk rfl hpar htr, hle⟩
  | @find G _ _ _ v _ _ _ hne_root _ ih =>
    let F : ColoredPointerForest K₁ V := ⟨G.parent, col₀, G.acyclic⟩
    have hF'_eq : pol.rewire F v = ⟨(pol.rewire F v).parent, col₀, (pol.rewire F v).acyclic⟩ := by
      ext u <;> simp only [(pol.valid_rewire F v).col_eq, F]
    obtain ⟨c', htr, hle⟩ := ih hG₀
    refine ⟨_, .find (F := F) v
      (fun heq => hne_root (by simp only [hG₀, Function.comp_apply]; exact congrArg g heq))
      (hF'_eq.symm ▸ htr), Nat.add_le_add ?_ hle⟩
    rw [hG₀, rootChain_parent_independent G F rfl V v]
    exact colorCrossings_map_le col₀ g _

/-- **Trace-Level Star-Lift:** lift a coarse `Fin K` trace under `recolorPolicy pol col₀` back to
fine colors `col₀ : Fin V → Fin (K * S)`, adding at least `qs.length` extra fine color crossings. -/
theorem ForestTrace.starLift {K S V : ℕ} (pol : AdversaryPolicy (K * S) V)
    (col₀ : Fin V → Fin (K * S)) {R : Fin V → Prop}
    {G₀ G₁ : ColoredPointerForest K V} {grk₀ grk₁ : Fin V → ℕ}
    {nl : ℕ} {qs : List (Fin V)} {cCoarse : ℕ}
    (ht : ForestTrace (recolorPolicy pol col₀) R G₀ grk₀ G₁ grk₁ nl qs cCoarse)
    (hG₀ : G₀.col = coarseColor ∘ col₀)
    (hnd : (qs.map col₀).Nodup)
    (hR : ∀ v ∈ qs, ∀ r, R r → col₀ r ≠ col₀ v)
    (hno : ∀ v ∈ qs, ∀ u : Fin V, col₀ u ≠ col₀ v → col₀ (G₀.parent u) ≠ col₀ v)
    (hloc : ∀ v ∈ qs, ∀ u : Fin V, col₀ u = col₀ v →
      (col₀ (G₀.parent u)).val / S = (col₀ v).val / S) :
    ∃ cFine : ℕ,
      ForestTrace pol R ⟨G₀.parent, col₀, G₀.acyclic⟩ grk₀
        ⟨G₁.parent, col₀, G₁.acyclic⟩ grk₁ nl qs cFine ∧
      cCoarse + qs.length ≤ cFine := by
  induction ht with
  | refl G grk => exact ⟨0, .refl _ grk, Nat.le_refl 0⟩
  | @link G G_mid _ _ _ r₁ r₂ _ qsl _ hR₁ hR₂ hr₁ hr₂ hne hgrk hcol hpar _ ih =>
    -- Active roots avoid every queried fine color, so a root link preserves both `hno` and `hloc`.
    have hno' : ∀ v ∈ qsl, ∀ u : Fin V, col₀ u ≠ col₀ v → col₀ (G_mid.parent u) ≠ col₀ v :=
      fun v hv => linkStep_preserve hpar (hR v hv r₁ hR₁) (hR v hv r₂ hR₂) (hno v hv)
    have hloc' : ∀ v ∈ qsl, ∀ u : Fin V, col₀ u = col₀ v →
        (col₀ (G_mid.parent u)).val / S = (col₀ v).val / S := by
      intro v hv u hu
      have hur₁ : u ≠ r₁ := fun h => hR v hv r₁ hR₁ (h ▸ hu)
      have hur₂ : u ≠ r₂ := fun h => hR v hv r₂ hR₂ (h ▸ hu)
      rw [hpar]
      change (col₀ ((if pol.firstWins G.parent r₁ r₂ then Function.update G.parent r₂ r₁
        else Function.update G.parent r₁ r₂) u)).val / S = (col₀ v).val / S
      cases pol.firstWins G.parent r₁ r₂
      · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hur₁]
        exact hloc v hv u hu
      · simp only [↓reduceIte, Function.update_of_ne hur₂]
        exact hloc v hv u hu
    obtain ⟨cFine, htr, hle⟩ := ih (hcol.trans hG₀) hnd hR hno' hloc'
    exact ⟨cFine, .link (F₁ := ⟨G_mid.parent, col₀, G_mid.acyclic⟩)
      hR₁ hR₂ hr₁ hr₂ hne hgrk rfl hpar htr, hle⟩
  | @find G _ _ _ v _ qs' cRest hne_root _ ih =>
    -- Charge `+1` extra fine crossing on `v`, then propagate `hno` and `hloc` to remaining queries.
    let F : ColoredPointerForest (K * S) V := ⟨G.parent, col₀, G.acyclic⟩
    obtain ⟨hv_notMem, hnd'⟩ := List.nodup_cons.mp hnd
    have hne_fine : col₀ (G.parent^[V] v) ≠ col₀ v := fun heq =>
      hne_root (by simp only [hG₀, Function.comp_apply, heq])
    have hch : rootChain G V v = rootChain F V v := rootChain_parent_independent G F rfl V v
    have hlift : colorCrossings G.col (rootChain G V v) + 1 ≤
        colorCrossings F.col (rootChain F V v) := by
      rw [hG₀, hch]
      exact colorCrossings_coarse_chain_le F coarseColor v
        (fun u hu => Fin.ext (hloc v List.mem_cons_self u hu)) hne_fine
    have hrw := pol.valid_rewire F v
    have hF'_eq : pol.rewire F v = ⟨(pol.rewire F v).parent, col₀, (pol.rewire F v).acyclic⟩ := by
      ext u <;> simp only [hrw.col_eq, F]
    have hno' : ∀ w ∈ qs', ∀ u : Fin V,
        col₀ u ≠ col₀ w → col₀ ((pol.rewire F v).parent u) ≠ col₀ w := by
      intro w hw
      have h := hrw.no_enter id (col₀ w) (hno w (List.mem_cons_of_mem v hw))
      simpa only [hrw.col_eq, F, id_eq] using h
    have hloc' : ∀ w ∈ qs', ∀ u : Fin V, col₀ u = col₀ w →
        (col₀ ((pol.rewire F v).parent u)).val / S = (col₀ w).val / S := by
      intro w hw u hu
      have hvw : col₀ v ≠ col₀ w := fun h => hv_notMem (h ▸ List.mem_map_of_mem hw)
      have hnot : u ∉ rootChain F V v := fun hm =>
        mem_rootChain_closed F (hno w (List.mem_cons_of_mem v hw)) hvw hm hu
      rw [hrw.parent_eq_of_notMem u hnot]
      exact hloc w (List.mem_cons_of_mem v hw) u hu
    obtain ⟨cFineRest, htr, hle⟩ := ih hG₀ hnd'
      (fun w hw => hR w (List.mem_cons_of_mem v hw)) hno' hloc'
    refine ⟨colorCrossings F.col (rootChain F V v) + cFineRest,
      .find v hne_fine (hF'_eq.symm ▸ htr), ?_⟩
    simp only [List.length_cons]
    omega

/-- **Block-Embedding Lift:** embed a trace inside a single `blockColor`-colored block `B` into the
full `Fin (K * S)` forest without changing crossings. -/
theorem ForestTrace.blockLift {K S V : ℕ} (pol : AdversaryPolicy (K * S) V)
    (col₀ : Fin V → Fin (K * S)) (B : Fin K) (hS : 0 < S) {R : Fin V → Prop}
    {G₀ G₁ : ColoredPointerForest S V} {grk₀ grk₁ : Fin V → ℕ}
    {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
    (ht : ForestTrace (recolorPolicy pol col₀) R G₀ grk₀ G₁ grk₁ nl qs c)
    (hG₀ : G₀.col = blockColor col₀ B hS)
    (hclosed : ∀ u : Fin V, (col₀ u).val / S = B.val → (col₀ (G₀.parent u)).val / S = B.val)
    (hR : ∀ r, R r → (col₀ r).val / S = B.val)
    (hqs : ∀ v ∈ qs, (col₀ v).val / S = B.val) :
    ForestTrace pol R ⟨G₀.parent, col₀, G₀.acyclic⟩ grk₀
      ⟨G₁.parent, col₀, G₁.acyclic⟩ grk₁ nl qs c := by
  induction ht with
  | refl G grk => exact .refl _ grk
  | @link G G_mid _ _ _ r₁ r₂ _ qsl _ hR₁ hR₂ hr₁ hr₂ hne hgrk hcol hpar _ ih =>
    have hcl' := linkStep_preserve hpar (hR r₁ hR₁) (hR r₂ hR₂) hclosed
    exact .link (F₁ := ⟨G_mid.parent, col₀, G_mid.acyclic⟩)
      hR₁ hR₂ hr₁ hr₂ hne hgrk rfl hpar (ih (hcol.trans hG₀) hcl' hqs)
  | @find G _ _ _ v _ qs' _ hne_root _ ih =>
    let F : ColoredPointerForest (K * S) V := ⟨G.parent, col₀, G.acyclic⟩
    have hv : (col₀ v).val / S = B.val := hqs v List.mem_cons_self
    have hrw := pol.valid_rewire F v
    have hF'_eq : pol.rewire F v = ⟨(pol.rewire F v).parent, col₀, (pol.rewire F v).acyclic⟩ := by
      ext u <;> simp only [hrw.col_eq, F]
    have hch : rootChain G V v = rootChain F V v := rootChain_parent_independent G F rfl V v
    have hmem_B : ∀ u ∈ rootChain F V v, (col₀ u).val / S = B.val :=
      fun u hu => mem_rootChain_closed F hclosed hv hu
    have hcc : colorCrossings G.col (rootChain G V v) = colorCrossings F.col (rootChain F V v) := by
      rw [hch]
      refine colorCrossings_congr_on G.col col₀ fun a ha b hb => ?_
      have haB := hmem_B a ha
      have hbB := hmem_B b hb
      simp only [hG₀, blockColor, haB, hbB, ↓reduceIte, Fin.ext_iff]
      refine ⟨fun hmod => ?_, fun h => by rw [h]⟩
      rw [← Nat.div_add_mod (col₀ a).val S, ← Nat.div_add_mod (col₀ b).val S, haB, hbB, hmod]
    have hne_fine : col₀ (G.parent^[V] v) ≠ col₀ v := fun heq =>
      hne_root (by simp only [hG₀, blockColor, heq])
    have hcl' := hrw.preserve hclosed hv
    rw [hcc]
    exact .find v hne_fine
      (hF'_eq.symm ▸ ih hG₀ hcl' fun w hw => hqs w (List.mem_cons_of_mem v hw))

/-! ### Equal-rank pairing rounds and tournaments -/

/-- Outcome of linking two equal-rank roots `r₁` and `r₂` under `pol`. -/
private structure LinkOutcome (pol : AdversaryPolicy K V)
    (F₀ F₁ : ColoredPointerForest K V) (grk₀ grk₁ : Fin V → ℕ)
    (r₁ r₂ w l : Fin V) : Prop where
  /-- `(w, l)` is either `(r₁, r₂)` or `(r₂, r₁)`. -/
  wl_cases : (w = r₁ ∧ l = r₂) ∨ (w = r₂ ∧ l = r₁)
  /-- Single-link trace witnessed on the root pool `{r₁, r₂}`. -/
  trace : ForestTrace pol (fun u => u = r₁ ∨ u = r₂) F₀ grk₀ F₁ grk₁ 1 [] 0
  /-- Node colors are preserved. -/
  col_eq : F₁.col = F₀.col
  /-- Only `l`'s parent changes, pointing to `w`. -/
  parent_eq : F₁.parent = Function.update F₀.parent l w
  /-- Only `w`'s ghost rank increments by `1`. -/
  grk_eq : grk₁ = Function.update grk₀ w (grk₀ w + 1)
  /-- The winner `w` remains a root. -/
  win_root : F₁.parent w = w
  /-- `r₁` reaches `w`. -/
  root_left : F₁.parent^[V] r₁ = w
  /-- `r₂` reaches `w`. -/
  root_right : F₁.parent^[V] r₂ = w

private theorem linkTwoRoots (pol : AdversaryPolicy K V)
    (F₀ : ColoredPointerForest K V) (grk₀ : Fin V → ℕ) {r₁ r₂ : Fin V}
    (hr₁ : F₀.parent r₁ = r₁) (hr₂ : F₀.parent r₂ = r₂) (hne : r₁ ≠ r₂)
    (hgrk : grk₀ r₁ = grk₀ r₂) :
    ∃ (F₁ : ColoredPointerForest K V) (grk₁ : Fin V → ℕ) (w l : Fin V),
      LinkOutcome pol F₀ F₁ grk₀ grk₁ r₁ r₂ w l := by
  let w : Fin V := if pol.firstWins F₀.parent r₁ r₂ then r₁ else r₂
  let l : Fin V := if pol.firstWins F₀.parent r₁ r₂ then r₂ else r₁
  have hwl : (w = r₁ ∧ l = r₂) ∨ (w = r₂ ∧ l = r₁) := by
    by_cases hfw : pol.firstWins F₀.parent r₁ r₂ = true
    · exact Or.inl ⟨ite_eq_left hfw, ite_eq_left hfw⟩
    · exact Or.inr ⟨ite_eq_right hfw, ite_eq_right hfw⟩
  have hpar_w : F₀.parent w = w := by
    rcases hwl with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
  have hpar_l : F₀.parent l = l := by
    rcases hwl with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
  have hne_wl : w ≠ l := by
    rcases hwl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hne
    · exact hne.symm
  let F₁ : ColoredPointerForest K V :=
    ⟨Function.update F₀.parent l w, F₀.col, linkParent_acyclic_of_roots F₀ hpar_w hpar_l hne_wl⟩
  let grk₁ : Fin V → ℕ := Function.update grk₀ w (grk₀ w + 1)
  have hpar_if : F₁.parent = if pol.firstWins F₀.parent r₁ r₂ then Function.update F₀.parent r₂ r₁
      else Function.update F₀.parent r₁ r₂ := by
    cases hfw : pol.firstWins F₀.parent r₁ r₂ <;> simp [F₁, w, l, hfw]
  obtain ⟨hw', hw_it, hl_it⟩ := linkParent_both_root F₀ F₁ hpar_w hne_wl rfl
  refine ⟨F₁, grk₁, w, l, hwl,
    .link (F₁ := F₁) (Or.inl rfl) (Or.inr rfl) hr₁ hr₂ hne hgrk rfl hpar_if (.refl F₁ grk₁),
    rfl, rfl, rfl, hw', ?_, ?_⟩
  · rcases hwl with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ hw_it
    · exact h2 ▸ hl_it
  · rcases hwl with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ hl_it
    · exact h1 ▸ hw_it

/-- Per-pair postcondition after one equal-rank pairing round on `2 * M` roots. -/
private structure PairOutcome {M : ℕ} (r₀ : ℕ)
    (F₀ F₁ : ColoredPointerForest K V) (grk₁ : Fin V → ℕ)
    (rt : Fin (2 * M) → Fin V) (win lose : Fin M → Fin (2 * M)) (j : Fin M) : Prop where
  win_lose_cases :
    (win j = ⟨2 * j.val, by omega⟩ ∧ lose j = ⟨2 * j.val + 1, by omega⟩) ∨
    (win j = ⟨2 * j.val + 1, by omega⟩ ∧ lose j = ⟨2 * j.val, by omega⟩)
  win_parent : F₁.parent (rt (win j)) = rt (win j)
  win_grk : grk₁ (rt (win j)) = r₀ + 1
  even_root : F₁.parent^[V] (rt ⟨2 * j.val, by omega⟩) = rt (win j)
  odd_root : F₁.parent^[V] (rt ⟨2 * j.val + 1, by omega⟩) = rt (win j)
  lose_no_enter :
    (∀ u : Fin V, F₀.col u ≠ F₀.col (rt (lose j)) →
      F₀.col (F₀.parent u) ≠ F₀.col (rt (lose j))) →
    ∀ u : Fin V, F₁.col u ≠ F₀.col (rt (lose j)) →
      F₁.col (F₁.parent u) ≠ F₀.col (rt (lose j))

private theorem pairRound (pol : AdversaryPolicy K V) {r₀ : ℕ} :
    ∀ (M : ℕ) (F₀ : ColoredPointerForest K V) (grk₀ : Fin V → ℕ) (rt : Fin (2 * M) → Fin V),
      Function.Injective (F₀.col ∘ rt) →
      (∀ i, F₀.parent (rt i) = rt i) →
      (∀ i, grk₀ (rt i) = r₀) →
      ∃ (F₁ : ColoredPointerForest K V) (grk₁ : Fin V → ℕ) (win lose : Fin M → Fin (2 * M)),
        ForestTrace pol (fun u => ∃ i, u = rt i) F₀ grk₀ F₁ grk₁ M [] 0 ∧
        ∀ j : Fin M, PairOutcome r₀ F₀ F₁ grk₁ rt win lose j
  | 0, F₀, grk₀, _, _, _, _ =>
    ⟨F₀, grk₀, Fin.elim0, Fin.elim0, .refl F₀ grk₀, fun j => Fin.elim0 j⟩
  | M + 1, F₀, grk₀, rt, hcol_inj, hpar, hgrk => by
    -- Link the final pair `(a₀, b₀) = (2 * M, 2 * M + 1)` first.
    have hrt_inj : Function.Injective rt := fun _ _ h => hcol_inj (congrArg F₀.col h)
    let a₀ : Fin (2 * (M + 1)) := ⟨2 * M, by omega⟩
    let b₀ : Fin (2 * (M + 1)) := ⟨2 * M + 1, by omega⟩
    have hab : a₀ ≠ b₀ := by simp [a₀, b₀, Fin.ext_iff]
    obtain ⟨F_mid, grk_mid, rw₀, rl₀, hlink⟩ :=
      linkTwoRoots pol F₀ grk₀ (hpar a₀) (hpar b₀) (fun h => hab (hrt_inj h))
        ((hgrk a₀).trans (hgrk b₀).symm)
    obtain ⟨w₀, l₀, hwl, rfl, rfl⟩ :
        ∃ w₀ l₀, ((w₀ = a₀ ∧ l₀ = b₀) ∨ (w₀ = b₀ ∧ l₀ = a₀)) ∧ rt w₀ = rw₀ ∧ rt l₀ = rl₀ :=
      hlink.wl_cases.elim (fun ⟨h1, h2⟩ => ⟨a₀, b₀, Or.inl ⟨rfl, rfl⟩, h1.symm, h2.symm⟩)
        (fun ⟨h1, h2⟩ => ⟨b₀, a₀, Or.inr ⟨rfl, rfl⟩, h1.symm, h2.symm⟩)
    -- Recurse on the prefix of `2 * M` untouched roots.
    let castSub : Fin (2 * M) → Fin (2 * (M + 1)) := fun i => ⟨i.val, by omega⟩
    let rt' : Fin (2 * M) → Fin V := rt ∘ castSub
    have hsub_ne : ∀ (i : Fin (2 * M)) (x : Fin (2 * (M + 1))), 2 * M ≤ x.val → castSub i ≠ x :=
      fun i x hx h => Nat.not_le_of_gt i.isLt (congrArg Fin.val h ▸ hx)
    have hsub_ne_w₀ : ∀ i : Fin (2 * M), castSub i ≠ w₀ := fun i =>
      hsub_ne i w₀ (by rcases hwl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [a₀, b₀])
    have hsub_ne_l₀ : ∀ i : Fin (2 * M), castSub i ≠ l₀ := fun i =>
      hsub_ne i l₀ (by rcases hwl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [a₀, b₀])
    have hwl_ne : w₀ ≠ l₀ :=
      hwl.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hab) (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hab.symm)
    obtain ⟨F₁, grk₁, win', lose', htr', hper'⟩ :=
      pairRound pol M F_mid grk_mid rt'
        (fun _ _ h => Fin.ext (Fin.mk.inj
          (hcol_inj (by simpa only [Function.comp_apply, rt', hlink.col_eq] using h))))
        (fun i => by
          have hne : rt' i ≠ rt l₀ := fun h => hsub_ne_l₀ i (hrt_inj h)
          rw [hlink.parent_eq, Function.update_of_ne hne]
          exact hpar (castSub i))
        (fun i => by
          have hne : rt' i ≠ rt w₀ := fun h => hsub_ne_w₀ i (hrt_inj h)
          rw [hlink.grk_eq, Function.update_of_ne hne]
          exact hgrk (castSub i))
    -- Combine the trace and verify `PairOutcome` for prefix pairs (`j < M`) and the last pair.
    let win : Fin (M + 1) → Fin (2 * (M + 1)) := fun j =>
      if hj : j.val < M then castSub (win' ⟨j.val, hj⟩) else w₀
    let lose : Fin (M + 1) → Fin (2 * (M + 1)) := fun j =>
      if hj : j.val < M then castSub (lose' ⟨j.val, hj⟩) else l₀
    have htr_full : ForestTrace pol (fun u => ∃ i, u = rt i) F₀ grk₀ F₁ grk₁ (M + 1) [] 0 := by
      have hc := (hlink.trace.mono (R₂ := fun u => ∃ i, u = rt i) fun _ h =>
          h.elim (fun h => ⟨a₀, h⟩) (fun h => ⟨b₀, h⟩)).trans
        (htr'.mono (R₂ := fun u => ∃ i, u = rt i) fun _ ⟨i, hi⟩ => ⟨castSub i, hi⟩)
      rwa [Nat.add_comm 1 M] at hc
    have hnotR_w₀ : ¬ (∃ i : Fin (2 * M), rt w₀ = rt' i) :=
      fun ⟨i, hi⟩ => hsub_ne_w₀ i (hrt_inj hi.symm)
    have hw₀_par₁ : F₁.parent (rt w₀) = rt w₀ :=
      (htr'.parent_of_not_R_nil hnotR_w₀).trans hlink.win_root
    refine ⟨F₁, grk₁, win, lose, htr_full, fun j => ?_⟩
    by_cases hj : j.val < M
    · have hpj := hper' ⟨j.val, hj⟩
      have hwin_j : win j = castSub (win' ⟨j.val, hj⟩) := dite_eq_left hj
      have hlose_j : lose j = castSub (lose' ⟨j.val, hj⟩) := dite_eq_left hj
      refine ⟨?_, hwin_j.symm ▸ hpj.win_parent, hwin_j.symm ▸ hpj.win_grk,
        hwin_j.symm ▸ hpj.even_root, hwin_j.symm ▸ hpj.odd_root, fun hno₀ => ?_⟩
      · rw [hwin_j, hlose_j]
        exact hpj.win_lose_cases.imp
          (fun ⟨h1, h2⟩ => ⟨congrArg castSub h1, congrArg castSub h2⟩)
          (fun ⟨h1, h2⟩ => ⟨congrArg castSub h1, congrArg castSub h2⟩)
      · rw [hlose_j] at hno₀ ⊢
        have hm := update_no_enter hlink.parent_eq (fun h => hsub_ne_w₀ _ (hcol_inj h.symm)) hno₀
        simpa only [hlink.col_eq, rt', Function.comp_apply] using
          hpj.lose_no_enter (hlink.col_eq.symm ▸ hm)
    · have hjM : j.val = M := by omega
      have hwin_j : win j = w₀ := dite_eq_right hj
      have hlose_j : lose j = l₀ := dite_eq_right hj
      have ha_eq : (⟨2 * j.val, by omega⟩ : Fin (2 * (M + 1))) = a₀ :=
        Fin.ext (congrArg (2 * ·) hjM)
      have hb_eq : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (M + 1))) = b₀ :=
        Fin.ext (congrArg (fun x => 2 * x + 1) hjM)
      have hlift_rt : ∀ {x : Fin (2 * (M + 1))}, F_mid.parent^[V] (rt x) = rt w₀ →
          F₁.parent^[V] (rt x) = rt (win j) := fun hx => by
        rw [hwin_j, ← Function.iterate_fixed hw₀_par₁ V]
        exact htr'.same_root (hx.trans (Function.iterate_fixed hlink.win_root V).symm)
      refine ⟨hwin_j.symm ▸ hlose_j.symm ▸ hwl.imp
          (fun ⟨h1, h2⟩ => ⟨h1.trans ha_eq.symm, h2.trans hb_eq.symm⟩)
          (fun ⟨h1, h2⟩ => ⟨h1.trans hb_eq.symm, h2.trans ha_eq.symm⟩),
        hwin_j.symm ▸ hw₀_par₁,
        by rw [hwin_j, htr'.grk_of_not_R hnotR_w₀, hlink.grk_eq, Function.update_self, hgrk w₀],
        ha_eq.symm ▸ hlift_rt hlink.root_left, hb_eq.symm ▸ hlift_rt hlink.root_right,
        fun hno₀ => ?_⟩
      rw [hlose_j] at hno₀ ⊢
      refine htr'.no_enter id (F₀.col (rt l₀)) ?_
        (hlink.col_eq.symm ▸ update_no_enter hlink.parent_eq (fun h => hwl_ne (hcol_inj h)) hno₀)
      rintro _ ⟨i, rfl⟩ h
      exact hsub_ne_l₀ i (hcol_inj (hlink.col_eq ▸ h))

/-- Postcondition of an equal-rank pairing tournament on `2 ^ m` roots. -/
structure TournamentOutcome (pol : AdversaryPolicy K V) (m r₀ : ℕ)
    (F₀ F₁ : ColoredPointerForest K V) (grk₀ grk₁ : Fin V → ℕ)
    (rt : Fin (2 ^ m) → Fin V) (w : Fin (2 ^ m)) : Prop where
  /-- Link-only trace using `2 ^ m - 1` equal-rank links. -/
  trace : ForestTrace pol (fun u => ∃ i, u = rt i) F₀ grk₀ F₁ grk₁ (2 ^ m - 1) [] 0
  /-- The winning root `rt w` remains a root. -/
  win_parent : F₁.parent (rt w) = rt w
  /-- The winning root reaches ghost rank `r₀ + m`. -/
  win_grk : grk₁ (rt w) = r₀ + m
  /-- Every participant root `rt i` now reaches `rt w`. -/
  all_root : ∀ i : Fin (2 ^ m), F₁.parent^[V] (rt i) = rt w
  /-- For `m ≥ 1`, `2 ^ (m - 1)` distinct losing indices avoid `w` and preserve no-entry. -/
  exists_losers : 1 ≤ m →
    ∃ lose : Fin (2 ^ (m - 1)) → Fin (2 ^ m),
      Function.Injective lose ∧
      (∀ j, lose j ≠ w) ∧
      ∀ j,
        (∀ u : Fin V, F₀.col u ≠ F₀.col (rt (lose j)) →
          F₀.col (F₀.parent u) ≠ F₀.col (rt (lose j))) →
        ∀ u : Fin V, F₁.col u ≠ F₀.col (rt (lose j)) →
          F₁.col (F₁.parent u) ≠ F₀.col (rt (lose j))

/-- Pairing tournament on `2 ^ m` distinct-color roots of common ghost rank `r₀`. -/
theorem tournament (pol : AdversaryPolicy K V) :
    ∀ (m r₀ : ℕ) (F₀ : ColoredPointerForest K V) (grk₀ : Fin V → ℕ) (rt : Fin (2 ^ m) → Fin V),
      Function.Injective (F₀.col ∘ rt) →
      (∀ i, F₀.parent (rt i) = rt i) →
      (∀ i, grk₀ (rt i) = r₀) →
      ∃ (F₁ : ColoredPointerForest K V) (grk₁ : Fin V → ℕ) (w : Fin (2 ^ m)),
        TournamentOutcome pol m r₀ F₀ F₁ grk₀ grk₁ rt w
  | 0, r₀, F₀, grk₀, rt, _, hpar, hgrk =>
    ⟨F₀, grk₀, ⟨0, Nat.one_pos⟩, .refl F₀ grk₀, hpar ⟨0, Nat.one_pos⟩,
      by simp only [Nat.add_zero, hgrk],
      fun i => by
        have hi0 : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        rw [hi0]
        exact Function.iterate_fixed (hpar _) V,
      fun hm => absurd hm (by decide)⟩
  | m + 1, r₀, F₀, grk₀, rt, hcol_inj, hpar, hgrk => by
    -- Run one pairing round on the `2 * 2 ^ m` roots to halve them and record the losers.
    let castIn : Fin (2 * 2 ^ m) → Fin (2 ^ (m + 1)) := Fin.cast Nat.pow_succ'.symm
    obtain ⟨F_mid, grk_mid, win, lose, htr₁, hper₁⟩ :=
      pairRound pol (2 ^ m) F₀ grk₀ (rt ∘ castIn)
        (hcol_inj.comp (Fin.cast_injective _)) (fun i => hpar (castIn i))
        (fun i => hgrk (castIn i))
    have hwin_div : ∀ j : Fin (2 ^ m), (win j).val / 2 = j.val := fun j => by
      rcases (hper₁ j).win_lose_cases with ⟨hw, _⟩ | ⟨hw, _⟩ <;> simp only [hw] <;> omega
    have hlose_div : ∀ j : Fin (2 ^ m), (lose j).val / 2 = j.val := fun j => by
      rcases (hper₁ j).win_lose_cases with ⟨_, hl⟩ | ⟨_, hl⟩ <;> simp only [hl] <;> omega
    have hwin_inj : Function.Injective win := fun j₁ j₂ h =>
      Fin.ext (by rw [← hwin_div j₁, h, hwin_div j₂])
    have hlose_inj : Function.Injective lose := fun j₁ j₂ h =>
      Fin.ext (by rw [← hlose_div j₁, h, hlose_div j₂])
    have hwin_ne_lose : ∀ j₁ j₂ : Fin (2 ^ m), win j₁ ≠ lose j₂ := by
      intro j₁ j₂ h
      have hj : j₁ = j₂ := Fin.ext (by rw [← hwin_div j₁, h, hlose_div j₂])
      subst hj
      rcases (hper₁ j₁).win_lose_cases with ⟨hw, hl⟩ | ⟨hw, hl⟩ <;>
        simp only [hw, hl, Fin.ext_iff] at h <;> omega
    -- Recurse on the `2 ^ m` round-1 winners at rank `r₀ + 1`.
    obtain ⟨F₁, grk₁, w', htour₂⟩ :=
      tournament pol m (r₀ + 1) F_mid grk_mid (rt ∘ castIn ∘ win)
        (fun j₁ j₂ h => by
          simp only [Function.comp_apply, htr₁.col_eq] at h
          exact hwin_inj (Fin.cast_injective _ (hcol_inj h)))
        (fun j => (hper₁ j).win_parent) (fun j => (hper₁ j).win_grk)
    have hlinks : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
      have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [Nat.pow_succ']
      omega
    have htr_comb : ForestTrace pol (fun u => ∃ i, u = rt i) F₀ grk₀ F₁ grk₁
        (2 ^ (m + 1) - 1) [] 0 := by
      rw [← hlinks]
      exact (htr₁.mono fun _ ⟨i, hi⟩ => ⟨castIn i, hi⟩).trans
        (htour₂.trace.mono fun _ ⟨j, hj⟩ => ⟨castIn (win j), hj⟩)
    -- Assemble winner rank, root convergence, and preserved no-entry for round-1 losers.
    refine ⟨F₁, grk₁, castIn (win w'), htr_comb, htour₂.win_parent,
      by
        have hg : grk₁ (rt (castIn (win w'))) = r₀ + 1 + m := htour₂.win_grk
        omega,
      fun i => ?_, fun _ => ?_⟩
    · have hi_lt : i.val < 2 * 2 ^ m := Nat.pow_succ' ▸ i.isLt
      let j : Fin (2 ^ m) := ⟨i.val / 2, by omega⟩
      have hmod : i.val = 2 * (i.val / 2) ∨ i.val = 2 * (i.val / 2) + 1 := by omega
      have hmid_eq : F_mid.parent^[V] (rt i) = F_mid.parent^[V] (rt (castIn (win j))) := by
        have hpj : F_mid.parent (rt (castIn (win j))) = rt (castIn (win j)) := (hper₁ j).win_parent
        rw [Function.iterate_fixed hpj]
        rcases hmod with h0 | h1
        · have hi_eq : i = castIn ⟨2 * j.val, by omega⟩ := Fin.ext h0
          rw [hi_eq]
          exact (hper₁ j).even_root
        · have hi_eq : i = castIn ⟨2 * j.val + 1, by omega⟩ := Fin.ext h1
          rw [hi_eq]
          exact (hper₁ j).odd_root
      exact (htour₂.trace.same_root hmid_eq).trans (htour₂.all_root j)
    · refine ⟨castIn ∘ lose, (Fin.cast_injective _).comp hlose_inj,
        fun j h => hwin_ne_lose w' j (Fin.cast_injective _ h.symm), fun j hno₀ => ?_⟩
      exact htour₂.trace.no_enter id (F₀.col (rt (castIn (lose j))))
        (fun _ ⟨j₁, hj₁⟩ => by
          subst hj₁
          rw [htr₁.col_eq]
          exact fun h => hwin_ne_lose j₁ j (Fin.cast_injective _ (hcol_inj h)))
        ((hper₁ j).lose_no_enter hno₀)

end TracePrimitives

/-! ### Multi-token forest patching -/

section MultiTokenPatch

variable {N V : ℕ}

/-- Combine token parent pointers `p` with background non-token parent pointers `p₀`. -/
@[expose] def patchParent (tok : Fin N → Fin V) (p₀ p : Fin V → Fin V) (u : Fin V) : Fin V :=
  if ∃ c, u = tok c then p u else p₀ u

private theorem patchParent_acyclic (tok : Fin N → Fin V)
    (F₀ G : ColoredPointerForest N V)
    (hcl : ∀ u, (∃ c, u = tok c) → ∃ c, G.parent u = tok c) :
    ∀ u : Fin V,
      patchParent tok F₀.parent G.parent ((patchParent tok F₀.parent G.parent)^[V] u) =
        (patchParent tok F₀.parent G.parent)^[V] u := by
  refine acyclic_of_measure (patchParent tok F₀.parent G.parent)
    (fun u =>
      if ∃ c, u = tok c then (rootChain G V u).length else (rootChain F₀ V u).length + V + 2)
    fun u => ?_
  by_cases hu : ∃ c, u = tok c
  · have hpu : patchParent tok F₀.parent G.parent u = G.parent u := ite_eq_left hu
    rw [hpu]
    by_cases hfix : G.parent u = u
    · exact Or.inl hfix
    · refine Or.inr ?_
      simp only [hu, hcl u hu, ↓reduceIte]
      conv_rhs => rw [rootChain_eq_cons_of_ne G hfix]
      exact Nat.lt_succ_self _
  · have hpu : patchParent tok F₀.parent G.parent u = F₀.parent u := ite_eq_right hu
    rw [hpu]
    by_cases hfix : F₀.parent u = u
    · exact Or.inl hfix
    · refine Or.inr ?_
      by_cases hnext : ∃ c, F₀.parent u = tok c
      · simp only [hu, hnext, ↓reduceIte]
        have hle := rootChain_length_le G V (F₀.parent u)
        omega
      · simp only [hu, hnext, ↓reduceIte]
        conv_rhs => rw [rootChain_eq_cons_of_ne F₀ hfix]
        simp only [List.length_cons]
        omega

/-- Forest combining `G.parent` on token nodes with `F₀.parent` on non-token nodes. -/
@[expose] def patchForest (tok : Fin N → Fin V) (F₀ G : ColoredPointerForest N V)
    (hcl : ∀ u, (∃ c, u = tok c) → ∃ c, G.parent u = tok c) : ColoredPointerForest N V :=
  ⟨patchParent tok F₀.parent G.parent, G.col, by exact patchParent_acyclic tok F₀ G hcl⟩

private theorem patchForest_rootChain (tok : Fin N → Fin V)
    (F₀ G : ColoredPointerForest N V)
    (hcl : ∀ u, (∃ c, u = tok c) → ∃ c, G.parent u = tok c) :
    ∀ (f : ℕ) (v : Fin V), (∃ c, v = tok c) →
      rootChain (patchForest tok F₀ G hcl) f v = rootChain G f v
  | 0, _, _ => rfl
  | f + 1, v, hv => by
    have hp : (patchForest tok F₀ G hcl).parent v = G.parent v := ite_eq_left hv
    rw [rootChain, rootChain, hp]
    split
    · rfl
    · rw [patchForest_rootChain tok F₀ G hcl f (G.parent v) (hcl v hv)]

private theorem patchRewire_valid (pol : AdversaryPolicy N V) (tok : Fin N → Fin V)
    (F₀ G : ColoredPointerForest N V)
    (hcl : ∀ u, (∃ c, u = tok c) → ∃ c, G.parent u = tok c)
    {v : Fin V} (hv : ∃ c, v = tok c) :
    IsValidRewireParent G v
      (patchParent tok G.parent (pol.rewire (patchForest tok F₀ G hcl) v).parent) := by
  let PF := patchForest tok F₀ G hcl
  have hch : rootChain PF V v = rootChain G V v := patchForest_rootChain tok F₀ G hcl V v hv
  have hrt : PF.parent^[V] v = G.parent^[V] v := by
    rw [← rootChain_last_eq_iterate PF V v (PF.acyclic v),
      ← rootChain_last_eq_iterate G V v (G.acyclic v)]
    simp only [hch]
  have hmem_act : ∀ u ∈ rootChain G V v, ∃ c, u = tok c := fun u hu =>
    mem_rootChain_closed G hcl hv hu
  have hrt_act : ∃ c, G.parent^[V] v = tok c :=
    hmem_act _ (rootChain_last_eq_iterate G V v (G.acyclic v) ▸ List.getElem_mem _)
  have hrw := pol.valid_rewire PF v
  refine ⟨?_, fun u hu => ?_, fun i hi => ?_⟩
  · change patchParent tok G.parent (pol.rewire PF v).parent (G.parent^[V] v) = G.parent^[V] v
    rw [patchParent, ite_eq_left hrt_act, ← hrt]
    exact hrw.parent_root
  · by_cases hu_act : ∃ c, u = tok c
    · change patchParent tok G.parent (pol.rewire PF v).parent u = G.parent u
      rw [patchParent, ite_eq_left hu_act, hrw.parent_eq_of_notMem u (hch.symm ▸ hu)]
      exact ite_eq_left hu_act
    · exact ite_eq_right hu_act
  · obtain ⟨j, hj, hij, hpij⟩ := hrw.reparent_strict_ancestor i (hch.symm ▸ hi)
    refine ⟨j, hch ▸ hj, hij, ?_⟩
    change patchParent tok G.parent (pol.rewire PF v).parent _ = _
    rw [patchParent, ite_eq_left (hmem_act _ (List.getElem_mem _))]
    simpa only [hch] using hpij

/-- Policy wrapper simulating `pol` on patched multi-token forests while keeping non-token parent
pointers fixed at `F₀.parent`. -/
@[expose] def patchPolicy (pol : AdversaryPolicy N V) (tok : Fin N → Fin V)
    (F₀ : ColoredPointerForest N V) : AdversaryPolicy N V where
  firstWins p r₁ r₂ := pol.firstWins (patchParent tok F₀.parent p) r₁ r₂
  rewire G v :=
    if h : (∀ u, (∃ c, u = tok c) → ∃ c, G.parent u = tok c) ∧ (∃ c, v = tok c) then
      ⟨patchParent tok G.parent (pol.rewire (patchForest tok F₀ G h.1) v).parent, G.col,
        by exact (patchRewire_valid pol tok F₀ G h.1 h.2).acyclic⟩
    else G
  valid_rewire G v := by
    by_cases h : (∀ u, (∃ c, u = tok c) → ∃ c, G.parent u = tok c) ∧ (∃ c, v = tok c)
    · rw [dite_eq_left h]
      exact (patchRewire_valid pol tok F₀ G h.1 h.2).isValidPathRewire
    · rw [dite_eq_right h]
      exact IsValidPathRewire.refl G v

private theorem patchParent_update (tok : Fin N → Fin V) (p₀ p : Fin V → Fin V)
    {x y : Fin V} (hx : ∃ c, x = tok c) :
    patchParent tok p₀ (Function.update p x y) = Function.update (patchParent tok p₀ p) x y := by
  funext u
  by_cases hu : ∃ c, u = tok c
  · by_cases hux : u = x
    · subst hux
      simp only [patchParent, hu, ↓reduceIte, Function.update_self]
    · simp only [patchParent, hu, ↓reduceIte, Function.update_of_ne hux]
  · have hux : u ≠ x := fun h => hu (h ▸ hx)
    simp only [patchParent, hu, ↓reduceIte, Function.update_of_ne hux]

/-- Translate a token-only `ForestTrace` under `patchPolicy pol tok F₀` into an operational
`IsValidRankedForestExec pol` starting at `patchForest tok F₀ G₀ hcl`. -/
theorem ForestTrace.toExec_patch {pol : AdversaryPolicy N V}
    {tok : Fin N → Fin V} {F₀ G₀ G₁ : ColoredPointerForest N V}
    {grk₀ grk₁ : Fin V → ℕ} {nl : ℕ} {qs : List (Fin V)} {c : ℕ}
    (ht : ForestTrace (patchPolicy pol tok F₀) (fun u => ∃ c, u = tok c)
      G₀ grk₀ G₁ grk₁ nl qs c)
    (hcl : ∀ u, (∃ c, u = tok c) → ∃ c, G₀.parent u = tok c)
    (hqs : ∀ v ∈ qs, ∃ c, v = tok c) :
    ∃ F₁ : ColoredPointerForest N V,
      IsValidRankedForestExec pol (patchForest tok F₀ G₀ hcl) grk₀ F₁ grk₁ nl qs.length c := by
  induction ht with
  | refl G grk => exact ⟨patchForest tok F₀ G hcl, .refl _ grk⟩
  | @link G G_mid _ grk _ r₁ r₂ _ qsl _ hR₁ hR₂ hr₁ hr₂ hne hgrk hcol hpar _ ih =>
    -- Root updates happen solely on token nodes, commuting with `patchParent`.
    have hcl_mid : ∀ u, (∃ c, u = tok c) → ∃ c, G_mid.parent u = tok c :=
      linkStep_preserve hpar hR₁ hR₂ hcl
    obtain ⟨F₁, hex⟩ := ih hcl_mid hqs
    refine ⟨F₁, .link (F₁ := patchForest tok F₀ G_mid hcl_mid)
      ((ite_eq_left hR₁).trans hr₁) ((ite_eq_left hR₂).trans hr₂) hne hgrk hcol ?_ hex⟩
    have hpar' : G_mid.parent =
        if pol.firstWins (patchParent tok F₀.parent G.parent) r₁ r₂ then
          Function.update G.parent r₂ r₁
        else Function.update G.parent r₁ r₂ := hpar
    change patchParent tok F₀.parent G_mid.parent =
      if pol.firstWins (patchParent tok F₀.parent G.parent) r₁ r₂ then
        Function.update (patchParent tok F₀.parent G.parent) r₂ r₁
      else Function.update (patchParent tok F₀.parent G.parent) r₁ r₂
    rw [hpar']
    cases pol.firstWins (patchParent tok F₀.parent G.parent) r₁ r₂
    · exact patchParent_update tok F₀.parent G.parent hR₁
    · exact patchParent_update tok F₀.parent G.parent hR₂
  | @find G _ _ _ v _ qs' _ _ _ ih =>
    -- Query chains stay inside token nodes, so patched rewiring matches `pol.rewire` identically.
    have hv : ∃ c, v = tok c := hqs v List.mem_cons_self
    have hcl' : ∀ u, (∃ c, u = tok c) →
        ∃ c, ((patchPolicy pol tok F₀).rewire G v).parent u = tok c :=
      ((patchPolicy pol tok F₀).valid_rewire G v).preserve hcl hv
    obtain ⟨F₁, hex⟩ := ih hcl' fun w hw => hqs w (List.mem_cons_of_mem v hw)
    have hch := patchForest_rootChain tok F₀ G hcl V v hv
    have hpf_eq : patchForest tok F₀ ((patchPolicy pol tok F₀).rewire G v) hcl' =
        pol.rewire (patchForest tok F₀ G hcl) v := by
      have hrw := pol.valid_rewire (patchForest tok F₀ G hcl) v
      have hcond : (∀ u, (∃ c, u = tok c) → ∃ c, G.parent u = tok c) ∧ (∃ c, v = tok c) :=
        ⟨hcl, hv⟩
      apply ColoredPointerForest.ext
      · funext u
        change patchParent tok F₀.parent ((patchPolicy pol tok F₀).rewire G v).parent u = _
        by_cases hu : ∃ c, u = tok c
        · simp only [patchPolicy, dite_eq_left hcond, patchParent, hu, ↓reduceIte]
        · simp only [patchParent, hu, ↓reduceIte]
          have hnot : u ∉ rootChain (patchForest tok F₀ G hcl) V v := fun hm =>
            hu (mem_rootChain_closed G hcl hv (hch ▸ hm))
          rw [hrw.parent_eq_of_notMem u hnot]
          exact (ite_eq_right hu).symm
      · exact ((patchPolicy pol tok F₀).valid_rewire G v).col_eq.trans hrw.col_eq.symm
    rw [hpf_eq] at hex
    exact ⟨F₁, hch ▸ .find v hex⟩

end MultiTokenPatch

end Cslib.DataStructure.DisjointSet.LowerBound
