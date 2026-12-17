/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.SelectorResidual
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Cache cardinality for exhaustive selector branching

An adaptive branch rule may choose any unassigned selector at each partial state. If a finite
cache contains the initial key and the keys of both children of the chosen branch at every
cached unfinished state, it contains the key of every complete assignment. If equal keys on
residuals of complete assignments imply that the residuals match under
`SelectorResidual.OccurrenceRenames` (injective variable relabeling and arbitrary permutation of
flattened signed literal occurrences), these complete assignments give `2 ^ n` distinct keys.

## Main declarations

* `Cslib.Logic.PL.CNF.SelectorCache.Closed`: initial-key and two-outcome closure conditions.
* `Cslib.Logic.PL.CNF.SelectorCache.card_ge_two_pow`: exponential lower bound on cache
  cardinality under `SelectorResidual.OccurrenceRenames` on complete residuals.

Adapted from Ilakkuvaselvi Manoharan's
[`SatRenamingCache.exponentialRenamedKeys`](https://github.com/ilakkmanoharan/LemmaPilot-evidence/blob/a4b6be7d065ab797dac7c3460eab0f260081fbc7/research/pnp-resolution-replay/SatRenamingCache.lean#L552-L583),
matching its flattened signed-literal occurrence-renaming contract (`OccurrenceRenames`),
scoping key soundness to residuals of complete states, and counting a `Finset` of cache keys
directly.
-/

public section

namespace Cslib.Logic.PL.CNF.SelectorCache

open SelectorResidual (OccurrenceRenames State Vertex eq_of_occurrenceRenames residual)

/-- The cache contains the initial key and, at every cached unfinished selector state, the
keys of both Boolean outcomes for some unassigned selector. The choice can depend on the
state. -/
structure Closed {n : Nat} {Key : Type*} (key : CNF (Vertex n) → Key)
    (keys : Finset Key) : Prop where
  /-- The cache contains the key of the initial (all-unassigned) residual. -/
  root_mem : key (residual (fun _ => none)) ∈ keys
  /-- Every cached unfinished state has an unassigned selector whose two Boolean child
  residuals both have keys in the cache. -/
  children_mem : ∀ s : State n, key (residual s) ∈ keys → (∃ i, s i = none) →
    ∃ i, s i = none ∧ ∀ b : Bool, key (residual (Function.update s i (some b))) ∈ keys

private def unassigned {n : Nat} (s : State n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => s i = none)

private theorem unassigned_update {n : Nat} (s : State n) (i : Fin n) (b : Bool) :
    unassigned (Function.update s i (some b)) = (unassigned s).erase i := by
  ext j
  by_cases same : j = i <;> simp [unassigned, same]

private theorem complete_mem {n : Nat} {Key : Type*} {key : CNF (Vertex n) → Key}
    {keys : Finset Key} (cache : Closed key keys) (bits : Fin n → Bool) :
    key (residual (fun i => some (bits i))) ∈ keys := by
  classical
  have reach (remaining : Nat) : ∀ s : State n, (unassigned s).card = remaining →
      key (residual s) ∈ keys → (∀ i b, s i = some b → bits i = b) →
      key (residual (fun i => some (bits i))) ∈ keys := by
    induction remaining using Nat.strongRecOn with
    | ind remaining ih =>
      intro s count cached agrees
      by_cases unfinished : ∃ i, s i = none
      · obtain ⟨i, missing, children⟩ := cache.children_mem s cached unfinished
        have mem : i ∈ unassigned s := by simpa [unassigned] using missing
        have decreases : (unassigned (Function.update s i (some (bits i)))).card < remaining := by
          rw [unassigned_update, ← count]
          exact Finset.card_erase_lt_of_mem mem
        refine ih _ decreases _ rfl (children (bits i)) ?_
        intro j b value
        by_cases same : j = i
        · subst j
          simpa using value
        · exact agrees j b (by simpa [same] using value)
      · have complete : s = fun i => some (bits i) := by
          funext i
          cases value : s i with
          | none => exact (unfinished ⟨i, value⟩).elim
          | some b => rw [agrees i b value]
        exact complete ▸ cached
  exact reach _ _ rfl cache.root_mem (by simp)

/-- A cache closed under exhaustive selector branching has at least `2 ^ n` distinct keys
if equal keys on residuals of complete selector assignments imply that the residuals match
under `SelectorResidual.OccurrenceRenames` (injective variable relabeling and arbitrary
permutation of flattened signed literal occurrences). -/
theorem card_ge_two_pow {n : Nat} {Key : Type*} {key : CNF (Vertex n) → Key}
    {keys : Finset Key}
    (sound : ∀ a b : Fin n → Bool,
      key (residual (fun i => some (a i))) = key (residual (fun i => some (b i))) →
        OccurrenceRenames (residual (fun i => some (a i))) (residual (fun i => some (b i))))
    (cache : Closed key keys) : 2 ^ n ≤ keys.card := by
  let label : (Fin n → Bool) ↪ Key :=
    ⟨fun bits => key (residual (fun i => some (bits i))), by
      intro a b sameKey
      have sameState := eq_of_occurrenceRenames (sound a b sameKey)
      funext i
      exact Option.some.inj (congrFun sameState i)⟩
  have covered : Finset.univ.map label ⊆ keys := by
    intro k mem
    obtain ⟨bits, _, rfl⟩ := Finset.mem_map.mp mem
    exact complete_mem cache bits
  simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] using Finset.card_le_card covered

end Cslib.Logic.PL.CNF.SelectorCache
