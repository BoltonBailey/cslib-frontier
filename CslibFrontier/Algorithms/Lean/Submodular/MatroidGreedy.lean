/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Submodular.ApproxMatroidGreedy
public import CslibFrontier.Algorithms.Lean.Submodular.Greedy
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Greedy Submodular Maximization over Matroids and `p`-Systems

This module formalizes the greedy algorithm of Fisher, Nemhauser, and Wolsey for maximizing a
monotone submodular set function `f : Finset α → β` subject to a matroid constraint, or more
generally a `p`-system constraint ([FisherNemhauserWolsey1978];
[CalinescuChekuriPalVondrak2011], Appendix B). Starting from `S = ∅`, each round inserts a
feasible element `c ∉ S` with `indep (insert c S)` maximizing `f (insert c S)`, and the algorithm
stops when no feasible element remains.

It instantiates the general selector-driven framework in
`CslibFrontier.Algorithms.Lean.Submodular.ApproxMatroidGreedy` with exact `scanCandidates`
selection (`α = 1`).

## Main definitions

* `Cslib.Algorithms.Lean.Submodular.submodularMatroidGreedyM`,
  `Cslib.Algorithms.Lean.Submodular.submodularMatroidGreedy`: the monadic and pure greedy
  algorithms.
* `Cslib.Algorithms.Lean.Submodular.submodularMatroidGreedyChain`: the chain `S₀ = ∅ ⊆ S₁ ⊆ ⋯` of
  greedy prefixes, which stabilizes once no feasible element remains.

## Main results

* `submodularMatroidGreedy_subset_toFinset`, `indep_submodularMatroidGreedy`,
  `not_indep_insert_submodularMatroidGreedy`: the output is a maximal independent subset of the
  ground list.
* `add_nsmul_le_succ_nsmul_submodularMatroidGreedy`: for a monotone submodular `f`, a `p`-system
  `indep` and any independent `O ⊆ xs.toFinset`, `f O + p • f ∅ ≤ (p + 1) • f G`
  ([FisherNemhauserWolsey1978]; [CalinescuChekuriPalVondrak2011], Appendix B).
* `div_succ_le_submodularMatroidGreedy`: `f O / (p + 1) ≤ f G` over ordered fields when
  `0 ≤ f ∅`.
* `div_add_mul_le_submodularMatroidGreedy_of_approxOracle`: `(α / (p + α)) * f O ≤ f G` when
  `submodularMatroidGreedy` is run on a surrogate value oracle whose marginal gains approximate
  those of `f` within `[α, 1]`.
* `add_le_two_nsmul_submodularMatroidGreedy_of_matroid`,
  `half_le_submodularMatroidGreedy_of_matroid`: the `1/2` bound for a Mathlib `Matroid`.
* `div_card_succ_le_submodularMatroidGreedy_of_iInter_matroid`: the `1/(k+1)` bound for the
  intersection of `k ≥ 1` matroids.
* `sum_le_nsmul_sum_submodularMatroidGreedy`, `sum_le_sum_submodularMatroidGreedy_of_matroid`: for
  nonnegative modular objectives, `∑ O w ≤ p • ∑ G w` ([Jenkyns1976]); for `p = 1` (matroids) the
  greedy output is optimal.
* `exists_tight_submodularMatroidGreedy`: the `1/2` bound is attained exactly.

## References

* [FisherNemhauserWolsey1978] Marshall L. Fisher, George L. Nemhauser, and Laurence A. Wolsey,
  *An Analysis of Approximations for Maximizing Submodular Set Functions—II*, 1978. Attributed via
  [CalinescuChekuriPalVondrak2011], Section 1 and Appendix B; not inspected (paywalled).
* [CalinescuChekuriPalVondrak2011] Gruia Calinescu, Chandra Chekuri, Martin Pál, and Jan Vondrák,
  *Maximizing a Monotone Submodular Function Subject to a Matroid Constraint*, 2011.
* [Jenkyns1976] Thomas A. Jenkyns, *The Efficacy of the "Greedy" Algorithm*, 1976.
-/

public section

open Cslib (IsMonadHom)
open Cslib.Algorithms.Lean.Matroid (IsPSystem isPSystem_matroid isPSystem_iInter_matroid)

namespace Cslib.Algorithms.Lean.Submodular

/-! ## Monadic and pure greedy algorithm -/

section Algorithm

/-- One pure greedy round over the deduplicated ground list `u`: returns `some (insert c S)` for the
feasible candidate `c` maximizing `f (insert c S)` (ties broken toward earlier elements of `u`), or
`none` when no candidate is feasible. -/
@[expose] def submodularMatroidGreedyStep {α : Type*} {β : Type*} [DecidableEq α] [LinearOrder β]
    (f : Finset α → β) (indep : Finset α → Bool) (u : List α) (S : Finset α) :
    Option (Finset α) :=
  approxMatroidGreedyStep (fun S c₀ cs => (scanCandidates f S c₀ (f (insert c₀ S)) cs).1)
    indep u S

/-- Pure greedy loop with fuel `k`, stopping at the first round without a feasible candidate. -/
@[expose] def submodularMatroidGreedyLoop {α : Type*} {β : Type*} [DecidableEq α] [LinearOrder β]
    (f : Finset α → β) (indep : Finset α → Bool) (u : List α) : ℕ → Finset α → Finset α :=
  approxMatroidGreedyLoop (fun S c₀ cs => (scanCandidates f S c₀ (f (insert c₀ S)) cs).1) indep u

/-- Pure Fisher–Nemhauser–Wolsey greedy algorithm for maximizing `f` over the independent subsets
of the ground list `xs`. -/
@[expose] def submodularMatroidGreedy {α : Type*} {β : Type*} [DecidableEq α] [LinearOrder β]
    (f : Finset α → β) (indep : Finset α → Bool) (xs : List α) : Finset α :=
  approxMatroidGreedy (fun S c₀ cs => (scanCandidates f S c₀ (f (insert c₀ S)) cs).1) indep xs

/-- One monadic greedy round: one `indepM` call per element `c ∉ S` of `u`, then one `evalSet` call
per feasible candidate. -/
@[expose] def submodularMatroidGreedyStepM {α : Type} {β : Type} {m : Type → Type*} [Monad m]
    [DecidableEq α] [LinearOrder β]
    (evalSet : Finset α → m β) (indepM : Finset α → m Bool) (u : List α) (S : Finset α) :
    m (Option (Finset α)) :=
  approxMatroidGreedyStepM (fun S c₀ cs => do
    let v₀ ← evalSet (insert c₀ S)
    let p ← scanCandidatesM evalSet S c₀ v₀ cs
    return p.1) indepM u S

/-- Monadic greedy loop with fuel `k`, stopping at the first round without a feasible candidate. -/
@[expose] def submodularMatroidGreedyLoopM {α : Type} {β : Type} {m : Type → Type*} [Monad m]
    [DecidableEq α] [LinearOrder β]
    (evalSet : Finset α → m β) (indepM : Finset α → m Bool) (u : List α) :
    ℕ → Finset α → m (Finset α) :=
  approxMatroidGreedyLoopM (fun S c₀ cs => do
    let v₀ ← evalSet (insert c₀ S)
    let p ← scanCandidatesM evalSet S c₀ v₀ cs
    return p.1) indepM u

/-- Monadic Fisher–Nemhauser–Wolsey greedy algorithm with value-oracle callback `evalSet` and
independence-oracle callback `indepM`. -/
@[expose] def submodularMatroidGreedyM {α : Type} {β : Type} {m : Type → Type*} [Monad m]
    [DecidableEq α] [LinearOrder β]
    (evalSet : Finset α → m β) (indepM : Finset α → m Bool) (xs : List α) : m (Finset α) :=
  approxMatroidGreedyM (fun S c₀ cs => do
    let v₀ ← evalSet (insert c₀ S)
    let p ← scanCandidatesM evalSet S c₀ v₀ cs
    return p.1) indepM xs

/-! ### Monad homomorphism and `pure`/`Id.run` bridges -/

section Bridges

variable {α : Type} {β : Type} [DecidableEq α] [LinearOrder β]
  {m : Type → Type*} {n : Type → Type*} [Monad m] [Monad n]

private theorem chooseExactM_pure [LawfulMonad m] (f : Finset α → β) :
    (fun (S : Finset α) (c₀ : α) (cs : List α) => do
      let v₀ ← (pure (f (insert c₀ S)) : m β)
      let p ← scanCandidatesM (fun T => (pure (f T) : m β)) S c₀ v₀ cs
      return p.1) =
    (fun S c₀ cs => (pure (scanCandidates f S c₀ (f (insert c₀ S)) cs).1 : m α)) := by
  funext S c₀ cs
  simp [scanCandidatesM_pure]

@[simp] theorem submodularMatroidGreedyStepM_pure [LawfulMonad m]
    (f : Finset α → β) (indep : Finset α → Bool) (u : List α) (S : Finset α) :
    submodularMatroidGreedyStepM (fun T => (pure (f T) : m β)) (fun T => pure (indep T)) u S =
      pure (submodularMatroidGreedyStep f indep u S) := by
  unfold submodularMatroidGreedyStepM submodularMatroidGreedyStep
  rw [chooseExactM_pure]
  exact approxMatroidGreedyStepM_pure _ indep u S

@[simp] theorem submodularMatroidGreedyLoopM_pure [LawfulMonad m]
    (f : Finset α → β) (indep : Finset α → Bool) (u : List α) (k : ℕ) (S : Finset α) :
    submodularMatroidGreedyLoopM (fun T => (pure (f T) : m β)) (fun T => pure (indep T)) u k S =
      pure (submodularMatroidGreedyLoop f indep u k S) := by
  unfold submodularMatroidGreedyLoopM submodularMatroidGreedyLoop
  rw [chooseExactM_pure]
  exact approxMatroidGreedyLoopM_pure _ indep u k S

@[simp] theorem submodularMatroidGreedyM_pure [LawfulMonad m]
    (f : Finset α → β) (indep : Finset α → Bool) (xs : List α) :
    submodularMatroidGreedyM (fun T => (pure (f T) : m β)) (fun T => pure (indep T)) xs =
      pure (submodularMatroidGreedy f indep xs) :=
  submodularMatroidGreedyLoopM_pure f indep xs.eraseDups _ ∅

@[simp] theorem idRun_submodularMatroidGreedyM
    (evalSet : Finset α → Id β) (indepM : Finset α → Id Bool) (xs : List α) :
    Id.run (submodularMatroidGreedyM evalSet indepM xs) =
      submodularMatroidGreedy (fun T => Id.run (evalSet T)) (fun T => Id.run (indepM T)) xs :=
  submodularMatroidGreedyM_pure (m := Id) (fun T => Id.run (evalSet T))
    (fun T => Id.run (indepM T)) xs

private theorem map_chooseExactM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) :
    (fun (S : Finset α) (c₀ : α) (cs : List α) =>
      φ (do let v₀ ← evalSet (insert c₀ S)
            let p ← scanCandidatesM evalSet S c₀ v₀ cs
            return p.1)) =
    (fun S c₀ cs => do
      let v₀ ← φ (evalSet (insert c₀ S))
      let p ← scanCandidatesM (fun T => φ (evalSet T)) S c₀ v₀ cs
      return p.1) := by
  funext S c₀ cs
  simp only [hφ.map_bind, hφ.map_scanCandidatesM, hφ.map_pure]

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_submodularMatroidGreedyStepM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (indepM : Finset α → m Bool) (u : List α) (S : Finset α) :
    φ (submodularMatroidGreedyStepM evalSet indepM u S) =
      submodularMatroidGreedyStepM (fun T => φ (evalSet T)) (fun T => φ (indepM T)) u S := by
  unfold submodularMatroidGreedyStepM
  rw [hφ.map_approxMatroidGreedyStepM, map_chooseExactM hφ]

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_submodularMatroidGreedyLoopM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (indepM : Finset α → m Bool) (u : List α) (k : ℕ) (S : Finset α) :
    φ (submodularMatroidGreedyLoopM evalSet indepM u k S) =
      submodularMatroidGreedyLoopM (fun T => φ (evalSet T)) (fun T => φ (indepM T)) u k S := by
  unfold submodularMatroidGreedyLoopM
  rw [hφ.map_approxMatroidGreedyLoopM, map_chooseExactM hφ]

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_submodularMatroidGreedyM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (indepM : Finset α → m Bool) (xs : List α) :
    φ (submodularMatroidGreedyM evalSet indepM xs) =
      submodularMatroidGreedyM (fun T => φ (evalSet T)) (fun T => φ (indepM T)) xs :=
  hφ.map_submodularMatroidGreedyLoopM evalSet indepM xs.eraseDups _ ∅

end Bridges

end Algorithm

/-! ## The greedy chain, feasibility, and maximality -/

section Chain

variable {α : Type*} {β : Type*} [DecidableEq α] [LinearOrder β]

private theorem exactSelector_mem (f : Finset α → β) (S : Finset α) (c₀ : α) (cs : List α) :
    (scanCandidates f S c₀ (f (insert c₀ S)) cs).1 ∈ c₀ :: cs :=
  scanCandidates_fst_mem f S c₀ (f (insert c₀ S)) cs

/-- The chain `S₀ = ∅ ⊆ S₁ ⊆ ⋯` of greedy prefixes over the ground list `u`: `S (t + 1)` is the next
greedy prefix, or `S t` once no feasible candidate remains. -/
@[expose] def submodularMatroidGreedyChain (f : Finset α → β) (indep : Finset α → Bool)
    (u : List α) : ℕ → Finset α :=
  approxMatroidGreedyChain (fun S c₀ cs => (scanCandidates f S c₀ (f (insert c₀ S)) cs).1) indep u

/-- A successful greedy round inserts a feasible candidate `c` maximizing `f (insert c S)` over all
feasible candidates. -/
theorem exists_of_submodularMatroidGreedyStep_eq_some {f : Finset α → β} {indep : Finset α → Bool}
    {u : List α} {S S' : Finset α} (h : submodularMatroidGreedyStep f indep u S = some S') :
    ∃ c ∈ feasibleCandidates indep u S, S' = insert c S ∧
      ∀ x ∈ feasibleCandidates indep u S, f (insert x S) ≤ f S' := by
  unfold submodularMatroidGreedyStep approxMatroidGreedyStep at h
  rcases hc : feasibleCandidates indep u S with _ | ⟨c₀, cs⟩
  · simp only [hc, reduceCtorEq] at h
  · simp only [hc, Option.some.injEq] at h
    subst h
    refine ⟨_, scanCandidates_fst_mem f S c₀ _ cs, rfl, fun x hx => ?_⟩
    rw [← scanCandidates_snd_eq f S rfl cs]
    exact (List.mem_cons.mp hx).elim (fun e => e ▸ le_scanCandidates_snd f S x _ cs)
      (forall_le_scanCandidates_snd f S c₀ _ cs x)

theorem submodularMatroidGreedyStep_eq_none_iff {f : Finset α → β} {indep : Finset α → Bool}
    {u : List α} {S : Finset α} :
    submodularMatroidGreedyStep f indep u S = none ↔ feasibleCandidates indep u S = [] :=
  approxMatroidGreedyStep_eq_none_iff

@[simp] theorem submodularMatroidGreedyChain_zero (f : Finset α → β) (indep : Finset α → Bool)
    (u : List α) : submodularMatroidGreedyChain f indep u 0 = ∅ := rfl

theorem submodularMatroidGreedyChain_succ (f : Finset α → β) (indep : Finset α → Bool)
    (u : List α) (t : ℕ) :
    submodularMatroidGreedyChain f indep u (t + 1) =
      (submodularMatroidGreedyStep f indep u (submodularMatroidGreedyChain f indep u t)).getD
        (submodularMatroidGreedyChain f indep u t) := rfl

theorem submodularMatroidGreedyChain_add_of_step_eq_none {f : Finset α → β}
    {indep : Finset α → Bool} {u : List α} {t : ℕ}
    (h : submodularMatroidGreedyStep f indep u (submodularMatroidGreedyChain f indep u t) = none)
    (k : ℕ) :
    submodularMatroidGreedyChain f indep u (t + k) = submodularMatroidGreedyChain f indep u t :=
  approxMatroidGreedyChain_add_of_step_eq_none h k

/-- The greedy output is the prefix `S n` of the greedy chain, `n = xs.eraseDups.length`. -/
theorem submodularMatroidGreedy_eq_chain (f : Finset α → β) (indep : Finset α → Bool)
    (xs : List α) :
    submodularMatroidGreedy f indep xs =
      submodularMatroidGreedyChain f indep xs.eraseDups xs.eraseDups.length :=
  approxMatroidGreedy_eq_chain _ indep xs

/-- The greedy loop only adds elements. -/
theorem subset_submodularMatroidGreedyLoop (f : Finset α → β) (indep : Finset α → Bool)
    (u : List α) (k : ℕ) (S : Finset α) : S ⊆ submodularMatroidGreedyLoop f indep u k S :=
  subset_approxMatroidGreedyLoop (exactSelector_mem f) indep u k S

theorem submodularMatroidGreedyChain_subset_succ (f : Finset α → β) (indep : Finset α → Bool)
    (u : List α) (t : ℕ) :
    submodularMatroidGreedyChain f indep u t ⊆ submodularMatroidGreedyChain f indep u (t + 1) :=
  approxMatroidGreedyChain_subset_succ (exactSelector_mem f) indep u t

theorem monotone_submodularMatroidGreedyChain (f : Finset α → β) (indep : Finset α → Bool)
    (u : List α) : Monotone (submodularMatroidGreedyChain f indep u) :=
  monotone_approxMatroidGreedyChain (exactSelector_mem f) indep u

theorem submodularMatroidGreedyChain_subset_toFinset (f : Finset α → β)
    (indep : Finset α → Bool) (u : List α) (t : ℕ) :
    submodularMatroidGreedyChain f indep u t ⊆ u.toFinset :=
  approxMatroidGreedyChain_subset_toFinset (exactSelector_mem f) indep u t

theorem indep_submodularMatroidGreedyChain {f : Finset α → β} {indep : Finset α → Bool}
    (h0 : indep ∅ = true) (u : List α) (t : ℕ) :
    indep (submodularMatroidGreedyChain f indep u t) = true :=
  indep_approxMatroidGreedyChain (exactSelector_mem f) h0 u t

theorem card_submodularMatroidGreedyChain_le (f : Finset α → β) (indep : Finset α → Bool)
    (u : List α) (t : ℕ) : (submodularMatroidGreedyChain f indep u t).card ≤ t :=
  card_approxMatroidGreedyChain_le (exactSelector_mem f) indep u t

theorem feasibleCandidates_submodularMatroidGreedyChain_card_eq_nil (f : Finset α → β)
    (indep : Finset α → Bool) (u : List α) :
    feasibleCandidates indep u (submodularMatroidGreedyChain f indep u u.toFinset.card) = [] :=
  feasibleCandidates_approxMatroidGreedyChain_card_eq_nil (exactSelector_mem f) indep u

/-- The greedy output is a subset of the ground list. -/
theorem submodularMatroidGreedy_subset_toFinset (f : Finset α → β) (indep : Finset α → Bool)
    (xs : List α) : submodularMatroidGreedy f indep xs ⊆ xs.toFinset :=
  approxMatroidGreedy_subset_toFinset (exactSelector_mem f) indep xs

/-- The greedy output is independent whenever `∅` is. -/
theorem indep_submodularMatroidGreedy {f : Finset α → β} {indep : Finset α → Bool}
    (h0 : indep ∅ = true) (xs : List α) : indep (submodularMatroidGreedy f indep xs) = true :=
  indep_approxMatroidGreedy (exactSelector_mem f) h0 xs

/-- The greedy output is maximal: no element of the ground list can be added to it while
preserving independence. -/
theorem not_indep_insert_submodularMatroidGreedy (f : Finset α → β) (indep : Finset α → Bool)
    {xs : List α} {x : α} (hx : x ∈ xs) (hxG : x ∉ submodularMatroidGreedy f indep xs) :
    indep (insert x (submodularMatroidGreedy f indep xs)) = false :=
  not_indep_insert_approxMatroidGreedy (exactSelector_mem f) indep hx hxG

/-- Under an independence test implementing `M : Matroid α`, the greedy output is a basis of the
ground list, `M.IsBasis' G {x | x ∈ xs}`. -/
theorem submodularMatroidGreedy_isBasis' {M : Matroid α} {indep : Finset α → Bool}
    (hM : ∀ S : Finset α, indep S = true ↔ M.Indep (S : Set α)) (f : Finset α → β)
    (xs : List α) :
    M.IsBasis' ((submodularMatroidGreedy f indep xs : Finset α) : Set α) {x | x ∈ xs} :=
  approxMatroidGreedy_isBasis' (exactSelector_mem f) hM xs

end Chain

/-! ## Approximation guarantees -/

section Approximation

variable {α : Type*} {β : Type*} [DecidableEq α]
  [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]

omit [AddCommGroup β] [IsOrderedAddMonoid β] in
/-- A feasible element `o ∉ S t` of `u` cannot gain more over `S t` than the greedy round did. -/
theorem le_submodularMatroidGreedyChain_succ {f : Finset α → β} {indep : Finset α → Bool}
    {u : List α} {t : ℕ} {o : α} (hou : o ∈ u) (hoS : o ∉ submodularMatroidGreedyChain f indep u t)
    (hind : indep (insert o (submodularMatroidGreedyChain f indep u t)) = true) :
    f (insert o (submodularMatroidGreedyChain f indep u t)) ≤
      f (submodularMatroidGreedyChain f indep u (t + 1)) := by
  have hfeas : o ∈ feasibleCandidates indep u (submodularMatroidGreedyChain f indep u t) :=
    mem_feasibleCandidates.mpr ⟨hou, hoS, hind⟩
  rcases h : submodularMatroidGreedyStep f indep u (submodularMatroidGreedyChain f indep u t)
    with _ | S'
  · simp [submodularMatroidGreedyStep_eq_none_iff.mp h] at hfeas
  · obtain ⟨_, -, -, hmax⟩ := exists_of_submodularMatroidGreedyStep_eq_some h
    simpa only [submodularMatroidGreedyChain_succ, h, Option.getD_some] using hmax o hfeas

/-- **Chain-level charging** ([CalinescuChekuriPalVondrak2011], Appendix B). Let `indep` be a
`p`-system, `O ⊆ u.toFinset` independent, and `f` monotone. If each `o ∈ O` costs at most the gain
`f S (t + 1) - f S t` of every greedy round `t < n` in which `o` is still feasible, then
`∑ O c ≤ p • (f S n - f ∅)`, where `n = u.toFinset.card`. -/
theorem sum_le_nsmul_sub_of_submodularMatroidGreedyChain {f : Finset α → β}
    {indep : Finset α → Bool} {p : ℕ} (hmono : Monotone f)
    (hsys : IsPSystem (fun S => indep S = true) p) {u : List α} {O : Finset α}
    (hO : indep O = true) (hOu : O ⊆ u.toFinset) {c : α → β}
    (hc : ∀ o ∈ O, ∀ t < u.toFinset.card, o ∉ submodularMatroidGreedyChain f indep u t →
      indep (insert o (submodularMatroidGreedyChain f indep u t)) = true →
      c o ≤ f (submodularMatroidGreedyChain f indep u (t + 1)) -
        f (submodularMatroidGreedyChain f indep u t)) :
    ∑ o ∈ O, c o ≤
      p • (f (submodularMatroidGreedyChain f indep u u.toFinset.card) - f ∅) :=
  sum_le_nsmul_sub_of_approxMatroidGreedyChain (exactSelector_mem f) hmono hsys hO hOu hc

/-- **Fisher–Nemhauser–Wolsey greedy bound** ([FisherNemhauserWolsey1978];
[CalinescuChekuriPalVondrak2011], Appendix B). For a monotone submodular `f`, a `p`-system
`indep` and every independent `O ⊆ xs.toFinset`, the greedy output `G` satisfies
`f O + p • f ∅ ≤ (p + 1) • f G`, i.e. `f O - f ∅ ≤ (p + 1) • (f G - f ∅)`. -/
theorem add_nsmul_le_succ_nsmul_submodularMatroidGreedy {f : Finset α → β}
    (hf : IsSubmodular f) (hmono : Monotone f) {indep : Finset α → Bool} {p : ℕ}
    (hsys : IsPSystem (fun S => indep S = true) p) {xs : List α} {O : Finset α}
    (hO : indep O = true) (hOxs : O ⊆ xs.toFinset) :
    f O + p • f ∅ ≤ (p + 1) • f (submodularMatroidGreedy f indep xs) := by
  set u := xs.eraseDups
  rw [submodularMatroidGreedy_eq_chain, List.length_eraseDups, ← List.toFinset_eraseDups]
  set G := submodularMatroidGreedyChain f indep u u.toFinset.card
  have hOu : O \ G ⊆ u.toFinset := by
    simpa only [u, List.toFinset_eraseDups] using Finset.sdiff_subset.trans hOxs
  have hmain : f O - f G ≤ p • (f G - f ∅) :=
    (hf.sub_le_sum_marginalGain_of_monotone hmono G O).trans
      (sum_le_nsmul_sub_of_submodularMatroidGreedyChain hmono hsys
        (hsys.indep_of_subset hO Finset.sdiff_subset) hOu fun o ho t ht hoS hind =>
        calc marginalGain f G o
            ≤ marginalGain f (submodularMatroidGreedyChain f indep u t) o :=
              hf.marginalGain_le_of_monotone hmono o
                (monotone_submodularMatroidGreedyChain f indep u ht.le)
          _ ≤ _ := sub_le_sub_right (le_submodularMatroidGreedyChain_succ
              (List.mem_toFinset.mp (hOu ho)) hoS hind) _)
  rw [nsmul_sub, sub_le_iff_le_add] at hmain
  calc f O + p • f ∅ ≤ p • f G - p • f ∅ + f G + p • f ∅ := add_le_add_left hmain _
    _ = (p + 1) • f G := by rw [succ_nsmul]; abel

end Approximation

/-! ## Corollaries: ordered fields, approximate value oracles, matroids, modular objectives -/

section Corollaries

variable {α : Type*} [DecidableEq α]

/-- Ordered-field form of the greedy bound: `f O / (p + 1) ≤ f G` when `0 ≤ f ∅`. -/
theorem div_succ_le_submodularMatroidGreedy {β : Type*} [Field β] [LinearOrder β]
    [IsStrictOrderedRing β] {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {indep : Finset α → Bool} {p : ℕ}
    (hsys : IsPSystem (fun S => indep S = true) p) {xs : List α} {O : Finset α}
    (hO : indep O = true) (hOxs : O ⊆ xs.toFinset) :
    f O / (p + 1) ≤ f (submodularMatroidGreedy f indep xs) := by
  have h := add_nsmul_le_succ_nsmul_submodularMatroidGreedy hf hmono hsys hO hOxs
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  push_cast at h
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := β) p) hf0]

/-- **`α / (p + α)` guarantee for `submodularMatroidGreedy` run on an approximate value oracle**:
if the oracle `fApprox` has marginal gains within `[r, 1]` of `f`'s marginal gains on feasible
insertions, then `(r / ((p : β) + r)) * f O ≤ f (submodularMatroidGreedy fApprox indep xs)`. -/
theorem div_add_mul_le_submodularMatroidGreedy_of_approxOracle {β : Type*} [Field β] [LinearOrder β]
    [IsStrictOrderedRing β] {f fApprox : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {indep : Finset α → Bool} {p : ℕ}
    (hsys : IsPSystem (fun S => indep S = true) p) {r : β} (hr : 0 < r)
    (hlo : ∀ S c, indep S = true → c ∉ S → indep (insert c S) = true →
      r * marginalGain f S c ≤ marginalGain fApprox S c)
    (hhi : ∀ S c, indep S = true → c ∉ S → indep (insert c S) = true →
      marginalGain fApprox S c ≤ marginalGain f S c)
    {xs : List α} {O : Finset α} (hO : indep O = true) (hOxs : O ⊆ xs.toFinset) :
    (r / ((p : β) + r)) * f O ≤ f (submodularMatroidGreedy fApprox indep xs) := by
  refine div_add_mul_le_approxMatroidGreedy hf hmono hf0 hsys
    (exactSelector_mem fApprox) hr ?_ hO hOxs
  intro S c₀ cs hS hfeas x hx
  have hcmem := exactSelector_mem fApprox S c₀ cs
  have hmax : fApprox (insert x S) ≤
      fApprox (insert (scanCandidates fApprox S c₀ (fApprox (insert c₀ S)) cs).1 S) := by
    rw [← scanCandidates_snd_eq fApprox S rfl cs]
    exact (List.mem_cons.mp hx).elim (fun e => e ▸ le_scanCandidates_snd fApprox S x _ cs)
      (forall_le_scanCandidates_snd fApprox S c₀ _ cs x)
  have hmg : marginalGain fApprox S x ≤
      marginalGain fApprox S (scanCandidates fApprox S c₀ (fApprox (insert c₀ S)) cs).1 :=
    sub_le_sub_right hmax (fApprox S)
  exact (hlo S x hS (hfeas x hx).1 (hfeas x hx).2).trans
    (hmg.trans (hhi S _ hS (hfeas _ hcmem).1 (hfeas _ hcmem).2))

omit [DecidableEq α] in
private theorem isPSystem_of_matroid {M : Matroid α} {indep : Finset α → Bool}
    (hM : ∀ S : Finset α, indep S = true ↔ M.Indep (S : Set α)) :
    IsPSystem (fun S => indep S = true) 1 :=
  (isPSystem_matroid M).of_iff hM

omit [DecidableEq α] in
private theorem isPSystem_of_iInter_matroid {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : ι → Matroid α} {indep : Finset α → Bool}
    (hM : ∀ S : Finset α, indep S = true ↔ ∀ i, (M i).Indep (S : Set α)) :
    IsPSystem (fun S => indep S = true) (Fintype.card ι) :=
  (isPSystem_iInter_matroid M).of_iff hM

/-- **`1/2`-approximation over a matroid** ([FisherNemhauserWolsey1978];
[CalinescuChekuriPalVondrak2011], Section 1, the case `p = 1`): under an independence test
implementing `M : Matroid α`, `f O + f ∅ ≤ 2 • f G` for every independent `O ⊆ xs.toFinset`. -/
theorem add_le_two_nsmul_submodularMatroidGreedy_of_matroid {β : Type*} [AddCommGroup β]
    [LinearOrder β] [IsOrderedAddMonoid β] {f : Finset α → β} (hf : IsSubmodular f)
    (hmono : Monotone f) {M : Matroid α} {indep : Finset α → Bool}
    (hM : ∀ S : Finset α, indep S = true ↔ M.Indep (S : Set α)) {xs : List α} {O : Finset α}
    (hO : M.Indep (O : Set α)) (hOxs : O ⊆ xs.toFinset) :
    f O + f ∅ ≤ 2 • f (submodularMatroidGreedy f indep xs) := by
  simpa using add_nsmul_le_succ_nsmul_submodularMatroidGreedy hf hmono
    (isPSystem_of_matroid hM) ((hM O).mpr hO) hOxs

/-- **`1/2`-approximation over a matroid**, ordered-field form: `f O / 2 ≤ f G` when
`0 ≤ f ∅`. -/
theorem half_le_submodularMatroidGreedy_of_matroid {β : Type*} [Field β] [LinearOrder β]
    [IsStrictOrderedRing β] {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {M : Matroid α} {indep : Finset α → Bool}
    (hM : ∀ S : Finset α, indep S = true ↔ M.Indep (S : Set α)) {xs : List α} {O : Finset α}
    (hO : M.Indep (O : Set α)) (hOxs : O ⊆ xs.toFinset) :
    f O / 2 ≤ f (submodularMatroidGreedy f indep xs) := by
  simpa [one_add_one_eq_two] using div_succ_le_submodularMatroidGreedy hf hmono hf0
    (isPSystem_of_matroid hM) ((hM O).mpr hO) hOxs

/-- **`1/(k+1)`-approximation over an intersection of `k ≥ 1` matroids**
([FisherNemhauserWolsey1978]; [CalinescuChekuriPalVondrak2011], Section 1), ordered-group form:
`f O + k • f ∅ ≤ (k + 1) • f G` with `k = Fintype.card ι`. -/
theorem add_card_nsmul_le_submodularMatroidGreedy_of_iInter_matroid {β : Type*}
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β] {f : Finset α → β}
    (hf : IsSubmodular f) (hmono : Monotone f) {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : ι → Matroid α} {indep : Finset α → Bool}
    (hM : ∀ S : Finset α, indep S = true ↔ ∀ i, (M i).Indep (S : Set α)) {xs : List α}
    {O : Finset α} (hO : ∀ i, (M i).Indep (O : Set α)) (hOxs : O ⊆ xs.toFinset) :
    f O + Fintype.card ι • f ∅ ≤
      (Fintype.card ι + 1) • f (submodularMatroidGreedy f indep xs) :=
  add_nsmul_le_succ_nsmul_submodularMatroidGreedy hf hmono (isPSystem_of_iInter_matroid hM)
    ((hM O).mpr hO) hOxs

/-- **`1/(k+1)`-approximation over an intersection of `k ≥ 1` matroids**
([FisherNemhauserWolsey1978]; [CalinescuChekuriPalVondrak2011], Section 1), ordered-field form:
`f O / (k + 1) ≤ f G` when `0 ≤ f ∅`. -/
theorem div_card_succ_le_submodularMatroidGreedy_of_iInter_matroid {β : Type*} [Field β]
    [LinearOrder β] [IsStrictOrderedRing β] {f : Finset α → β} (hf : IsSubmodular f)
    (hmono : Monotone f) (hf0 : 0 ≤ f ∅) {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : ι → Matroid α} {indep : Finset α → Bool}
    (hM : ∀ S : Finset α, indep S = true ↔ ∀ i, (M i).Indep (S : Set α)) {xs : List α}
    {O : Finset α} (hO : ∀ i, (M i).Indep (O : Set α)) (hOxs : O ⊆ xs.toFinset) :
    f O / (Fintype.card ι + 1) ≤ f (submodularMatroidGreedy f indep xs) :=
  div_succ_le_submodularMatroidGreedy hf hmono hf0 (isPSystem_of_iInter_matroid hM)
    ((hM O).mpr hO) hOxs

/-- **Modular objectives on `p`-systems** ([Jenkyns1976]; [CalinescuChekuriPalVondrak2011],
Section 1): for nonnegative weights `w`, the greedy algorithm run on `modularSum w` satisfies
`∑ O w ≤ p • ∑ G w` for every independent `O ⊆ xs.toFinset`. -/
theorem sum_le_nsmul_sum_submodularMatroidGreedy {β : Type*} [AddCommGroup β] [LinearOrder β]
    [IsOrderedAddMonoid β] {w : α → β} (hw : ∀ x, 0 ≤ w x) {indep : Finset α → Bool} {p : ℕ}
    (hsys : IsPSystem (fun S => indep S = true) p) {xs : List α} {O : Finset α}
    (hO : indep O = true) (hOxs : O ⊆ xs.toFinset) :
    ∑ x ∈ O, w x ≤ p • ∑ x ∈ submodularMatroidGreedy (modularSum w) indep xs, w x := by
  have hOu : O ⊆ xs.eraseDups.toFinset := by simpa only [List.toFinset_eraseDups] using hOxs
  rw [submodularMatroidGreedy_eq_chain, List.length_eraseDups, ← List.toFinset_eraseDups]
  simpa only [modularSum, Finset.sum_empty, sub_zero] using
    sum_le_nsmul_sub_of_submodularMatroidGreedyChain (c := w) (monotone_modularSum hw) hsys hO hOu
      fun o ho t _ hoS hind => le_sub_iff_add_le.mpr (by
        simpa only [modularSum, Finset.sum_insert hoS] using
          le_submodularMatroidGreedyChain_succ (List.mem_toFinset.mp (hOu ho)) hoS hind)

/-- **Greedy is optimal for nonnegative modular objectives on a matroid** (the `p = 1` case of
`sum_le_nsmul_sum_submodularMatroidGreedy`): `∑ O w ≤ ∑ G w` for every independent
`O ⊆ xs.toFinset`. Compare the Rado–Edmonds weight-sorted greedy
`Cslib.Algorithms.Lean.Matroid.sum_le_greedyMaxBasis_of_indep`, which reaches the same optimum by
scanning elements in decreasing weight order instead of re-evaluating marginal gains. -/
theorem sum_le_sum_submodularMatroidGreedy_of_matroid {β : Type*} [AddCommGroup β]
    [LinearOrder β] [IsOrderedAddMonoid β] {w : α → β} (hw : ∀ x, 0 ≤ w x) {M : Matroid α}
    {indep : Finset α → Bool} (hM : ∀ S : Finset α, indep S = true ↔ M.Indep (S : Set α))
    {xs : List α} {O : Finset α} (hO : M.Indep (O : Set α)) (hOxs : O ⊆ xs.toFinset) :
    ∑ x ∈ O, w x ≤ ∑ x ∈ submodularMatroidGreedy (modularSum w) indep xs, w x := by
  simpa using sum_le_nsmul_sum_submodularMatroidGreedy hw (isPSystem_of_matroid hM)
    ((hM O).mpr hO) hOxs

end Corollaries

/-! ## Tightness of the `1/2` bound -/

section Tightness

/-- Independence test of the partition matroid on `Fin 3` with blocks `{0, 1}` and `{2}`, each of
capacity one: a set is independent unless it contains both `0` and `1`. -/
@[expose] def matroidTightIndep (S : Finset (Fin 3)) : Bool :=
  !(decide ((0 : Fin 3) ∈ S) && decide ((1 : Fin 3) ∈ S))

private theorem matroidTightIndep_empty : matroidTightIndep ∅ = true := by decide

private theorem matroidTightIndep_subset :
    ∀ ⦃A B : Finset (Fin 3)⦄, matroidTightIndep B = true → A ⊆ B →
      matroidTightIndep A = true := by
  decide

private theorem matroidTightIndep_augment :
    ∀ ⦃I J : Finset (Fin 3)⦄, matroidTightIndep I = true → matroidTightIndep J = true →
      I.card < J.card → ∃ e ∈ J, e ∉ I ∧ matroidTightIndep (insert e I) = true := by
  decide

/-- The partition matroid on `Fin 3` decided by `matroidTightIndep`. -/
noncomputable def matroidTightMatroid : Matroid (Fin 3) :=
  (IndepMatroid.ofFinset Set.univ (fun S => matroidTightIndep S = true) matroidTightIndep_empty
    matroidTightIndep_subset matroidTightIndep_augment (fun _ _ => Set.subset_univ _)).matroid

theorem matroidTightIndep_iff (S : Finset (Fin 3)) :
    matroidTightIndep S = true ↔ matroidTightMatroid.Indep (S : Set (Fin 3)) := by
  simp [matroidTightMatroid]

/-- Coverage sets of the tight instance: `0` and `2` both cover item `0`, and `1` covers item
`1`. -/
@[expose] def matroidTightCover : Fin 3 → Finset (Fin 2)
  | 0 => {0}
  | 1 => {1}
  | 2 => {0}

/-- Unit-weight coverage objective `S ↦ |⋃ s ∈ S, matroidTightCover s|` of the tight instance. -/
@[expose] def matroidTightObjective : Finset (Fin 3) → ℤ :=
  weightedCoverage matroidTightCover fun _ => 1

theorem isSubmodular_matroidTightObjective : IsSubmodular matroidTightObjective :=
  isSubmodular_weightedCoverage _ fun _ => zero_le_one

theorem monotone_matroidTightObjective : Monotone matroidTightObjective :=
  monotone_weightedCoverage _ fun _ => zero_le_one

/-- On the tight instance, greedy first picks `0` (all singletons have value `1`, and ties go to
the earliest candidate), then `2` (`1` is blocked by `0`), and stops at `{0, 2}`. -/
theorem submodularMatroidGreedy_matroidTight :
    submodularMatroidGreedy matroidTightObjective matroidTightIndep [0, 1, 2] = {0, 2} := by
  decide

/-- **Tightness of the `1/2` bound** ([FisherNemhauserWolsey1978];
[CalinescuChekuriPalVondrak2011], Section 1, which states that the greedy ratios are tight for
all `p`): a monotone submodular
coverage objective with `f ∅ = 0` and a partition matroid on three elements for which the greedy
value is exactly half the value of an independent set. -/
theorem exists_tight_submodularMatroidGreedy :
    ∃ (M : Matroid (Fin 3)) (indep : Finset (Fin 3) → Bool) (f : Finset (Fin 3) → ℤ)
      (xs : List (Fin 3)) (O : Finset (Fin 3)),
      (∀ S : Finset (Fin 3), indep S = true ↔ M.Indep (S : Set (Fin 3))) ∧
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧ M.Indep (O : Set (Fin 3)) ∧ O ⊆ xs.toFinset ∧
      0 < f O ∧ f O = 2 * f (submodularMatroidGreedy f indep xs) := by
  refine ⟨matroidTightMatroid, matroidTightIndep, matroidTightObjective, [0, 1, 2], {1, 2},
    matroidTightIndep_iff, isSubmodular_matroidTightObjective, monotone_matroidTightObjective,
    by decide, (matroidTightIndep_iff _).mp (by decide), by decide, by decide, ?_⟩
  rw [submodularMatroidGreedy_matroidTight]
  decide

end Tightness

end Cslib.Algorithms.Lean.Submodular
