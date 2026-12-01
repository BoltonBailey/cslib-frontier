/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Matroid.PSystem
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Cslib.Foundations.Control.Monad.IsMonadHom
public import Mathlib.Algebra.Field.Defs
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Approximate-Oracle Greedy Submodular Maximization over `p`-Systems

This module formalizes the greedy algorithm for maximizing a monotone submodular set function
`f : Finset α → β` over a `p`-system `indep` when each greedy round uses an `α`-approximate
marginal-gain oracle instead of an exact maximizer ([CalinescuChekuriPalVondrak2011], Appendix B;
[FisherNemhauserWolsey1978]).

## Algorithm design

1. First-occurrence deduplication `xs.eraseDups` produces the ordered ground list `u`.
2. In each round, `feasibleCandidates indep u S` tests every remaining element `c ∉ S` of `u` for
   feasibility (`indep (insert c S)`). If no candidate is feasible, the algorithm stops. Otherwise,
   a selector `choose S c₀ cs` (monadically `chooseM S c₀ cs`) picks one element `c ∈ c₀ :: cs`
   from the nonempty feasible list and inserts it into `S`.
3. `marginalGainMatroidGreedy` / `marginalGainMatroidGreedyM` instantiates `choose` by scanning a
   marginal-gain oracle `gain : Finset α → α → β` over the feasible candidates and picking the
   first candidate maximizing `gain S c`.
4. Exact Fisher–Nemhauser–Wolsey greedy (`CslibFrontier.Algorithms.Lean.Submodular.MatroidGreedy`)
   is the `α = 1` specialization where `choose` scans exact values `f (insert c S)`.

## Main definitions

* `Cslib.Algorithms.Lean.Submodular.feasibleCandidates`, `filterIndepM`: pure and monadic
  feasibility filters for one greedy round.
* `Cslib.Algorithms.Lean.Submodular.approxMatroidGreedy`,
  `Cslib.Algorithms.Lean.Submodular.approxMatroidGreedyM`,
  `Cslib.Algorithms.Lean.Submodular.approxMatroidGreedyChain`: selector-driven greedy algorithm
  and its prefix chain.
* `Cslib.Algorithms.Lean.Submodular.scanMarginalGain`, `scanMarginalGainM`,
  `Cslib.Algorithms.Lean.Submodular.marginalGainMatroidGreedy`,
  `Cslib.Algorithms.Lean.Submodular.marginalGainMatroidGreedyM`: specialization scanning an
  explicit marginal-gain oracle `gain : Finset α → α → β`.

## Main results

* `sum_le_nsmul_sub_of_pSystem_chain`: general chain-level charging inequality for `p`-systems.
* `mul_add_natCast_mul_le_approxMatroidGreedy`: for a monotone submodular `f`, a `p`-system
  `indep`, an `α`-approximate feasible selector (`0 ≤ α`), and any independent `O ⊆ xs.toFinset`,
  `α * f O + (p : β) * f ∅ ≤ ((p : β) + α) * f G`.
* `div_add_mul_le_approxMatroidGreedy`: ordered-field form
  `(α / ((p : β) + α)) * f O ≤ f G` when `0 < α` and `0 ≤ f ∅`, together with its matroid
  specialization (`div_add_mul_le_approxMatroidGreedy_of_matroid`), `k`-matroid intersection
  specialization (`div_add_mul_le_approxMatroidGreedy_of_iInter_matroid`), and modular-objective
  bound (`mul_sum_le_natCast_mul_sum_approxMatroidGreedy`).
* `mul_add_natCast_mul_le_marginalGainMatroidGreedy`,
  `div_add_mul_le_marginalGainMatroidGreedy`: `α / (p + α)` guarantee for a pointwise
  `α`-approximate marginal-gain oracle `α * marginalGain f S c ≤ gain S c ≤ marginalGain f S c`.

## References

* [CalinescuChekuriPalVondrak2011] Gruia Calinescu, Chandra Chekuri, Martin Pál, and Jan Vondrák,
  *Maximizing a Monotone Submodular Function Subject to a Matroid Constraint*, 2011 (Appendix B
  `p`-system charging argument; exact theorem numbering not verified against primary PDF).
* [FisherNemhauserWolsey1978] Marshall L. Fisher, George L. Nemhauser, and Laurence A. Wolsey,
  *An Analysis of Approximations for Maximizing Submodular Set Functions—II*, 1978. Attributed via
  [CalinescuChekuriPalVondrak2011]; not inspected (paywalled).
-/

public section

open Cslib (IsMonadHom)
open Cslib.Algorithms.Lean.Matroid (IsPSystem isPSystem_matroid isPSystem_iInter_matroid)

namespace Cslib.Algorithms.Lean.Submodular

/-! ## Selector-driven greedy algorithm -/

section Algorithm

/-- Feasible candidates of one greedy round: the elements `c ∉ S` of `u` with
`indep (insert c S) = true`, in order. -/
@[expose] def feasibleCandidates {α : Type*} [DecidableEq α]
    (indep : Finset α → Bool) (u : List α) (S : Finset α) : List α :=
  (u.filter (· ∉ S)).filter fun c => indep (insert c S)

/-- Monadic feasibility filter making one `indepM` call per element of the input list. -/
@[expose] def filterIndepM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (indepM : Finset α → m Bool) (S : Finset α) : List α → m (List α)
  | [] => return []
  | c :: cs => do
    let b ← indepM (insert c S)
    let rest ← filterIndepM indepM S cs
    return if b then c :: rest else rest

/-- One pure selector-driven greedy round over deduplicated ground list `u`: returns
`some (insert (choose S c₀ cs) S)` when `feasibleCandidates indep u S = c₀ :: cs`, or `none` when
no candidate is feasible. -/
@[expose] def approxMatroidGreedyStep {α : Type*} [DecidableEq α]
    (choose : Finset α → α → List α → α) (indep : Finset α → Bool)
    (u : List α) (S : Finset α) : Option (Finset α) :=
  match feasibleCandidates indep u S with
  | [] => none
  | c₀ :: cs => some (insert (choose S c₀ cs) S)

/-- Pure selector-driven greedy loop with fuel `k`, stopping at the first round without a feasible
candidate. -/
@[expose] def approxMatroidGreedyLoop {α : Type*} [DecidableEq α]
    (choose : Finset α → α → List α → α) (indep : Finset α → Bool) (u : List α) :
    ℕ → Finset α → Finset α
  | 0, S => S
  | k + 1, S =>
    match approxMatroidGreedyStep choose indep u S with
    | none => S
    | some S' => approxMatroidGreedyLoop choose indep u k S'

/-- Pure selector-driven greedy algorithm over independent subsets of the ground list `xs`. -/
@[expose] def approxMatroidGreedy {α : Type*} [DecidableEq α]
    (choose : Finset α → α → List α → α) (indep : Finset α → Bool) (xs : List α) : Finset α :=
  approxMatroidGreedyLoop choose indep xs.eraseDups xs.eraseDups.length ∅

/-- One monadic selector-driven greedy round: one `indepM` call per remaining element `c ∉ S` of
`u`, then one `chooseM S c₀ cs` call when feasible candidates exist. -/
@[expose] def approxMatroidGreedyStepM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (chooseM : Finset α → α → List α → m α) (indepM : Finset α → m Bool)
    (u : List α) (S : Finset α) : m (Option (Finset α)) := do
  let cands ← filterIndepM indepM S (u.filter (· ∉ S))
  match cands with
  | [] => return none
  | c₀ :: cs => do
    let c ← chooseM S c₀ cs
    return some (insert c S)

/-- Monadic selector-driven greedy loop with fuel `k`. -/
@[expose] def approxMatroidGreedyLoopM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (chooseM : Finset α → α → List α → m α) (indepM : Finset α → m Bool) (u : List α) :
    ℕ → Finset α → m (Finset α)
  | 0, S => return S
  | k + 1, S => do
    match ← approxMatroidGreedyStepM chooseM indepM u S with
    | none => return S
    | some S' => approxMatroidGreedyLoopM chooseM indepM u k S'

/-- Monadic selector-driven greedy algorithm over independent subsets of `xs`. -/
@[expose] def approxMatroidGreedyM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (chooseM : Finset α → α → List α → m α) (indepM : Finset α → m Bool)
    (xs : List α) : m (Finset α) :=
  approxMatroidGreedyLoopM chooseM indepM xs.eraseDups xs.eraseDups.length ∅

/-- Pure left-to-right scan selecting the first candidate maximizing `gain S c`. -/
@[expose] def scanMarginalGain {α β : Type*} [LinearOrder β]
    (gain : Finset α → α → β) (S : Finset α) (best : α) (bestVal : β) : List α → α × β
  | [] => (best, bestVal)
  | c :: cs =>
    let v := gain S c
    if bestVal < v then
      scanMarginalGain gain S c v cs
    else
      scanMarginalGain gain S best bestVal cs

/-- Monadic left-to-right scan evaluating `gainM S c` once per candidate in `cs`. -/
@[expose] def scanMarginalGainM {α β : Type} {m : Type → Type*} [Monad m] [LinearOrder β]
    (gainM : Finset α → α → m β) (S : Finset α) (best : α) (bestVal : β) : List α → m (α × β)
  | [] => return (best, bestVal)
  | c :: cs => do
    let v ← gainM S c
    if bestVal < v then
      scanMarginalGainM gainM S c v cs
    else
      scanMarginalGainM gainM S best bestVal cs

/-- Pure selector picking the feasible candidate maximizing `gain S c`. -/
@[expose] def chooseByMarginalGain {α β : Type*} [LinearOrder β]
    (gain : Finset α → α → β) (S : Finset α) (c₀ : α) (cs : List α) : α :=
  (scanMarginalGain gain S c₀ (gain S c₀) cs).1

/-- Monadic selector evaluating `gainM S c` once per feasible candidate and returning the first
maximizer. -/
@[expose] def chooseByMarginalGainM {α β : Type} {m : Type → Type*} [Monad m] [LinearOrder β]
    (gainM : Finset α → α → m β) (S : Finset α) (c₀ : α) (cs : List α) : m α := do
  let v₀ ← gainM S c₀
  let p ← scanMarginalGainM gainM S c₀ v₀ cs
  return p.1

/-- Pure greedy algorithm driven by a marginal-gain oracle `gain : Finset α → α → β`. -/
@[expose] def marginalGainMatroidGreedy {α β : Type*} [DecidableEq α] [LinearOrder β]
    (gain : Finset α → α → β) (indep : Finset α → Bool) (xs : List α) : Finset α :=
  approxMatroidGreedy (chooseByMarginalGain gain) indep xs

/-- Monadic greedy algorithm driven by a marginal-gain oracle `gainM` and independence oracle
`indepM`. -/
@[expose] def marginalGainMatroidGreedyM {α β : Type} {m : Type → Type*} [Monad m]
    [DecidableEq α] [LinearOrder β]
    (gainM : Finset α → α → m β) (indepM : Finset α → m Bool) (xs : List α) : m (Finset α) :=
  approxMatroidGreedyM (chooseByMarginalGainM gainM) indepM xs

/-! ### Monad homomorphism and `pure`/`Id.run` bridges -/

section Bridges

variable {α β : Type} [DecidableEq α]
  {m n : Type → Type*} [Monad m] [Monad n]

@[simp] theorem filterIndepM_pure [LawfulMonad m]
    (indep : Finset α → Bool) (S : Finset α) (cs : List α) :
    filterIndepM (fun T => (pure (indep T) : m Bool)) S cs =
      pure (cs.filter fun c => indep (insert c S)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [filterIndepM, pure_bind, ih, List.filter_cons]

@[simp] theorem approxMatroidGreedyStepM_pure [LawfulMonad m]
    (choose : Finset α → α → List α → α) (indep : Finset α → Bool) (u : List α) (S : Finset α) :
    approxMatroidGreedyStepM (fun T c₀ cs => (pure (choose T c₀ cs) : m α))
        (fun T => pure (indep T)) u S =
      pure (approxMatroidGreedyStep choose indep u S) := by
  simp only [approxMatroidGreedyStepM, approxMatroidGreedyStep, filterIndepM_pure, pure_bind]
  rw [← feasibleCandidates]
  cases feasibleCandidates indep u S <;> simp

@[simp] theorem approxMatroidGreedyLoopM_pure [LawfulMonad m]
    (choose : Finset α → α → List α → α) (indep : Finset α → Bool)
    (u : List α) (k : ℕ) (S : Finset α) :
    approxMatroidGreedyLoopM (fun T c₀ cs => (pure (choose T c₀ cs) : m α))
        (fun T => pure (indep T)) u k S =
      pure (approxMatroidGreedyLoop choose indep u k S) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    simp only [approxMatroidGreedyLoopM, approxMatroidGreedyLoop,
      approxMatroidGreedyStepM_pure, pure_bind]
    cases approxMatroidGreedyStep choose indep u S with
    | none => rfl
    | some S' => exact ih S'

@[simp] theorem approxMatroidGreedyM_pure [LawfulMonad m]
    (choose : Finset α → α → List α → α) (indep : Finset α → Bool) (xs : List α) :
    approxMatroidGreedyM (fun T c₀ cs => (pure (choose T c₀ cs) : m α))
        (fun T => pure (indep T)) xs =
      pure (approxMatroidGreedy choose indep xs) :=
  approxMatroidGreedyLoopM_pure choose indep xs.eraseDups _ ∅

@[simp] theorem idRun_approxMatroidGreedyM
    (chooseM : Finset α → α → List α → Id α) (indepM : Finset α → Id Bool) (xs : List α) :
    Id.run (approxMatroidGreedyM chooseM indepM xs) =
      approxMatroidGreedy (fun S c₀ cs => Id.run (chooseM S c₀ cs))
        (fun T => Id.run (indepM T)) xs :=
  approxMatroidGreedyM_pure (m := Id) (fun S c₀ cs => Id.run (chooseM S c₀ cs))
    (fun T => Id.run (indepM T)) xs

omit [DecidableEq α] in
@[simp] theorem scanMarginalGainM_pure [LinearOrder β] [LawfulMonad m]
    (gain : Finset α → α → β) (S : Finset α) (best : α) (bestVal : β) (cs : List α) :
    scanMarginalGainM (fun T x => (pure (gain T x) : m β)) S best bestVal cs =
      pure (scanMarginalGain gain S best bestVal cs) := by
  induction cs generalizing best bestVal with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanMarginalGainM, scanMarginalGain, pure_bind]
    split_ifs <;> exact ih _ _

omit [DecidableEq α] in
@[simp] theorem chooseByMarginalGainM_pure [LinearOrder β] [LawfulMonad m]
    (gain : Finset α → α → β) (S : Finset α) (c₀ : α) (cs : List α) :
    chooseByMarginalGainM (fun T x => (pure (gain T x) : m β)) S c₀ cs =
      pure (chooseByMarginalGain gain S c₀ cs) := by
  simp [chooseByMarginalGainM, chooseByMarginalGain, scanMarginalGainM_pure]

@[simp] theorem marginalGainMatroidGreedyM_pure [LinearOrder β] [LawfulMonad m]
    (gain : Finset α → α → β) (indep : Finset α → Bool) (xs : List α) :
    marginalGainMatroidGreedyM (fun T x => (pure (gain T x) : m β))
        (fun T => pure (indep T)) xs =
      pure (marginalGainMatroidGreedy gain indep xs) := by
  unfold marginalGainMatroidGreedyM marginalGainMatroidGreedy
  have h : chooseByMarginalGainM (fun T x => (pure (gain T x) : m β)) =
      fun T c₀ cs => (pure (chooseByMarginalGain gain T c₀ cs) : m α) := by
    funext T c₀ cs
    exact chooseByMarginalGainM_pure gain T c₀ cs
  rw [h]
  exact approxMatroidGreedyM_pure (chooseByMarginalGain gain) indep xs

@[simp] theorem idRun_marginalGainMatroidGreedyM [LinearOrder β]
    (gainM : Finset α → α → Id β) (indepM : Finset α → Id Bool) (xs : List α) :
    Id.run (marginalGainMatroidGreedyM gainM indepM xs) =
      marginalGainMatroidGreedy (fun S x => Id.run (gainM S x))
        (fun T => Id.run (indepM T)) xs :=
  marginalGainMatroidGreedyM_pure (m := Id) (fun S x => Id.run (gainM S x))
    (fun T => Id.run (indepM T)) xs

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_filterIndepM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (indepM : Finset α → m Bool) (S : Finset α) (cs : List α) :
    φ (filterIndepM indepM S cs) = filterIndepM (fun T => φ (indepM T)) S cs := by
  induction cs with
  | nil => simp [filterIndepM, hφ.map_pure]
  | cons c cs ih =>
    simp only [filterIndepM, hφ.map_bind, hφ.map_pure, ih]

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_approxMatroidGreedyStepM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (chooseM : Finset α → α → List α → m α) (indepM : Finset α → m Bool)
    (u : List α) (S : Finset α) :
    φ (approxMatroidGreedyStepM chooseM indepM u S) =
      approxMatroidGreedyStepM (fun T c₀ cs => φ (chooseM T c₀ cs))
        (fun T => φ (indepM T)) u S := by
  simp only [approxMatroidGreedyStepM, hφ.map_bind, hφ.map_filterIndepM]
  refine congrArg _ (funext fun
    | [] => hφ.map_pure _
    | c₀ :: cs => by simp only [hφ.map_bind, hφ.map_pure])

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_approxMatroidGreedyLoopM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (chooseM : Finset α → α → List α → m α) (indepM : Finset α → m Bool)
    (u : List α) (k : ℕ) (S : Finset α) :
    φ (approxMatroidGreedyLoopM chooseM indepM u k S) =
      approxMatroidGreedyLoopM (fun T c₀ cs => φ (chooseM T c₀ cs))
        (fun T => φ (indepM T)) u k S := by
  induction k generalizing S with
  | zero => exact hφ.map_pure _
  | succ k ih =>
    simp only [approxMatroidGreedyLoopM, hφ.map_bind, hφ.map_approxMatroidGreedyStepM]
    exact congrArg _ (funext fun | none => hφ.map_pure _ | some S' => ih S')

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_approxMatroidGreedyM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (chooseM : Finset α → α → List α → m α) (indepM : Finset α → m Bool) (xs : List α) :
    φ (approxMatroidGreedyM chooseM indepM xs) =
      approxMatroidGreedyM (fun T c₀ cs => φ (chooseM T c₀ cs)) (fun T => φ (indepM T)) xs :=
  hφ.map_approxMatroidGreedyLoopM chooseM indepM xs.eraseDups _ ∅

omit [DecidableEq α] in
@[grind .]
theorem _root_.Cslib.IsMonadHom.map_scanMarginalGainM [LinearOrder β]
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (gainM : Finset α → α → m β) (S : Finset α) (best : α) (bestVal : β) (cs : List α) :
    φ (scanMarginalGainM gainM S best bestVal cs) =
      scanMarginalGainM (fun T x => φ (gainM T x)) S best bestVal cs := by
  induction cs generalizing best bestVal with
  | nil => simp [scanMarginalGainM, hφ.map_pure]
  | cons c cs ih =>
    simp only [scanMarginalGainM, hφ.map_bind]
    congr 1 with v : 1
    split_ifs <;> exact ih _ _

omit [DecidableEq α] in
@[grind .]
theorem _root_.Cslib.IsMonadHom.map_chooseByMarginalGainM [LinearOrder β]
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (gainM : Finset α → α → m β) (S : Finset α) (c₀ : α) (cs : List α) :
    φ (chooseByMarginalGainM gainM S c₀ cs) =
      chooseByMarginalGainM (fun T x => φ (gainM T x)) S c₀ cs := by
  simp only [chooseByMarginalGainM, hφ.map_bind, hφ.map_scanMarginalGainM, hφ.map_pure]

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_marginalGainMatroidGreedyM [LinearOrder β]
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (gainM : Finset α → α → m β) (indepM : Finset α → m Bool) (xs : List α) :
    φ (marginalGainMatroidGreedyM gainM indepM xs) =
      marginalGainMatroidGreedyM (fun T x => φ (gainM T x)) (fun T => φ (indepM T)) xs := by
  simp only [marginalGainMatroidGreedyM, hφ.map_approxMatroidGreedyM,
    hφ.map_chooseByMarginalGainM]

end Bridges

end Algorithm

/-! ## Scan invariants for marginal-gain selection -/

section ScanMarginalGain

variable {α β : Type*} [LinearOrder β]

private theorem scanMarginalGain_snd_eq (gain : Finset α → α → β) (S : Finset α)
    {best : α} {bestVal : β} (hval : bestVal = gain S best) (cs : List α) :
    (scanMarginalGain gain S best bestVal cs).2 =
      gain S (scanMarginalGain gain S best bestVal cs).1 := by
  induction cs generalizing best bestVal with
  | nil => exact hval
  | cons c cs ih =>
    simp only [scanMarginalGain]
    split_ifs
    · exact ih rfl
    · exact ih hval

private theorem scanMarginalGain_fst_mem (gain : Finset α → α → β) (S : Finset α)
    (best : α) (bestVal : β) (cs : List α) :
    (scanMarginalGain gain S best bestVal cs).1 ∈ best :: cs := by
  induction cs generalizing best bestVal with
  | nil => simp [scanMarginalGain]
  | cons c cs ih =>
    simp only [scanMarginalGain]
    split_ifs
    · exact List.mem_cons_of_mem best (ih c (gain S c))
    · rcases List.mem_cons.mp (ih best bestVal) with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem c h)

private theorem le_scanMarginalGain_snd (gain : Finset α → α → β) (S : Finset α)
    (best : α) (bestVal : β) (cs : List α) :
    bestVal ≤ (scanMarginalGain gain S best bestVal cs).2 := by
  induction cs generalizing best bestVal with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [scanMarginalGain]
    split_ifs with hlt
    · exact hlt.le.trans (ih c (gain S c))
    · exact ih best bestVal

private theorem forall_le_scanMarginalGain_snd (gain : Finset α → α → β) (S : Finset α)
    (best : α) (bestVal : β) (cs : List α) :
    ∀ x ∈ cs, gain S x ≤ (scanMarginalGain gain S best bestVal cs).2 := by
  induction cs generalizing best bestVal with
  | nil => intro _ hx; cases hx
  | cons c cs ih =>
    intro x hx
    simp only [scanMarginalGain]
    rcases List.mem_cons.mp hx with rfl | hx_cs
    · split_ifs with hlt
      · exact le_scanMarginalGain_snd gain S x (gain S x) cs
      · exact (not_lt.mp hlt).trans (le_scanMarginalGain_snd gain S best bestVal cs)
    · split_ifs
      · exact ih c (gain S c) x hx_cs
      · exact ih best bestVal x hx_cs

theorem chooseByMarginalGain_mem (gain : Finset α → α → β) (S : Finset α)
    (c₀ : α) (cs : List α) :
    chooseByMarginalGain gain S c₀ cs ∈ c₀ :: cs :=
  scanMarginalGain_fst_mem gain S c₀ (gain S c₀) cs

theorem le_gain_chooseByMarginalGain (gain : Finset α → α → β) (S : Finset α)
    (c₀ : α) (cs : List α) {x : α} (hx : x ∈ c₀ :: cs) :
    gain S x ≤ gain S (chooseByMarginalGain gain S c₀ cs) := by
  rw [chooseByMarginalGain, ← scanMarginalGain_snd_eq gain S rfl cs]
  exact (List.mem_cons.mp hx).elim (fun e => e ▸ le_scanMarginalGain_snd gain S x _ cs)
    (forall_le_scanMarginalGain_snd gain S c₀ _ cs x)

end ScanMarginalGain

/-! ## The greedy chain, feasibility, and maximality -/

section Chain

variable {α : Type*} [DecidableEq α]

/-- The chain `S₀ = ∅ ⊆ S₁ ⊆ ⋯` of prefixes produced by `approxMatroidGreedyStep`. -/
@[expose] def approxMatroidGreedyChain (choose : Finset α → α → List α → α)
    (indep : Finset α → Bool) (u : List α) : ℕ → Finset α
  | 0 => ∅
  | t + 1 =>
    (approxMatroidGreedyStep choose indep u (approxMatroidGreedyChain choose indep u t)).getD
      (approxMatroidGreedyChain choose indep u t)

theorem mem_feasibleCandidates {indep : Finset α → Bool} {u : List α} {S : Finset α} {c : α} :
    c ∈ feasibleCandidates indep u S ↔ c ∈ u ∧ c ∉ S ∧ indep (insert c S) = true := by
  simp only [feasibleCandidates, List.mem_filter, decide_eq_true_eq, and_assoc]

theorem exists_of_approxMatroidGreedyStep_eq_some {choose : Finset α → α → List α → α}
    (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs) {indep : Finset α → Bool}
    {u : List α} {S S' : Finset α} (h : approxMatroidGreedyStep choose indep u S = some S') :
    ∃ c ∈ feasibleCandidates indep u S, S' = insert c S := by
  unfold approxMatroidGreedyStep at h
  rcases hc : feasibleCandidates indep u S with _ | ⟨c₀, cs⟩
  · simp only [hc, reduceCtorEq] at h
  · simp only [hc, Option.some.injEq] at h
    subst h
    exact ⟨choose S c₀ cs, hmem S c₀ cs, rfl⟩

theorem approxMatroidGreedyStep_eq_none_iff {choose : Finset α → α → List α → α}
    {indep : Finset α → Bool} {u : List α} {S : Finset α} :
    approxMatroidGreedyStep choose indep u S = none ↔ feasibleCandidates indep u S = [] := by
  unfold approxMatroidGreedyStep
  rcases feasibleCandidates indep u S with _ | ⟨c₀, cs⟩ <;> simp

@[simp] theorem approxMatroidGreedyChain_zero (choose : Finset α → α → List α → α)
    (indep : Finset α → Bool) (u : List α) :
    approxMatroidGreedyChain choose indep u 0 = ∅ := rfl

theorem approxMatroidGreedyChain_succ (choose : Finset α → α → List α → α)
    (indep : Finset α → Bool) (u : List α) (t : ℕ) :
    approxMatroidGreedyChain choose indep u (t + 1) =
      (approxMatroidGreedyStep choose indep u (approxMatroidGreedyChain choose indep u t)).getD
        (approxMatroidGreedyChain choose indep u t) := rfl

/-- Once a round finds no feasible candidate, the greedy chain is constant. -/
theorem approxMatroidGreedyChain_add_of_step_eq_none {choose : Finset α → α → List α → α}
    {indep : Finset α → Bool} {u : List α} {t : ℕ}
    (h : approxMatroidGreedyStep choose indep u (approxMatroidGreedyChain choose indep u t) = none)
    (k : ℕ) :
    approxMatroidGreedyChain choose indep u (t + k) =
      approxMatroidGreedyChain choose indep u t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, approxMatroidGreedyChain_succ, ih, h, Option.getD_none]

private theorem approxMatroidGreedyLoop_chain (choose : Finset α → α → List α → α)
    (indep : Finset α → Bool) (u : List α) (k t : ℕ) :
    approxMatroidGreedyLoop choose indep u k (approxMatroidGreedyChain choose indep u t) =
      approxMatroidGreedyChain choose indep u (t + k) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [approxMatroidGreedyLoop]
    rcases h : approxMatroidGreedyStep choose indep u (approxMatroidGreedyChain choose indep u t)
      with _ | S'
    · exact (approxMatroidGreedyChain_add_of_step_eq_none h (k + 1)).symm
    · have hS' : S' = approxMatroidGreedyChain choose indep u (t + 1) := by
        rw [approxMatroidGreedyChain_succ, h, Option.getD_some]
      dsimp only
      rw [hS', ih (t + 1), Nat.add_right_comm, Nat.add_assoc]

/-- The output equals the `n`-th prefix of the chain, where `n = xs.eraseDups.length`. -/
theorem approxMatroidGreedy_eq_chain (choose : Finset α → α → List α → α)
    (indep : Finset α → Bool) (xs : List α) :
    approxMatroidGreedy choose indep xs =
      approxMatroidGreedyChain choose indep xs.eraseDups xs.eraseDups.length := by
  simpa only [approxMatroidGreedy, approxMatroidGreedyChain_zero, Nat.zero_add] using
    approxMatroidGreedyLoop_chain choose indep xs.eraseDups xs.eraseDups.length 0

theorem subset_approxMatroidGreedyLoop {choose : Finset α → α → List α → α}
    (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs) (indep : Finset α → Bool)
    (u : List α) (k : ℕ) (S : Finset α) :
    S ⊆ approxMatroidGreedyLoop choose indep u k S := by
  fun_induction approxMatroidGreedyLoop choose indep u k S with
  | case1 | case2 => exact Finset.Subset.refl _
  | case3 k S S' h ih =>
    obtain ⟨c, -, rfl⟩ := exists_of_approxMatroidGreedyStep_eq_some hmem h
    exact (Finset.subset_insert c S).trans ih

theorem approxMatroidGreedyChain_subset_succ {choose : Finset α → α → List α → α}
    (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs) (indep : Finset α → Bool)
    (u : List α) (t : ℕ) :
    approxMatroidGreedyChain choose indep u t ⊆
      approxMatroidGreedyChain choose indep u (t + 1) := by
  rw [approxMatroidGreedyChain_succ]
  rcases h : approxMatroidGreedyStep choose indep u (approxMatroidGreedyChain choose indep u t)
    with _ | S'
  · exact Finset.Subset.refl _
  · obtain ⟨c, -, rfl⟩ := exists_of_approxMatroidGreedyStep_eq_some hmem h
    exact Finset.subset_insert c _

theorem monotone_approxMatroidGreedyChain {choose : Finset α → α → List α → α}
    (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs) (indep : Finset α → Bool) (u : List α) :
    Monotone (approxMatroidGreedyChain choose indep u) :=
  monotone_nat_of_le_succ (approxMatroidGreedyChain_subset_succ hmem indep u)

theorem approxMatroidGreedyChain_subset_toFinset {choose : Finset α → α → List α → α}
    (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs) (indep : Finset α → Bool)
    (u : List α) (t : ℕ) :
    approxMatroidGreedyChain choose indep u t ⊆ u.toFinset := by
  induction t with
  | zero => exact Finset.empty_subset _
  | succ t ih =>
    rw [approxMatroidGreedyChain_succ]
    rcases h : approxMatroidGreedyStep choose indep u (approxMatroidGreedyChain choose indep u t)
      with _ | S'
    · exact ih
    · obtain ⟨c, hc, rfl⟩ := exists_of_approxMatroidGreedyStep_eq_some hmem h
      exact Finset.insert_subset (List.mem_toFinset.mpr (mem_feasibleCandidates.mp hc).1) ih

theorem indep_approxMatroidGreedyChain {choose : Finset α → α → List α → α}
    (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs) {indep : Finset α → Bool}
    (h0 : indep ∅ = true) (u : List α) (t : ℕ) :
    indep (approxMatroidGreedyChain choose indep u t) = true := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [approxMatroidGreedyChain_succ]
    rcases h : approxMatroidGreedyStep choose indep u (approxMatroidGreedyChain choose indep u t)
      with _ | S'
    · exact ih
    · obtain ⟨c, hc, rfl⟩ := exists_of_approxMatroidGreedyStep_eq_some hmem h
      exact (mem_feasibleCandidates.mp hc).2.2

theorem card_approxMatroidGreedyChain_le {choose : Finset α → α → List α → α}
    (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs) (indep : Finset α → Bool)
    (u : List α) (t : ℕ) :
    (approxMatroidGreedyChain choose indep u t).card ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [approxMatroidGreedyChain_succ]
    rcases h : approxMatroidGreedyStep choose indep u (approxMatroidGreedyChain choose indep u t)
      with _ | S'
    · exact ih.trans (Nat.le_succ t)
    · obtain ⟨c, -, rfl⟩ := exists_of_approxMatroidGreedyStep_eq_some hmem h
      exact (Finset.card_insert_le c _).trans (Nat.succ_le_succ ih)

private theorem card_eq_or_feasibleCandidates_eq_nil_approx {choose : Finset α → α → List α → α}
    (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs) (indep : Finset α → Bool)
    (u : List α) (t : ℕ) :
    (approxMatroidGreedyChain choose indep u t).card = t ∨
      feasibleCandidates indep u (approxMatroidGreedyChain choose indep u t) = [] := by
  induction t with
  | zero => exact .inl rfl
  | succ t ih =>
    rcases h : approxMatroidGreedyStep choose indep u (approxMatroidGreedyChain choose indep u t)
      with _ | S'
    · rw [approxMatroidGreedyChain_succ, h, Option.getD_none]
      exact .inr (approxMatroidGreedyStep_eq_none_iff.mp h)
    · refine ih.elim (fun hcard => .inl ?_) fun hnil =>
        absurd (h.symm.trans (approxMatroidGreedyStep_eq_none_iff.mpr hnil)) (by simp)
      obtain ⟨c, hc, rfl⟩ := exists_of_approxMatroidGreedyStep_eq_some hmem h
      rw [approxMatroidGreedyChain_succ, h, Option.getD_some,
        Finset.card_insert_of_notMem (mem_feasibleCandidates.mp hc).2.1, hcard]

/-- After `u.toFinset.card` rounds no feasible candidate remains. -/
theorem feasibleCandidates_approxMatroidGreedyChain_card_eq_nil
    {choose : Finset α → α → List α → α} (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs)
    (indep : Finset α → Bool) (u : List α) :
    feasibleCandidates indep u (approxMatroidGreedyChain choose indep u u.toFinset.card) = [] := by
  refine (card_eq_or_feasibleCandidates_eq_nil_approx hmem indep u u.toFinset.card).elim
    (fun hcard => ?_) id
  have hall := Finset.eq_of_subset_of_card_le
    (approxMatroidGreedyChain_subset_toFinset hmem indep u _) hcard.ge
  exact List.eq_nil_iff_forall_not_mem.mpr fun c hc => (mem_feasibleCandidates.mp hc).2.1
    (hall.symm ▸ List.mem_toFinset.mpr (mem_feasibleCandidates.mp hc).1)

/-- The output is a subset of the ground list. -/
theorem approxMatroidGreedy_subset_toFinset {choose : Finset α → α → List α → α}
    (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs) (indep : Finset α → Bool) (xs : List α) :
    approxMatroidGreedy choose indep xs ⊆ xs.toFinset := by
  rw [approxMatroidGreedy_eq_chain]
  simpa using approxMatroidGreedyChain_subset_toFinset hmem indep xs.eraseDups _

/-- The output is independent whenever `∅` is. -/
theorem indep_approxMatroidGreedy {choose : Finset α → α → List α → α}
    (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs) {indep : Finset α → Bool}
    (h0 : indep ∅ = true) (xs : List α) :
    indep (approxMatroidGreedy choose indep xs) = true := by
  rw [approxMatroidGreedy_eq_chain]
  exact indep_approxMatroidGreedyChain hmem h0 _ _

/-- The output is maximal: no element of the ground list can be inserted while keeping
independence. -/
theorem not_indep_insert_approxMatroidGreedy {choose : Finset α → α → List α → α}
    (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs) (indep : Finset α → Bool)
    {xs : List α} {x : α} (hx : x ∈ xs) (hxG : x ∉ approxMatroidGreedy choose indep xs) :
    indep (insert x (approxMatroidGreedy choose indep xs)) = false := by
  have hnil := feasibleCandidates_approxMatroidGreedyChain_card_eq_nil hmem indep xs.eraseDups
  rw [List.toFinset_eraseDups, ← List.length_eraseDups] at hnil
  rw [approxMatroidGreedy_eq_chain] at hxG ⊢
  refine Bool.eq_false_iff.mpr fun hind => List.eq_nil_iff_forall_not_mem.mp hnil x ?_
  exact mem_feasibleCandidates.mpr ⟨List.mem_eraseDups.mpr hx, hxG, hind⟩

/-- Under an independence test implementing `M : Matroid α`, the output is a basis of
`{x | x ∈ xs}`. -/
theorem approxMatroidGreedy_isBasis' {choose : Finset α → α → List α → α}
    (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs) {M : Matroid α} {indep : Finset α → Bool}
    (hM : ∀ S : Finset α, indep S = true ↔ M.Indep (S : Set α)) (xs : List α) :
    M.IsBasis' ((approxMatroidGreedy choose indep xs : Finset α) : Set α) {x | x ∈ xs} := by
  refine ⟨⟨(hM _).mp (indep_approxMatroidGreedy hmem ((hM ∅).mpr (by simp)) xs), fun x hx =>
    List.mem_toFinset.mp (approxMatroidGreedy_subset_toFinset hmem indep xs hx)⟩,
    fun J ⟨hJ_ind, hJ_sub⟩ hsub e heJ => by_contra fun heG => ?_⟩
  exact Bool.eq_false_iff.mp (not_indep_insert_approxMatroidGreedy hmem indep (hJ_sub heJ) heG)
    ((hM _).mpr (hJ_ind.subset (Finset.coe_insert e _ ▸ Set.insert_subset heJ hsub)))

end Chain

/-! ## General `p`-system chain charging -/

section Charging

variable {ι β : Type*} [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]

/-- Sorted charging: if each `o ∈ O` costs at most `d s` for every stage `s < σ o`, and at most
`p * t` elements have `σ o ≤ t`, then `∑ O c ≤ ∑ j < |O|, d (j / p)`. -/
private theorem sum_le_sum_range_card_div {O : Finset ι} {σ : ι → ℕ} {c : ι → β} {d : ℕ → β}
    {p : ℕ} (hc : ∀ o ∈ O, ∀ s < σ o, c o ≤ d s)
    (hcount : ∀ t, (O.filter fun o => σ o ≤ t).card ≤ p * t) :
    ∑ o ∈ O, c o ≤ ∑ j ∈ Finset.range O.card, d (j / p) := by
  classical
  induction O using Finset.induction_on_max_value σ with
  | empty => simp
  | insert a s has hmax ih =>
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has, Finset.sum_range_succ,
      add_comm (c a)]
    refine add_le_add (ih (fun o ho => hc o (Finset.mem_insert_of_mem ho)) fun t =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a s))).trans
        (hcount t)) (hc a (Finset.mem_insert_self a s) _ ?_)
    by_contra hge
    have h1 := hcount (s.card / p)
    rw [Finset.filter_true_of_mem fun o ho => by
      rcases Finset.mem_insert.mp ho with rfl | ho
      · omega
      · exact (hmax o ho).trans (by omega), Finset.card_insert_of_notMem has] at h1
    have := Nat.mul_div_le s.card p
    omega

/-- Charging with stages bounded by `N`: `∑ O c ≤ p • ∑ s < N, d s` for nonnegative `d`. -/
private theorem sum_le_nsmul_sum_range {O : Finset ι} {σ : ι → ℕ} {c : ι → β} {d : ℕ → β}
    {p N : ℕ} (hd : ∀ s, 0 ≤ d s) (hσ : ∀ o ∈ O, σ o ≤ N)
    (hc : ∀ o ∈ O, ∀ s < σ o, c o ≤ d s)
    (hcount : ∀ t, (O.filter fun o => σ o ≤ t).card ≤ p * t) :
    ∑ o ∈ O, c o ≤ p • ∑ s ∈ Finset.range N, d s := by
  have hON : O.card ≤ p * N := by simpa only [Finset.filter_true_of_mem hσ] using hcount N
  calc ∑ o ∈ O, c o ≤ ∑ j ∈ Finset.range O.card, d (j / p) := sum_le_sum_range_card_div hc hcount
    _ ≤ ∑ j ∈ Finset.range (p * N), d (j / p) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hON) fun _ _ _ => hd _
    _ = p • ∑ s ∈ Finset.range N, d s := Finset.sum_range_mul_div d N p

/-- **General chain-level charging for `p`-systems** ([CalinescuChekuriPalVondrak2011],
Appendix B). Let `indep` be a `p`-system, `S : ℕ → Finset α` a monotone chain of independent sets
with `S 0 = ∅` and `(S t).card ≤ t`, `O` an independent set whose elements are all selected or
blocked by round `n`, and `f` monotone. If each `o ∈ O` costs at most `f (S (t + 1)) - f (S t)`
in every round `t < n` where `o` is still feasible, then `∑ o ∈ O, c o ≤ p • (f (S n) - f ∅)`. -/
theorem sum_le_nsmul_sub_of_pSystem_chain {α : Type*} [DecidableEq α]
    {indep : Finset α → Prop} {p : ℕ} (hsys : IsPSystem indep p)
    {S : ℕ → Finset α} (hS0 : S 0 = ∅) (hSmono : Monotone S)
    (hSindep : ∀ t, indep (S t)) (hScard : ∀ t, (S t).card ≤ t) {n : ℕ} {O : Finset α}
    (hO : indep O) (hmax : ∀ o ∈ O, o ∈ S n ∨ ¬ indep (insert o (S n)))
    {f : Finset α → β} (hfmono : Monotone f) {c : α → β}
    (hc : ∀ o ∈ O, ∀ t < n, o ∉ S t → indep (insert o (S t)) →
      c o ≤ f (S (t + 1)) - f (S t)) :
    ∑ o ∈ O, c o ≤ p • (f (S n) - f ∅) := by
  classical
  let P (o : α) (t : ℕ) : Prop := o ∈ S t ∨ ¬ indep (insert o (S t))
  have hPmono {o s t} (hst : s ≤ t) (hPs : P o s) : P o t := by
    have hsub := hSmono hst
    refine or_iff_not_imp_left.mpr fun hot =>
      hPs.elim (fun hos => absurd (hsub hos) hot) fun hnot hind' =>
        hnot (hsys.indep_of_subset hind' (Finset.insert_subset_insert o hsub))
  have hex (o) : ∃ t, o ∈ O → P o t := ⟨n, hmax o⟩
  let σ (o : α) : ℕ := Nat.find (hex o)
  simpa only [Finset.sum_range_sub (fun s => f (S s)), hS0] using
    sum_le_nsmul_sum_range (O := O) (σ := σ) (c := c) (p := p) (N := n)
      (d := fun s => f (S (s + 1)) - f (S s))
      (fun s => sub_nonneg.mpr (hfmono (hSmono (Nat.le_succ s))))
      (fun o _ => Nat.find_min' (hex o) (hmax o))
      (fun o ho s hs => by
        have hnot : ¬ P o s := fun hPs => Nat.find_min (hex o) hs fun _ => hPs
        simp only [P, not_or, not_not] at hnot
        exact hc o ho s (hs.trans_le (Nat.find_min' (hex o) (hmax o))) hnot.1 hnot.2)
      fun t => (hsys.card_le_mul_card_of_blocked (hSindep t)
        (hsys.indep_of_subset hO (Finset.filter_subset _ O)) fun o ho hoS hind => by
          obtain ⟨hoO, hσt⟩ := Finset.mem_filter.mp ho
          exact (hPmono hσt (Nat.find_spec (hex o) hoO)).elim hoS fun h => h hind).trans
        (Nat.mul_le_mul_left p (hScard t))

/-- Chain-level charging instantiated for `approxMatroidGreedyChain`. -/
theorem sum_le_nsmul_sub_of_approxMatroidGreedyChain {α : Type*} [DecidableEq α]
    {choose : Finset α → α → List α → α} (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs)
    {f : Finset α → β} {indep : Finset α → Bool} {p : ℕ} (hmono : Monotone f)
    (hsys : IsPSystem (fun S => indep S = true) p) {u : List α} {O : Finset α}
    (hO : indep O = true) (hOu : O ⊆ u.toFinset) {c : α → β}
    (hc : ∀ o ∈ O, ∀ t < u.toFinset.card, o ∉ approxMatroidGreedyChain choose indep u t →
      indep (insert o (approxMatroidGreedyChain choose indep u t)) = true →
      c o ≤ f (approxMatroidGreedyChain choose indep u (t + 1)) -
        f (approxMatroidGreedyChain choose indep u t)) :
    ∑ o ∈ O, c o ≤
      p • (f (approxMatroidGreedyChain choose indep u u.toFinset.card) - f ∅) :=
  sum_le_nsmul_sub_of_pSystem_chain hsys rfl (monotone_approxMatroidGreedyChain hmem indep u)
    (indep_approxMatroidGreedyChain hmem hsys.indep_empty u)
    (card_approxMatroidGreedyChain_le hmem indep u) hO
    (fun o ho => or_iff_not_imp_left.mpr fun hoS hind => List.eq_nil_iff_forall_not_mem.mp
      (feasibleCandidates_approxMatroidGreedyChain_card_eq_nil hmem indep u) o
      (mem_feasibleCandidates.mpr ⟨List.mem_toFinset.mp (hOu ho), hoS, hind⟩))
    hmono hc

end Charging

/-! ## `α / (p + α)` approximation guarantees -/

section Approximation

variable {α β : Type*} [DecidableEq α]

/-- **`α / (p + α)` Greedy Bound over `p`-Systems** (ring form;
[CalinescuChekuriPalVondrak2011], Appendix B; [FisherNemhauserWolsey1978]).
If `indep` is a `p`-system, `f` is monotone submodular, and in every independent state `S` the
selector `choose` returns a feasible element whose marginal gain is at least `α` times that of
every feasible candidate (`0 ≤ α`), then
`α * f O + (p : β) * f ∅ ≤ ((p : β) + α) * f (approxMatroidGreedy choose indep xs)`. -/
theorem mul_add_natCast_mul_le_approxMatroidGreedy
    [CommRing β] [LinearOrder β] [IsStrictOrderedRing β]
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f)
    {indep : Finset α → Bool} {p : ℕ} (hsys : IsPSystem (fun S => indep S = true) p)
    {choose : Finset α → α → List α → α} (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs)
    {r : β} (hr : 0 ≤ r)
    (happrox : ∀ S c₀ cs, indep S = true →
      (∀ x ∈ c₀ :: cs, x ∉ S ∧ indep (insert x S) = true) →
      ∀ x ∈ c₀ :: cs, r * marginalGain f S x ≤ marginalGain f S (choose S c₀ cs))
    {xs : List α} {O : Finset α} (hO : indep O = true) (hOxs : O ⊆ xs.toFinset) :
    r * f O + (p : β) * f ∅ ≤ ((p : β) + r) * f (approxMatroidGreedy choose indep xs) := by
  set u := xs.eraseDups
  rw [approxMatroidGreedy_eq_chain, List.length_eraseDups, ← List.toFinset_eraseDups]
  set G := approxMatroidGreedyChain choose indep u u.toFinset.card
  have hOu : O \ G ⊆ u.toFinset := by
    simpa only [u, List.toFinset_eraseDups] using Finset.sdiff_subset.trans hOxs
  have hcharge : ∑ o ∈ O \ G, r * marginalGain f G o ≤ p • (f G - f ∅) := by
    refine sum_le_nsmul_sub_of_approxMatroidGreedyChain hmem hmono hsys
      (hsys.indep_of_subset hO Finset.sdiff_subset) hOu fun o ho t ht hoS hind => ?_
    set St := approxMatroidGreedyChain choose indep u t
    have hfeas : o ∈ feasibleCandidates indep u St :=
      mem_feasibleCandidates.mpr ⟨List.mem_toFinset.mp (hOu ho), hoS, hind⟩
    have hstep : r * marginalGain f St o ≤
        f (approxMatroidGreedyChain choose indep u (t + 1)) - f St := by
      rw [approxMatroidGreedyChain_succ]
      unfold approxMatroidGreedyStep
      rcases hc : feasibleCandidates indep u St with _ | ⟨c₀, cs⟩
      · simp [hc] at hfeas
      · rw [hc] at hfeas
        simp only [Option.getD_some]
        exact happrox St c₀ cs (indep_approxMatroidGreedyChain hmem hsys.indep_empty u t)
          (fun x hx => by
            have hxf := mem_feasibleCandidates.mp (hc ▸ hx)
            exact ⟨hxf.2.1, hxf.2.2⟩) o hfeas
    exact (mul_le_mul_of_nonneg_left
      (hf.marginalGain_le_of_monotone hmono o
        (monotone_approxMatroidGreedyChain hmem indep u ht.le)) hr).trans hstep
  have hmain : r * (f O - f G) ≤ (p : β) * (f G - f ∅) := by
    calc r * (f O - f G)
        ≤ r * ∑ o ∈ O \ G, marginalGain f G o :=
          mul_le_mul_of_nonneg_left (hf.sub_le_sum_marginalGain_of_monotone hmono G O) hr
      _ = ∑ o ∈ O \ G, r * marginalGain f G o := Finset.mul_sum ..
      _ ≤ p • (f G - f ∅) := hcharge
      _ = (p : β) * (f G - f ∅) := nsmul_eq_mul p _
  linarith

/-- **`α / (p + α)` Greedy Bound over `p`-Systems**, ordered-field form
([CalinescuChekuriPalVondrak2011], Appendix B; [FisherNemhauserWolsey1978]): when `0 < r` and
`0 ≤ f ∅`, `(r / ((p : β) + r)) * f O ≤ f (approxMatroidGreedy choose indep xs)`. -/
theorem div_add_mul_le_approxMatroidGreedy
    [Field β] [LinearOrder β] [IsStrictOrderedRing β]
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {indep : Finset α → Bool} {p : ℕ} (hsys : IsPSystem (fun S => indep S = true) p)
    {choose : Finset α → α → List α → α} (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs)
    {r : β} (hr : 0 < r)
    (happrox : ∀ S c₀ cs, indep S = true →
      (∀ x ∈ c₀ :: cs, x ∉ S ∧ indep (insert x S) = true) →
      ∀ x ∈ c₀ :: cs, r * marginalGain f S x ≤ marginalGain f S (choose S c₀ cs))
    {xs : List α} {O : Finset α} (hO : indep O = true) (hOxs : O ⊆ xs.toFinset) :
    (r / ((p : β) + r)) * f O ≤ f (approxMatroidGreedy choose indep xs) := by
  have h := mul_add_natCast_mul_le_approxMatroidGreedy hf hmono hsys hmem hr.le happrox hO hOxs
  have hden : (0 : β) < (p : β) + r := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hpf0 : (0 : β) ≤ (p : β) * f ∅ := mul_nonneg (Nat.cast_nonneg p) hf0
  linarith

/-- **`α / (1 + α)` bound over a matroid** (the `p = 1` case). -/
theorem div_add_mul_le_approxMatroidGreedy_of_matroid
    [Field β] [LinearOrder β] [IsStrictOrderedRing β]
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {M : Matroid α} {indep : Finset α → Bool}
    (hM : ∀ S : Finset α, indep S = true ↔ M.Indep (S : Set α))
    {choose : Finset α → α → List α → α} (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs)
    {r : β} (hr : 0 < r)
    (happrox : ∀ S c₀ cs, indep S = true →
      (∀ x ∈ c₀ :: cs, x ∉ S ∧ indep (insert x S) = true) →
      ∀ x ∈ c₀ :: cs, r * marginalGain f S x ≤ marginalGain f S (choose S c₀ cs))
    {xs : List α} {O : Finset α} (hO : M.Indep (O : Set α)) (hOxs : O ⊆ xs.toFinset) :
    (r / (1 + r)) * f O ≤ f (approxMatroidGreedy choose indep xs) := by
  simpa using div_add_mul_le_approxMatroidGreedy hf hmono hf0
    ((isPSystem_matroid M).of_iff hM) hmem hr happrox ((hM O).mpr hO) hOxs

/-- **`α / (k + α)` bound over an intersection of `k ≥ 1` matroids** (`k = Fintype.card ι`). -/
theorem div_add_mul_le_approxMatroidGreedy_of_iInter_matroid
    [Field β] [LinearOrder β] [IsStrictOrderedRing β]
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {ι : Type*} [Fintype ι] [Nonempty ι] {M : ι → Matroid α} {indep : Finset α → Bool}
    (hM : ∀ S : Finset α, indep S = true ↔ ∀ i, (M i).Indep (S : Set α))
    {choose : Finset α → α → List α → α} (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs)
    {r : β} (hr : 0 < r)
    (happrox : ∀ S c₀ cs, indep S = true →
      (∀ x ∈ c₀ :: cs, x ∉ S ∧ indep (insert x S) = true) →
      ∀ x ∈ c₀ :: cs, r * marginalGain f S x ≤ marginalGain f S (choose S c₀ cs))
    {xs : List α} {O : Finset α} (hO : ∀ i, (M i).Indep (O : Set α)) (hOxs : O ⊆ xs.toFinset) :
    (r / ((Fintype.card ι : β) + r)) * f O ≤ f (approxMatroidGreedy choose indep xs) :=
  div_add_mul_le_approxMatroidGreedy hf hmono hf0
    ((isPSystem_iInter_matroid M).of_iff hM) hmem hr happrox ((hM O).mpr hO) hOxs

/-- **Approximate-oracle modular bound over `p`-systems**: for nonnegative weights `w`,
`r * ∑ x ∈ O, w x ≤ (p : β) * ∑ x ∈ G, w x`. -/
theorem mul_sum_le_natCast_mul_sum_approxMatroidGreedy
    [CommRing β] [LinearOrder β] [IsStrictOrderedRing β]
    {w : α → β} (hw : ∀ x, 0 ≤ w x) {indep : Finset α → Bool} {p : ℕ}
    (hsys : IsPSystem (fun S => indep S = true) p)
    {choose : Finset α → α → List α → α} (hmem : ∀ S c₀ cs, choose S c₀ cs ∈ c₀ :: cs)
    {r : β}
    (happrox : ∀ S c₀ cs, indep S = true →
      (∀ x ∈ c₀ :: cs, x ∉ S ∧ indep (insert x S) = true) →
      ∀ x ∈ c₀ :: cs, r * w x ≤ w (choose S c₀ cs))
    {xs : List α} {O : Finset α} (hO : indep O = true) (hOxs : O ⊆ xs.toFinset) :
    r * ∑ x ∈ O, w x ≤ (p : β) * ∑ x ∈ approxMatroidGreedy choose indep xs, w x := by
  have hOu : O ⊆ xs.eraseDups.toFinset := by simpa only [List.toFinset_eraseDups] using hOxs
  rw [approxMatroidGreedy_eq_chain, List.length_eraseDups, ← List.toFinset_eraseDups,
    Finset.mul_sum, ← nsmul_eq_mul]
  simpa only [modularSum, Finset.sum_empty, sub_zero] using
    sum_le_nsmul_sub_of_approxMatroidGreedyChain hmem (c := fun x => r * w x)
      (monotone_modularSum hw) hsys hO hOu fun o ho t _ hoS hind => by
        set St := approxMatroidGreedyChain choose indep xs.eraseDups t
        have hfeas : o ∈ feasibleCandidates indep xs.eraseDups St :=
          mem_feasibleCandidates.mpr ⟨List.mem_toFinset.mp (hOu ho), hoS, hind⟩
        rw [approxMatroidGreedyChain_succ]
        unfold approxMatroidGreedyStep
        rcases hc : feasibleCandidates indep xs.eraseDups St with _ | ⟨c₀, cs⟩
        · simp [hc] at hfeas
        · rw [hc] at hfeas
          have hcmem : choose St c₀ cs ∈ feasibleCandidates indep xs.eraseDups St :=
            hc ▸ hmem St c₀ cs
          have hcnot : choose St c₀ cs ∉ St := (mem_feasibleCandidates.mp hcmem).2.1
          change r * w o ≤ modularSum w (insert (choose St c₀ cs) St) - modularSum w St
          rw [modularSum, modularSum, Finset.sum_insert hcnot, add_sub_cancel_right]
          exact happrox St c₀ cs
            (indep_approxMatroidGreedyChain hmem hsys.indep_empty xs.eraseDups t)
            (fun x hx => by
              have hxf := mem_feasibleCandidates.mp (hc ▸ hx)
              exact ⟨hxf.2.1, hxf.2.2⟩) o hfeas

private theorem chooseByMarginalGain_approx [CommRing β] [LinearOrder β]
    {f : Finset α → β} {indep : Finset α → Bool} {gain : Finset α → α → β} {r : β}
    (hlo : ∀ S c, indep S = true → c ∉ S → indep (insert c S) = true →
      r * marginalGain f S c ≤ gain S c)
    (hhi : ∀ S c, indep S = true → c ∉ S → indep (insert c S) = true →
      gain S c ≤ marginalGain f S c)
    (S : Finset α) (c₀ : α) (cs : List α) (hS : indep S = true)
    (hfeas : ∀ x ∈ c₀ :: cs, x ∉ S ∧ indep (insert x S) = true) :
    ∀ x ∈ c₀ :: cs, r * marginalGain f S x ≤
      marginalGain f S (chooseByMarginalGain gain S c₀ cs) := by
  intro x hx
  have hcmem := chooseByMarginalGain_mem gain S c₀ cs
  have hx_f := hfeas x hx
  have hc_f := hfeas _ hcmem
  exact (hlo S x hS hx_f.1 hx_f.2).trans
    ((le_gain_chooseByMarginalGain gain S c₀ cs hx).trans (hhi S _ hS hc_f.1 hc_f.2))

/-- **`α / (p + α)` Bound for a Pointwise Approximate Marginal-Gain Oracle** (ring form):
if `r * marginalGain f S c ≤ gain S c ≤ marginalGain f S c` for every feasible `c ∉ S` at
independent `S`, then `marginalGainMatroidGreedy gain indep xs` achieves
`r * f O + (p : β) * f ∅ ≤ ((p : β) + r) * f G`. -/
theorem mul_add_natCast_mul_le_marginalGainMatroidGreedy
    [CommRing β] [LinearOrder β] [IsStrictOrderedRing β]
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f)
    {indep : Finset α → Bool} {p : ℕ} (hsys : IsPSystem (fun S => indep S = true) p)
    {gain : Finset α → α → β} {r : β} (hr : 0 ≤ r)
    (hlo : ∀ S c, indep S = true → c ∉ S → indep (insert c S) = true →
      r * marginalGain f S c ≤ gain S c)
    (hhi : ∀ S c, indep S = true → c ∉ S → indep (insert c S) = true →
      gain S c ≤ marginalGain f S c)
    {xs : List α} {O : Finset α} (hO : indep O = true) (hOxs : O ⊆ xs.toFinset) :
    r * f O + (p : β) * f ∅ ≤ ((p : β) + r) * f (marginalGainMatroidGreedy gain indep xs) :=
  mul_add_natCast_mul_le_approxMatroidGreedy hf hmono hsys (chooseByMarginalGain_mem gain) hr
    (chooseByMarginalGain_approx hlo hhi) hO hOxs

/-- **`α / (p + α)` Bound for a Pointwise Approximate Marginal-Gain Oracle**, ordered-field form:
`(r / ((p : β) + r)) * f O ≤ f (marginalGainMatroidGreedy gain indep xs)` when `0 < r` and
`0 ≤ f ∅`. -/
theorem div_add_mul_le_marginalGainMatroidGreedy
    [Field β] [LinearOrder β] [IsStrictOrderedRing β]
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {indep : Finset α → Bool} {p : ℕ} (hsys : IsPSystem (fun S => indep S = true) p)
    {gain : Finset α → α → β} {r : β} (hr : 0 < r)
    (hlo : ∀ S c, indep S = true → c ∉ S → indep (insert c S) = true →
      r * marginalGain f S c ≤ gain S c)
    (hhi : ∀ S c, indep S = true → c ∉ S → indep (insert c S) = true →
      gain S c ≤ marginalGain f S c)
    {xs : List α} {O : Finset α} (hO : indep O = true) (hOxs : O ⊆ xs.toFinset) :
    (r / ((p : β) + r)) * f O ≤ f (marginalGainMatroidGreedy gain indep xs) :=
  div_add_mul_le_approxMatroidGreedy hf hmono hf0 hsys (chooseByMarginalGain_mem gain) hr
    (chooseByMarginalGain_approx hlo hhi) hO hOxs

end Approximation

end Cslib.Algorithms.Lean.Submodular
