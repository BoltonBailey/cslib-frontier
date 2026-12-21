/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Cslib.Foundations.Control.Monad.IsMonadHom
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Tactic.FinsetCard

/-!
# Greedy Cardinality-Constrained Submodular Maximization

This module formalizes the Nemhauser–Wolsey–Fisher greedy algorithm for maximizing a monotone
submodular set function `f : Finset α → β` over a finite ground list `xs : List α` subject to a
cardinality constraint `|S| ≤ k` ([NemhauserWolseyFisher1978], Section 4, Theorem 4.2), together
with its exact `1 - (1 - 1/k)^k` tightness family for every budget `k ≥ 1`
([NemhauserWolsey1978], Section 3; [NemhauserWolseyFisher1978], Section 4, Theorem 4.1(c) and
Theorem 4.2, pp. 280–283).

## Algorithm design

1. First-occurrence deduplication `xs.eraseDups` (core `List.eraseDups`) produces the ordered list
   `u` of distinct ground elements once upfront (`u.length = xs.toFinset.card`).
2. Each greedy round filters `u` to candidates `c ∉ S`. If none remain, `S` is returned unchanged
   with zero oracle evaluations. Otherwise, maximizing `marginalGain f S c = f (insert c S) - f S`
   for fixed `S` is equivalent to maximizing `f (insert c S)`, so the algorithm needs only
   `[DecidableEq α] [LinearOrder β]` (no subtraction in the algorithm itself) and breaks ties in
   favor of earlier candidates (`bestVal < v`).
3. Monadic (`submodularGreedyM`) and pure (`submodularGreedy`) presentations are connected by
   `@[simp]` `pure`/`Id.run` lemmas and `@[grind .] IsMonadHom` naturality bridges so the same
   correctness and approximation theorems transfer directly to the `FreeM (ValueQuery α β)` query
   tree.

## Main definitions

* `Cslib.Algorithms.Lean.Submodular.submodularGreedyM`,
  `Cslib.Algorithms.Lean.Submodular.submodularGreedy`: monadic and pure `k`-step greedy algorithms.
* `Cslib.Algorithms.Lean.Submodular.tightCandidates`,
  `Cslib.Algorithms.Lean.Submodular.tightObjective`,
  `Cslib.Algorithms.Lean.Submodular.tightOpt`: the `2k`-element witness family showing exact
  tightness of `1 - (1 - 1/k)^k`.

## Main results

* `submodularGreedy_subset_toFinset`, `card_submodularGreedy_eq_min`, `card_submodularGreedy_le`:
  feasibility and exact output cardinality `min k xs.toFinset.card`.
* `one_sub_pow_mul_le_submodularGreedy_steps`, `one_sub_pow_mul_le_submodularGreedy`:
  `(1 - (1 - 1 / (k : β)) ^ m) * f OPT ≤ f (submodularGreedy f xs m)` over any
  `[Field β] [LinearOrder β] [IsStrictOrderedRing β]` (`ℚ`, `ℝ`, …).
* `one_sub_exp_neg_div_mul_le_submodularGreedy`, `one_sub_exp_neg_one_mul_le_submodularGreedy`:
  `(1 - Real.exp (-1)) * f OPT ≤ f (submodularGreedy f xs k)` over `ℝ` for every `k : ℕ`.
* `submodularGreedy_tightObjective_eq`, `exists_tight_submodularGreedy`: for every `k ≥ 1`, there
  exists a nonnegative monotone submodular objective on `2k` elements with `f ∅ = 0`, `f OPT = 1`
  (`|OPT| = k`), and `f (submodularGreedy f xs k) = 1 - (1 - 1 / (k : β)) ^ k`.

## References

* [NemhauserWolseyFisher1978] George L. Nemhauser, Laurence A. Wolsey, and Marshall L. Fisher,
  *An Analysis of Approximations for Maximizing Submodular Set Functions—I*, 1978.
* [NemhauserWolsey1978] George L. Nemhauser and Laurence A. Wolsey,
  *Best Algorithms for Approximating the Maximum of a Submodular Set Function*, 1978.
-/

public section

open Cslib (IsMonadHom)

namespace Cslib.Algorithms.Lean.Submodular

/-! ## Monadic and pure greedy algorithm -/

section Algorithm

/-- Pure left-to-right scan selecting the first candidate achieving the maximum of
`f (insert c S)`. -/
@[expose] def scanCandidates {α : Type*} {β : Type*} [DecidableEq α] [LinearOrder β]
    (f : Finset α → β) (S : Finset α) (best : α) (bestVal : β) : List α → α × β
  | [] => (best, bestVal)
  | c :: cs =>
    let v := f (insert c S)
    if bestVal < v then
      scanCandidates f S c v cs
    else
      scanCandidates f S best bestVal cs

/-- One pure greedy round over distinct ground list `u`: inserts the remaining element `c ∉ S`
maximizing `f (insert c S)` (breaking ties toward earlier elements of `u`), or returns `S` if no
candidate remains. -/
@[expose] def submodularGreedyStep {α : Type*} {β : Type*} [DecidableEq α] [LinearOrder β]
    (f : Finset α → β) (u : List α) (S : Finset α) : Finset α :=
  match u.filter (· ∉ S) with
  | [] => S
  | c₀ :: cs => insert (scanCandidates f S c₀ (f (insert c₀ S)) cs).1 S

/-- Tail-recursive `k`-step pure greedy loop over deduplicated ground list `u`. -/
@[expose] def submodularGreedyLoop {α : Type*} {β : Type*} [DecidableEq α] [LinearOrder β]
    (f : Finset α → β) (u : List α) : ℕ → Finset α → Finset α
  | 0, S => S
  | k + 1, S => submodularGreedyLoop f u k (submodularGreedyStep f u S)

/-- Pure `k`-step Nemhauser–Wolsey–Fisher greedy algorithm on ground list `xs`. -/
@[expose] def submodularGreedy {α : Type*} {β : Type*} [DecidableEq α] [LinearOrder β]
    (f : Finset α → β) (xs : List α) (k : ℕ) : Finset α :=
  submodularGreedyLoop f xs.eraseDups k ∅

/-- Monadic left-to-right scan evaluating `evalSet (insert c S)` once per candidate in `cs`. -/
@[expose] def scanCandidatesM {α : Type} {β : Type} {m : Type → Type*} [Monad m]
    [DecidableEq α] [LinearOrder β]
    (evalSet : Finset α → m β) (S : Finset α) (best : α) (bestVal : β) : List α → m (α × β)
  | [] => return (best, bestVal)
  | c :: cs => do
    let v ← evalSet (insert c S)
    if bestVal < v then
      scanCandidatesM evalSet S c v cs
    else
      scanCandidatesM evalSet S best bestVal cs

/-- One monadic greedy round over deduplicated ground list `u`. -/
@[expose] def submodularGreedyStepM {α : Type} {β : Type} {m : Type → Type*} [Monad m]
    [DecidableEq α] [LinearOrder β]
    (evalSet : Finset α → m β) (u : List α) (S : Finset α) : m (Finset α) :=
  match u.filter (· ∉ S) with
  | [] => return S
  | c₀ :: cs => do
    let v₀ ← evalSet (insert c₀ S)
    let p ← scanCandidatesM evalSet S c₀ v₀ cs
    return insert p.1 S

/-- Monadic `k`-step greedy loop over deduplicated ground list `u`. -/
@[expose] def submodularGreedyLoopM {α : Type} {β : Type} {m : Type → Type*} [Monad m]
    [DecidableEq α] [LinearOrder β]
    (evalSet : Finset α → m β) (u : List α) : ℕ → Finset α → m (Finset α)
  | 0, S => return S
  | k + 1, S => do
    let S' ← submodularGreedyStepM evalSet u S
    submodularGreedyLoopM evalSet u k S'

/-- Monadic `k`-step Nemhauser–Wolsey–Fisher greedy algorithm with value-oracle callback
`evalSet : Finset α → m β`. -/
@[expose] def submodularGreedyM {α : Type} {β : Type} {m : Type → Type*} [Monad m]
    [DecidableEq α] [LinearOrder β]
    (evalSet : Finset α → m β) (xs : List α) (k : ℕ) : m (Finset α) :=
  submodularGreedyLoopM evalSet xs.eraseDups k ∅

/-! ### Monad homomorphism and `pure`/`Id.run` bridges -/

section Bridges

variable {α : Type} {β : Type} [DecidableEq α] [LinearOrder β]
  {m : Type → Type*} {n : Type → Type*} [Monad m] [Monad n]

@[simp] theorem scanCandidatesM_pure [LawfulMonad m]
    (f : Finset α → β) (S : Finset α) (best : α) (bestVal : β) (cs : List α) :
    scanCandidatesM (fun T => (pure (f T) : m β)) S best bestVal cs =
      pure (scanCandidates f S best bestVal cs) := by
  induction cs generalizing best bestVal <;>
    simp [scanCandidatesM, scanCandidates, apply_ite pure, *]

@[simp] theorem submodularGreedyStepM_pure [LawfulMonad m]
    (f : Finset α → β) (u : List α) (S : Finset α) :
    submodularGreedyStepM (fun T => (pure (f T) : m β)) u S =
      pure (submodularGreedyStep f u S) := by
  unfold submodularGreedyStepM submodularGreedyStep
  cases u.filter (· ∉ S) <;> simp [scanCandidatesM_pure]

@[simp] theorem submodularGreedyLoopM_pure [LawfulMonad m]
    (f : Finset α → β) (u : List α) (k : ℕ) (S : Finset α) :
    submodularGreedyLoopM (fun T => (pure (f T) : m β)) u k S =
      pure (submodularGreedyLoop f u k S) := by
  induction k generalizing S <;>
    simp [submodularGreedyLoopM, submodularGreedyLoop, submodularGreedyStepM_pure, *]

@[simp] theorem submodularGreedyM_pure [LawfulMonad m]
    (f : Finset α → β) (xs : List α) (k : ℕ) :
    submodularGreedyM (fun T => (pure (f T) : m β)) xs k =
      pure (submodularGreedy f xs k) :=
  submodularGreedyLoopM_pure f xs.eraseDups k ∅

@[simp] theorem idRun_submodularGreedyM
    (evalSet : Finset α → Id β) (xs : List α) (k : ℕ) :
    Id.run (submodularGreedyM evalSet xs k) =
      submodularGreedy (fun T => Id.run (evalSet T)) xs k :=
  submodularGreedyM_pure (m := Id) (fun T => Id.run (evalSet T)) xs k

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_scanCandidatesM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (S : Finset α) (best : α) (bestVal : β) (cs : List α) :
    φ (scanCandidatesM evalSet S best bestVal cs) =
      scanCandidatesM (fun T => φ (evalSet T)) S best bestVal cs := by
  induction cs generalizing best bestVal <;>
    simp [scanCandidatesM, hφ.map_pure, hφ.map_bind, apply_ite φ, *]

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_submodularGreedyStepM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (u : List α) (S : Finset α) :
    φ (submodularGreedyStepM evalSet u S) =
      submodularGreedyStepM (fun T => φ (evalSet T)) u S := by
  unfold submodularGreedyStepM
  cases u.filter (· ∉ S) <;>
    simp [hφ.map_pure, hφ.map_bind, hφ.map_scanCandidatesM]

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_submodularGreedyLoopM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (u : List α) (k : ℕ) (S : Finset α) :
    φ (submodularGreedyLoopM evalSet u k S) =
      submodularGreedyLoopM (fun T => φ (evalSet T)) u k S := by
  induction k generalizing S <;>
    simp [submodularGreedyLoopM, hφ.map_pure, hφ.map_bind, hφ.map_submodularGreedyStepM, *]

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_submodularGreedyM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (xs : List α) (k : ℕ) :
    φ (submodularGreedyM evalSet xs k) =
      submodularGreedyM (fun T => φ (evalSet T)) xs k :=
  hφ.map_submodularGreedyLoopM evalSet xs.eraseDups k ∅

end Bridges

end Algorithm

/-! ## Scan invariants, feasibility, and exact output cardinality -/

section Feasibility

variable {α : Type*} {β : Type*} [DecidableEq α] [LinearOrder β]

private theorem scanCandidates_spec (f : Finset α → β) (S : Finset α)
    (best : α) (bestVal : β) (cs : List α) :
    let r := scanCandidates f S best bestVal cs
    (bestVal = f (insert best S) → r.2 = f (insert r.1 S)) ∧
      r.1 ∈ best :: cs ∧ bestVal ≤ r.2 ∧ ∀ x ∈ cs, f (insert x S) ≤ r.2 := by
  induction cs generalizing best bestVal with
  | nil => exact ⟨id, .head _, le_rfl, fun _ h => nomatch h⟩
  | cons c cs ih =>
    dsimp only [scanCandidates]
    split_ifs with hlt
    · obtain ⟨hsnd, hmem, hle, hall⟩ := ih c (f (insert c S))
      exact ⟨fun _ => hsnd rfl, .tail _ hmem, hlt.le.trans hle,
        List.forall_mem_cons.mpr ⟨hle, hall⟩⟩
    · obtain ⟨hsnd, hmem, hle, hall⟩ := ih best bestVal
      exact ⟨hsnd, (List.mem_cons.mp hmem).elim (List.mem_cons.mpr ∘ .inl)
          (List.mem_cons_of_mem _ ∘ List.mem_cons_of_mem _),
        hle, List.forall_mem_cons.mpr ⟨(not_lt.mp hlt).trans hle, hall⟩⟩

theorem scanCandidates_snd_eq (f : Finset α → β) (S : Finset α)
    {best : α} {bestVal : β} (hval : bestVal = f (insert best S)) (cs : List α) :
    (scanCandidates f S best bestVal cs).2 =
      f (insert (scanCandidates f S best bestVal cs).1 S) :=
  (scanCandidates_spec f S best bestVal cs).1 hval

theorem scanCandidates_fst_mem (f : Finset α → β) (S : Finset α)
    (best : α) (bestVal : β) (cs : List α) :
    (scanCandidates f S best bestVal cs).1 ∈ best :: cs :=
  (scanCandidates_spec f S best bestVal cs).2.1

theorem le_scanCandidates_snd (f : Finset α → β) (S : Finset α)
    (best : α) (bestVal : β) (cs : List α) :
    bestVal ≤ (scanCandidates f S best bestVal cs).2 :=
  (scanCandidates_spec f S best bestVal cs).2.2.1

theorem forall_le_scanCandidates_snd (f : Finset α → β) (S : Finset α)
    (best : α) (bestVal : β) (cs : List α) :
    ∀ x ∈ cs, f (insert x S) ≤ (scanCandidates f S best bestVal cs).2 :=
  (scanCandidates_spec f S best bestVal cs).2.2.2

theorem scanCandidates_eq_of_forall_le (f : Finset α → β) (S : Finset α)
    (best : α) (bestVal : β) {cs : List α}
    (h : ∀ c ∈ cs, f (insert c S) ≤ bestVal) :
    scanCandidates f S best bestVal cs = (best, bestVal) := by
  induction cs <;> simp_all [scanCandidates, not_lt_of_ge]

@[simp] theorem submodularGreedyLoop_zero (f : Finset α → β) (u : List α) (S : Finset α) :
    submodularGreedyLoop f u 0 S = S := rfl

theorem submodularGreedyLoop_succ_right (f : Finset α → β) (u : List α) (m : ℕ) (S : Finset α) :
    submodularGreedyLoop f u (m + 1) S =
      submodularGreedyStep f u (submodularGreedyLoop f u m S) := by
  fun_induction submodularGreedyLoop f u m S <;> simp_all [submodularGreedyLoop]

@[simp] theorem submodularGreedy_zero (f : Finset α → β) (xs : List α) :
    submodularGreedy f xs 0 = ∅ := rfl

theorem submodularGreedy_succ (f : Finset α → β) (xs : List α) (m : ℕ) :
    submodularGreedy f xs (m + 1) =
      submodularGreedyStep f xs.eraseDups (submodularGreedy f xs m) :=
  submodularGreedyLoop_succ_right f xs.eraseDups m ∅

theorem subset_submodularGreedyStep (f : Finset α → β) (u : List α) (S : Finset α) :
    S ⊆ submodularGreedyStep f u S := by
  unfold submodularGreedyStep
  cases u.filter (· ∉ S) <;> simp [Finset.subset_insert]

/-- A greedy round either finds every element of `u` already in `S` and returns `S`, or inserts
some `x ∈ u` with `x ∉ S`. -/
theorem submodularGreedyStep_eq_or (f : Finset α → β) (u : List α) (S : Finset α) :
    (∀ x ∈ u, x ∈ S) ∧ submodularGreedyStep f u S = S ∨
      ∃ x ∈ u, x ∉ S ∧ submodularGreedyStep f u S = insert x S := by
  unfold submodularGreedyStep
  rcases hfilt : u.filter (· ∉ S) with _ | ⟨c₀, cs⟩
  · exact .inl ⟨fun x hx => by simpa using List.filter_eq_nil_iff.mp hfilt x hx, rfl⟩
  · have hmem := List.mem_filter.mp (hfilt ▸ scanCandidates_fst_mem f S c₀ (f (insert c₀ S)) cs)
    exact .inr ⟨_, hmem.1, of_decide_eq_true hmem.2, rfl⟩

theorem submodularGreedyStep_subset_toFinset (f : Finset α → β) {u : List α} {S : Finset α}
    (hS : S ⊆ u.toFinset) :
    submodularGreedyStep f u S ⊆ u.toFinset := by
  rcases submodularGreedyStep_eq_or f u S with ⟨-, heq⟩ | ⟨x, hxu, -, heq⟩ <;>
    simp_all [Finset.insert_subset]

theorem submodularGreedyStep_max (f : Finset α → β) (u : List α) (S : Finset α)
    {x : α} (hxu : x ∈ u) (hxS : x ∉ S) :
    f (insert x S) ≤ f (submodularGreedyStep f u S) := by
  unfold submodularGreedyStep
  rcases hfilt : u.filter (· ∉ S) with _ | ⟨c₀, cs⟩
  · exact absurd (List.mem_filter.mpr ⟨hxu, decide_eq_true hxS⟩) (hfilt ▸ List.not_mem_nil)
  · rw [← scanCandidates_snd_eq f S rfl cs]
    exact (List.mem_cons.mp (hfilt ▸ List.mem_filter.mpr ⟨hxu, decide_eq_true hxS⟩)).elim
      (fun (h : x = c₀) => h.symm ▸ le_scanCandidates_snd f S c₀ _ cs)
      (forall_le_scanCandidates_snd f S c₀ _ cs x)

theorem submodularGreedy_subset_toFinset (f : Finset α → β) (xs : List α) (k : ℕ) :
    submodularGreedy f xs k ⊆ xs.toFinset := by
  rw [← List.toFinset_eraseDups xs]
  induction k with
  | zero => exact Finset.empty_subset _
  | succ m ih => exact submodularGreedy_succ f xs m ▸ submodularGreedyStep_subset_toFinset f ih

theorem mem_of_mem_submodularGreedy {f : Finset α → β} {xs : List α} {k : ℕ} {x : α}
    (hx : x ∈ submodularGreedy f xs k) : x ∈ xs :=
  List.mem_toFinset.mp (submodularGreedy_subset_toFinset f xs k hx)

theorem card_submodularGreedy_eq_min (f : Finset α → β) (xs : List α) (k : ℕ) :
    (submodularGreedy f xs k).card = min k xs.toFinset.card := by
  rw [← List.toFinset_eraseDups xs]
  induction k with
  | zero => simp
  | succ m ih =>
    have hS := List.toFinset_eraseDups xs ▸ submodularGreedy_subset_toFinset f xs m
    rw [submodularGreedy_succ]
    rcases submodularGreedyStep_eq_or f xs.eraseDups _ with ⟨hall, heq⟩ | ⟨x, hxu, hxS, heq⟩
    · have := congrArg Finset.card (hS.antisymm fun a ha => hall a (List.mem_toFinset.mp ha))
      rw [heq]
      omega
    · rw [heq]
      finset_card [List.mem_toFinset.mpr hxu]

theorem card_submodularGreedy_le (f : Finset α → β) (xs : List α) (k : ℕ) :
    (submodularGreedy f xs k).card ≤ k :=
  card_submodularGreedy_eq_min f xs k ▸ min_le_left k xs.toFinset.card

end Feasibility

/-! ## Nemhauser–Wolsey–Fisher `(1 - 1/e)` approximation guarantee -/

section Approximation

variable {α : Type*} {β : Type*} [DecidableEq α]
  [Field β] [LinearOrder β] [IsStrictOrderedRing β]

/-- Single-step residual contraction ([NemhauserWolseyFisher1978], Section 4): for any set `OPT` of
at most `k ≥ 1` elements drawn from `u`, one greedy step shrinks `f OPT - f S` by at least a factor
of `1 - 1 / (k : β)`. -/
theorem sub_submodularGreedyStep_le
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f)
    {u : List α} {k : ℕ} (hk : 0 < k)
    {OPT : Finset α} (hOPT_sub : OPT ⊆ u.toFinset) (hOPT_card : OPT.card ≤ k)
    (S : Finset α) :
    f OPT - f (submodularGreedyStep f u S) ≤ (1 - 1 / (k : β)) * (f OPT - f S) := by
  have hsum : f OPT - f S ≤ (k : β) * (f (submodularGreedyStep f u S) - f S) :=
    (hf.sub_le_sum_marginalGain_of_monotone hmono S OPT).trans <|
      (Finset.sum_le_card_nsmul _ _ _ fun x hx => sub_le_sub_right
        (submodularGreedyStep_max f u S (List.mem_toFinset.mp (hOPT_sub (Finset.mem_sdiff.mp hx).1))
          (Finset.mem_sdiff.mp hx).2) _).trans <|
        (nsmul_le_nsmul_left (sub_nonneg.mpr (hmono (subset_submodularGreedyStep f u S)))
          ((Finset.card_le_card Finset.sdiff_subset).trans hOPT_card)).trans_eq (nsmul_eq_mul k _)
  rw [one_sub_mul, one_div_mul_eq_div]
  linarith [(div_le_iff₀' (Nat.cast_pos.mpr hk : (0 : β) < k)).2 hsum]

/-- Residual gap bound after `m` greedy steps against any cardinality-`k` benchmark `OPT` (`k ≥ 1`):
`f OPT - f (submodularGreedy f xs m) ≤ (1 - 1 / (k : β)) ^ m * (f OPT - f ∅)`. -/
theorem sub_submodularGreedy_le_pow_mul
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f)
    {xs : List α} {k : ℕ} (hk : 0 < k) (m : ℕ)
    {OPT : Finset α} (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_card : OPT.card ≤ k) :
    f OPT - f (submodularGreedy f xs m) ≤
      (1 - 1 / (k : β)) ^ m * (f OPT - f ∅) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [submodularGreedy_succ, pow_succ', mul_assoc]
    exact (sub_submodularGreedyStep_le hf hmono hk (List.toFinset_eraseDups xs ▸ hOPT_sub)
      hOPT_card _).trans (mul_le_mul_of_nonneg_left ih (Nat.one_sub_one_div_cast_nonneg k))

/-- **Nemhauser–Wolsey–Fisher `m`-Step Approximation Guarantee** ([NemhauserWolseyFisher1978],
Section 4, Theorem 4.2): for monotone submodular `f` with `0 ≤ f ∅`, running `m` greedy steps
achieves at least `1 - (1 - 1 / (k : β)) ^ m` of any subset `OPT ⊆ xs.toFinset` with
`OPT.card ≤ k` (`0 < k`). -/
theorem one_sub_pow_mul_le_submodularGreedy_steps
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {xs : List α} {k : ℕ} (hk : 0 < k) (m : ℕ)
    {OPT : Finset α} (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_card : OPT.card ≤ k) :
    (1 - (1 - 1 / (k : β)) ^ m) * f OPT ≤ f (submodularGreedy f xs m) := by
  nlinarith [sub_submodularGreedy_le_pow_mul hf hmono hk m hOPT_sub hOPT_card,
    pow_nonneg (Nat.one_sub_one_div_cast_nonneg (α := β) k) m]

/-- **Nemhauser–Wolsey–Fisher Exact Algebraic Bound** ([NemhauserWolseyFisher1978], Theorem 4.2):
after `k ≥ 1` greedy steps, `(1 - (1 - 1 / (k : β)) ^ k) * f OPT ≤ f (submodularGreedy f xs k)`
for every `OPT ⊆ xs.toFinset` with `OPT.card ≤ k`. -/
theorem one_sub_pow_mul_le_submodularGreedy
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {xs : List α} {k : ℕ} (hk : 0 < k)
    {OPT : Finset α} (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_card : OPT.card ≤ k) :
    (1 - (1 - 1 / (k : β)) ^ k) * f OPT ≤ f (submodularGreedy f xs k) :=
  one_sub_pow_mul_le_submodularGreedy_steps hf hmono hf0 hk k hOPT_sub hOPT_card

end Approximation

section RealApproximation

variable {α : Type*} [DecidableEq α]

/-- Real `m`-step exponential approximation bound: running `m` greedy steps achieves at least
`(1 - Real.exp (-(m : ℝ) / (k : ℝ))) * f OPT` against any `OPT ⊆ xs.toFinset` with
`OPT.card ≤ k` (`0 < k`). -/
theorem one_sub_exp_neg_div_mul_le_submodularGreedy
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {xs : List α} {k : ℕ} (hk : 0 < k) (m : ℕ)
    {OPT : Finset α} (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_card : OPT.card ≤ k) :
    (1 - Real.exp (-(m : ℝ) / (k : ℝ))) * f OPT ≤ f (submodularGreedy f xs m) :=
  (mul_le_mul_of_nonneg_right (sub_le_sub_left
    ((neg_div (k : ℝ) (m : ℝ)).symm ▸ Real.one_sub_pow_le_exp
      (sub_nonneg.mp (Nat.one_sub_one_div_cast_nonneg k)) (mul_one_div (m : ℝ) k).ge) 1)
    (nonneg_of_empty_nonneg_of_monotone hf0 hmono OPT)).trans
    (one_sub_pow_mul_le_submodularGreedy_steps hf hmono hf0 hk m hOPT_sub hOPT_card)

/-- **Nemhauser–Wolsey–Fisher `(1 - 1/e)` Theorem** ([NemhauserWolseyFisher1978], Section 4,
Theorem 4.2): for every nonnegative monotone submodular function `f : Finset α → ℝ` (`0 ≤ f ∅`),
ground list `xs : List α`, budget `k : ℕ`, and feasible set `OPT ⊆ xs.toFinset` with
`OPT.card ≤ k`,
`(1 - Real.exp (-1)) * f OPT ≤ f (submodularGreedy f xs k)`. -/
theorem one_sub_exp_neg_one_mul_le_submodularGreedy
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    (xs : List α) (k : ℕ)
    {OPT : Finset α} (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_card : OPT.card ≤ k) :
    (1 - Real.exp (-1)) * f OPT ≤ f (submodularGreedy f xs k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hOPT_card), submodularGreedy_zero]
    exact mul_le_of_le_one_left hf0 (by linarith [Real.exp_pos (-1)])
  · have h := one_sub_exp_neg_div_mul_le_submodularGreedy hf hmono hf0 hk k hOPT_sub hOPT_card
    rwa [neg_div, div_self (Nat.cast_pos.mpr hk).ne'] at h

end RealApproximation

/-! ## Exact `1 - (1 - 1/k)^k` tightness family for every `k ≥ 1` -/

section Tightness

/-- Number of left-half elements `Sum.inl i` belonging to `S`. -/
def leftCount (k : ℕ) (S : Finset (Fin k ⊕ Fin k)) : ℕ :=
  (Finset.univ.filter fun i : Fin k => Sum.inl i ∈ S).card

private theorem leftCount_mono (k : ℕ) : Monotone (leftCount k) :=
  fun _ _ hAB => Finset.card_le_card fun _ hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB (Finset.mem_filter.mp hi).2⟩

private theorem leftCount_insert_inl_of_notMem (k : ℕ) (i : Fin k)
    {S : Finset (Fin k ⊕ Fin k)} (hi : Sum.inl i ∉ S) :
    leftCount k (insert (Sum.inl i) S) = leftCount k S + 1 := by
  rw [leftCount, show (Finset.univ.filter fun t : Fin k => Sum.inl t ∈ insert (Sum.inl i) S) =
      insert i (Finset.univ.filter fun t => Sum.inl t ∈ S) by ext; simp,
    Finset.card_insert_of_notMem (by simp [hi]), leftCount]

/-- Component `j` of the Nemhauser–Wolsey tight instance on `Fin k ⊕ Fin k`: saturates at `1/k`
once `Sum.inr j ∈ S`, and otherwise grows geometrically with `leftCount k S`. -/
def tightComponent {β : Type*} [Field β] (k : ℕ) (j : Fin k)
    (S : Finset (Fin k ⊕ Fin k)) : β :=
  if Sum.inr j ∈ S then
    1 / (k : β)
  else
    (1 / (k : β)) * (1 - (1 - 1 / (k : β)) ^ leftCount k S)

/-- Tight monotone submodular objective `∑ j : Fin k, tightComponent k j S` on `Fin k ⊕ Fin k`
([NemhauserWolsey1978], Section 3; [NemhauserWolseyFisher1978], Section 4, Theorem 4.1(c) and
Theorem 4.2, pp. 280–283).

At each step `t < k` from `{Sum.inl 0, …, Sum.inl (t - 1)}`, every remaining `Sum.inl i` and
`Sum.inr j` has the exact same marginal gain `(1 / k) * (1 - 1 / k) ^ t`; ordering `Sum.inl`
before `Sum.inr` in `tightCandidates k` lets `submodularGreedy`'s deterministic left-to-right
tie-breaking attain `1 - (1 - 1 / k) ^ k` exactly without an `ε > 0` perturbation. -/
def tightObjective {β : Type*} [Field β] (k : ℕ)
    (S : Finset (Fin k ⊕ Fin k)) : β :=
  ∑ j : Fin k, tightComponent k j S

/-- Ordered ground list of `2k` candidates: all `Sum.inl i` followed by all `Sum.inr j`. -/
def tightCandidates (k : ℕ) : List (Fin k ⊕ Fin k) :=
  (List.finRange k).map Sum.inl ++ (List.finRange k).map Sum.inr

/-- Optimal cardinality-`k` subset `{Sum.inr 0, …, Sum.inr (k - 1)}`. -/
def tightOpt (k : ℕ) : Finset (Fin k ⊕ Fin k) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

@[simp] theorem tightComponent_empty {β : Type*} [Field β] (k : ℕ) (j : Fin k) :
    tightComponent (β := β) k j ∅ = 0 := by
  simp [tightComponent, leftCount]

@[simp] theorem tightObjective_empty {β : Type*} [Field β] (k : ℕ) :
    tightObjective (β := β) k ∅ = 0 := by
  simp [tightObjective]

theorem nodup_tightCandidates (k : ℕ) : (tightCandidates k).Nodup :=
  List.nodup_append.mpr ⟨(List.nodup_finRange k).map Sum.inl_injective,
    (List.nodup_finRange k).map Sum.inr_injective, by simp⟩

@[simp] theorem mem_tightCandidates (k : ℕ) (x : Fin k ⊕ Fin k) :
    x ∈ tightCandidates k := by
  cases x <;> simp [tightCandidates]

theorem tightOpt_subset_toFinset (k : ℕ) :
    tightOpt k ⊆ (tightCandidates k).toFinset :=
  fun x _ => List.mem_toFinset.mpr (mem_tightCandidates k x)

@[simp] theorem card_tightOpt (k : ℕ) : (tightOpt k).card = k := by
  simp [tightOpt]

/-- Prefix `{Sum.inl 0, …, Sum.inl (t - 1)}` selected after `t` greedy steps on the tight
instance. -/
private def leftPrefix (k t : ℕ) : Finset (Fin k ⊕ Fin k) :=
  (Finset.univ.filter fun i : Fin k => i.val < t).map ⟨Sum.inl, Sum.inl_injective⟩

private theorem leftCount_leftPrefix {k t : ℕ} (ht : t ≤ k) :
    leftCount k (leftPrefix k t) = t := by
  simp [leftCount, leftPrefix, Fin.card_filter_val_lt, min_eq_right ht]

private theorem filter_tightCandidates_leftPrefix {k t : ℕ} (ht : t < k) :
    ∃ cs, (tightCandidates k).filter (· ∉ leftPrefix k t) = Sum.inl ⟨t, ht⟩ :: cs := by
  have hnil : (((List.finRange k).take t).map Sum.inl).filter (· ∉ leftPrefix k t) = [] := by
    simp only [List.filter_eq_nil_iff, List.mem_map, List.mem_take_iff_getElem,
      List.getElem_finRange, decide_eq_true_eq, not_not, forall_exists_index, and_imp]
    rintro _ _ j hj rfl rfl
    simpa [leftPrefix] using (Nat.lt_min.mp hj).1
  rw [tightCandidates, ← List.take_append_drop t (List.finRange k), List.map_append,
    List.append_assoc, List.filter_append, hnil, List.nil_append,
    List.drop_eq_getElem_cons (by simp [ht]), List.getElem_finRange, List.map_cons,
    List.cons_append, List.filter_cons_of_pos (by simp [leftPrefix])]
  exact ⟨_, rfl⟩

section OrderedTightness

variable {β : Type*} [Field β] [LinearOrder β] [IsStrictOrderedRing β]

/-- The geometric factor `(1 - 1/k) ^ leftCount k S` of the tight instance is antitone in `S`. -/
private theorem pow_leftCount_anti (k : ℕ) {A B : Finset (Fin k ⊕ Fin k)} (hAB : A ⊆ B) :
    (1 - 1 / (k : β)) ^ leftCount k B ≤ (1 - 1 / (k : β)) ^ leftCount k A :=
  pow_le_pow_of_le_one (Nat.one_sub_one_div_cast_nonneg k) (Nat.one_sub_one_div_cast_le_one k)
    (leftCount_mono k hAB)

theorem monotone_tightComponent {k : ℕ} (hk : 0 < k) (j : Fin k) :
    Monotone (tightComponent (β := β) k j) := fun A B hAB => by
  have hdiv : (0 : β) ≤ 1 / k := by positivity
  unfold tightComponent
  split_ifs with hA hB hB <;> first
  | exact absurd (hAB hA) hB
  | nlinarith [pow_nonneg (Nat.one_sub_one_div_cast_nonneg (α := β) k) (leftCount k A),
      pow_leftCount_anti (β := β) k hAB]

theorem isSubmodular_tightComponent {k : ℕ} (hk : 0 < k) (j : Fin k) :
    IsSubmodular (tightComponent (β := β) k j) :=
  isSubmodular_iff_insert_add_le.mpr fun A B x hAB hxB => by
    have hdiv : (0 : β) ≤ 1 / k := by positivity
    have hpow := pow_leftCount_anti (β := β) k hAB
    cases x with
    | inl i =>
      simp only [tightComponent, Finset.mem_insert, reduceCtorEq, false_or,
        leftCount_insert_inl_of_notMem k i hxB,
        leftCount_insert_inl_of_notMem k i (mt (@hAB _) hxB), pow_succ]
      split_ifs with hB hA hA <;> first
      | exact absurd (hAB hA) hB
      | nlinarith [sq_nonneg (1 / (k : β)),
          mul_nonneg hdiv (pow_nonneg (Nat.one_sub_one_div_cast_nonneg (α := β) k) (leftCount k A))]
    | inr j' =>
      rcases eq_or_ne j' j with rfl | hne
      · simp only [tightComponent, Finset.mem_insert_self, ↓reduceIte, hxB, mt (@hAB _) hxB]
        nlinarith
      · simp [tightComponent, leftCount, Ne.symm hne]

theorem monotone_tightObjective {k : ℕ} (hk : 0 < k) :
    Monotone (tightObjective (β := β) k) :=
  fun _ _ hAB => Finset.sum_le_sum fun j _ => monotone_tightComponent hk j hAB

theorem isSubmodular_tightObjective {k : ℕ} (hk : 0 < k) :
    IsSubmodular (tightObjective (β := β) k) :=
  isSubmodular_sum Finset.univ fun j _ => isSubmodular_tightComponent hk j

theorem tightObjective_tightOpt {k : ℕ} (hk : 0 < k) :
    tightObjective (β := β) k (tightOpt k) = 1 := by
  have hk_ne : (k : β) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  simp [tightObjective, tightComponent, tightOpt, Finset.sum_const, nsmul_eq_mul, hk_ne]

private theorem tightObjective_of_forall_inr_notMem {k : ℕ} (hk : 0 < k)
    {S : Finset (Fin k ⊕ Fin k)} (hS : ∀ j : Fin k, Sum.inr j ∉ S) :
    tightObjective (β := β) k S = 1 - (1 - 1 / (k : β)) ^ leftCount k S := by
  simp only [tightObjective, tightComponent, hS, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_one_div_cancel (Nat.cast_pos.mpr hk).ne', one_mul]

private theorem tightObjective_insert_leftPrefix_eq {k t : ℕ} (hk : 0 < k) (ht : t < k)
    {x : Fin k ⊕ Fin k} (hx : x ∉ leftPrefix k t) :
    tightObjective (β := β) k (insert x (leftPrefix k t)) =
      1 - (1 - 1 / (k : β)) ^ (t + 1) := by
  cases x with
  | inl i =>
    rw [tightObjective_of_forall_inr_notMem hk (by simp [leftPrefix]),
      leftCount_insert_inl_of_notMem k i hx, leftCount_leftPrefix ht.le]
  | inr j₀ =>
    rw [show (1 : β) - (1 - 1 / k) ^ (t + 1) =
        (1 / k) * (1 - 1 / k) ^ t + tightObjective (β := β) k (leftPrefix k t) by
      rw [tightObjective_of_forall_inr_notMem hk (by simp [leftPrefix]),
        leftCount_leftPrefix ht.le, pow_succ]
      ring, ← sub_eq_iff_eq_add, tightObjective, tightObjective, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single j₀ (fun j _ hne => by simp [tightComponent, leftPrefix, leftCount, hne])
        (by simp)]
    simp only [tightComponent, Finset.mem_insert_self, ↓reduceIte,
      show Sum.inr j₀ ∉ leftPrefix k t by simp [leftPrefix], leftCount_leftPrefix ht.le]
    ring

private theorem submodularGreedy_tightObjective_steps {k : ℕ} (hk : 0 < k) :
    ∀ t ≤ k,
      submodularGreedy (tightObjective (β := β) k) (tightCandidates k) t = leftPrefix k t := by
  intro t ht
  induction t with
  | zero => simp [leftPrefix]
  | succ t ih =>
    have ht_lt : t < k := Nat.lt_of_succ_le ht
    -- `submodularGreedy` erases duplicates with the `BEq` of `DecidableEq`, not `instBEqSum`.
    rw [submodularGreedy_succ, ih ht_lt.le,
      (@List.eraseDups_eq_self _ instBEqOfDecidableEq _ _).2 (nodup_tightCandidates k)]
    rcases filter_tightCandidates_leftPrefix ht_lt with ⟨cs, hfilt⟩
    simp only [submodularGreedyStep, hfilt]
    rw [scanCandidates_eq_of_forall_le _ _ _ _ fun c hc => by
      rw [tightObjective_insert_leftPrefix_eq hk ht_lt (of_decide_eq_true
          ((List.mem_filter (as := tightCandidates k)).mp
            (hfilt.symm ▸ List.mem_cons_of_mem _ hc)).2),
        tightObjective_insert_leftPrefix_eq hk ht_lt (by simp [leftPrefix])]]
    ext (i | j) <;> simp [leftPrefix, Fin.ext_iff, le_iff_lt_or_eq, eq_comm, or_comm]

/-- **Exact Tightness of `1 - (1 - 1/k)^k`** ([NemhauserWolsey1978], Section 3;
[NemhauserWolseyFisher1978], Section 4, Theorem 4.1(c) and Theorem 4.2, pp. 280–283): for every
budget `k ≥ 1`, running `submodularGreedy` on `tightObjective k` and `tightCandidates k` (under
left-to-right tie-breaking across tied marginal gains `(1 / k) * (1 - 1 / k) ^ t`) returns a set
of exact value `1 - (1 - 1 / (k : β)) ^ k`, whereas `tightOpt k` has cardinality `k` and value
`1`. -/
theorem submodularGreedy_tightObjective_eq {k : ℕ} (hk : 0 < k) :
    tightObjective (β := β) k (submodularGreedy (tightObjective (β := β) k) (tightCandidates k) k) =
      1 - (1 - 1 / (k : β)) ^ k := by
  rw [submodularGreedy_tightObjective_steps hk k le_rfl,
    tightObjective_of_forall_inr_notMem hk (by simp [leftPrefix]), leftCount_leftPrefix le_rfl]

/-- Existential summary: for every `k ≥ 1`, no constant strictly larger than `1 - (1 - 1/k)^k`
can lower-bound the approximation ratio of `submodularGreedy` on `2k`-element nonnegative monotone
submodular instances. -/
theorem exists_tight_submodularGreedy {k : ℕ} (hk : 0 < k) :
    ∃ (f : Finset (Fin k ⊕ Fin k) → β) (xs : List (Fin k ⊕ Fin k)) (OPT : Finset (Fin k ⊕ Fin k)),
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧
      xs.length = 2 * k ∧ OPT ⊆ xs.toFinset ∧ OPT.card = k ∧ f OPT = 1 ∧
      f (submodularGreedy f xs k) = (1 - (1 - 1 / (k : β)) ^ k) * f OPT :=
  ⟨tightObjective k, tightCandidates k, tightOpt k, isSubmodular_tightObjective hk,
    monotone_tightObjective hk, tightObjective_empty k, by simp [tightCandidates, two_mul],
    tightOpt_subset_toFinset k, card_tightOpt k, tightObjective_tightOpt hk, by
      rw [tightObjective_tightOpt hk, mul_one, submodularGreedy_tightObjective_eq hk]⟩

end OrderedTightness

end Tightness

end Cslib.Algorithms.Lean.Submodular
