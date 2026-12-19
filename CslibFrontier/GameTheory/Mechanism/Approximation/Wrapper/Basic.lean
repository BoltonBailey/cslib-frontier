/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Single-Value Players, Optimal Welfare, and the Iterative Wrapper Framework

Core definitions for [Lavi2007] §12.5 (pp. 321–326): single-value players `(v̄ᵢ, S̄ᵢ)`, feasible
allocations and optimal social welfare `optWelfareOn` / `optWelfare`, iterative ascending wrapper
execution (`WrapperState`, `WrapperProc`, `wrapperState`, `Terminates`, `termRound`), dominance
and implementation predicates, and structural wrapper properties (`IsProperOn`, `HasImprovementOn`,
`HasFirstTimeShrinkOn`, `IsLocalApproxOn`).

## References

* [R. Lavi, *Computationally Efficient Approximation Mechanisms*, Chapter 12, §12.5,
  pp. 321–327][Lavi2007]
-/

public section

namespace Cslib.GameTheory.Mechanism.Wrapper

open Finset

/-! ### Single-Value Players and Optimal Social Welfare -/

section SingleValue

/-- A single-value player `(v̄ᵢ, S̄ᵢ)` over item set `M` ([Lavi2007], §12.5, p. 322):
assigns `value ≥ 1` to every bundle in the upward-closed, normalized (`∅ ∉ desired`), nonempty
collection `desired`, and `0` to all other bundles. -/
structure SingleValuePlayer (M : Type*) where
  /-- Scalar value `v̄ᵢ ≥ 1` obtained from any desired bundle. -/
  value : ℝ
  /-- Collection `S̄ᵢ` of desired bundles. -/
  desired : Set (Finset M)
  /-- Value lower bound `v̄ᵢ ≥ 1` ([Lavi2007], p. 322). -/
  one_le_value : 1 ≤ value
  /-- Free disposal / monotonicity: any superset of a desired bundle is desired. -/
  upward_closed : ∀ ⦃s t : Finset M⦄, s ∈ desired → s ⊆ t → t ∈ desired
  /-- Normalization: the empty bundle is not desired (`vᵢ(∅) = 0`). -/
  empty_not_mem : ∅ ∉ desired
  /-- At least one bundle is desired (so `Finset.univ ∈ desired` when `M` is finite). -/
  desired_nonempty : desired.Nonempty

namespace SingleValuePlayer

variable {M : Type*}

/-- Every desired bundle of a single-value player is nonempty. -/
theorem nonempty_of_mem {p : SingleValuePlayer M} {s : Finset M} (hs : s ∈ p.desired) :
    s.Nonempty :=
  Finset.ne_empty_iff_nonempty.1 fun h => p.empty_not_mem (h ▸ hs)

/-- The grand bundle `Finset.univ` is desired on any finite item set. -/
theorem univ_mem [Fintype M] (p : SingleValuePlayer M) : Finset.univ ∈ p.desired :=
  p.desired_nonempty.elim fun s hs => p.upward_closed hs (Finset.subset_univ s)

/-- Valuation `vᵢ(s) ∈ {0, v̄ᵢ}` induced by a single-value player. -/
@[expose] noncomputable def eval (p : SingleValuePlayer M) (s : Finset M) : ℝ :=
  open Classical in if s ∈ p.desired then p.value else 0

/-- Evaluating a single-value player on a desired bundle returns `p.value`. -/
theorem eval_of_mem {p : SingleValuePlayer M} {s : Finset M} (hs : s ∈ p.desired) :
    p.eval s = p.value := by
  classical simp only [eval, hs, ↓reduceIte]

/-- Evaluating a single-value player on an undesired bundle returns `0`. -/
theorem eval_of_not_mem {p : SingleValuePlayer M} {s : Finset M} (hs : s ∉ p.desired) :
    p.eval s = 0 := by
  classical simp only [eval, hs, ↓reduceIte]

/-- Evaluating a single-value player on the empty bundle returns `0`. -/
@[simp]
theorem eval_empty (p : SingleValuePlayer M) : p.eval ∅ = 0 :=
  eval_of_not_mem p.empty_not_mem

/-- A single-value player's valuation is nonnegative. -/
theorem eval_nonneg (p : SingleValuePlayer M) (s : Finset M) : 0 ≤ p.eval s :=
  open Classical in
  if h : s ∈ p.desired then (eval_of_mem h).symm ▸ zero_le_one.trans p.one_le_value
  else (eval_of_not_mem h).symm ▸ le_rfl

/-- A single-value player's valuation never exceeds `p.value`. -/
theorem eval_le_value (p : SingleValuePlayer M) (s : Finset M) : p.eval s ≤ p.value :=
  open Classical in
  if h : s ∈ p.desired then (eval_of_mem h).le
  else (eval_of_not_mem h).symm ▸ zero_le_one.trans p.one_le_value

/-- Single-minded bidder desiring `bundle` (nonempty) at value `value ≥ 1`. -/
@[expose] def singleMinded (bundle : Finset M) (hbundle : bundle.Nonempty)
    (value : ℝ) (hval : 1 ≤ value) : SingleValuePlayer M where
  value := value
  desired := {s | bundle ⊆ s}
  one_le_value := hval
  upward_closed _ _ hs hst := hs.trans hst
  empty_not_mem h := hbundle.ne_empty (Finset.subset_empty.1 h)
  desired_nonempty := ⟨bundle, Subset.rfl⟩

end SingleValuePlayer

/-- An allocation `alloc : N → Finset M` is feasible if distinct players receive pairwise disjoint
bundles. -/
@[expose] def IsFeasibleAlloc {N M : Type*} (alloc : N → Finset M) : Prop :=
  Pairwise fun i j => Disjoint (alloc i) (alloc j)

/-- Social welfare of `alloc` on player subset `X` with values `val` and desired sets `des`. -/
@[expose] noncomputable def welfareOn {N M : Type*} (X : Finset N) (val : N → ℝ)
    (des : N → Set (Finset M)) (alloc : N → Finset M) : ℝ :=
  open Classical in ∑ i ∈ X, if alloc i ∈ des i then val i else 0

private noncomputable def feasibleAllocs (N M : Type*) [Fintype N] [Fintype M] :
    Finset (N → Finset M) :=
  open Classical in
  let _ : DecidableEq N := Classical.decEq N
  Finset.univ.filter IsFeasibleAlloc

private theorem feasibleAllocs_nonempty (N M : Type*) [Fintype N] [Fintype M] :
    (feasibleAllocs N M).Nonempty := by
  classical
  exact ⟨fun _ => ∅, Finset.mem_filter.2
    ⟨Finset.mem_univ _, fun _ _ _ => Finset.disjoint_empty_left _⟩⟩

/-- Optimal social welfare `OPT(X, val, des)` over all feasible allocations on player subset `X`
([Lavi2007], §12.5, p. 324). -/
noncomputable def optWelfareOn {N M : Type*} [Fintype N] [Fintype M]
    (X : Finset N) (val : N → ℝ) (des : N → Set (Finset M)) : ℝ :=
  (feasibleAllocs N M).sup' (feasibleAllocs_nonempty N M) (welfareOn X val des)

/-- Optimal social welfare `OPT` for a profile of single-value players. -/
@[expose] noncomputable def optWelfare {N M : Type*} [Fintype N] [Fintype M]
    (players : N → SingleValuePlayer M) : ℝ :=
  optWelfareOn Finset.univ (fun i => (players i).value) (fun i => (players i).desired)

/-- Every feasible allocation has welfare at most `optWelfareOn`. -/
theorem welfareOn_le_optWelfareOn {N M : Type*} [Fintype N] [Fintype M]
    (X : Finset N) (val : N → ℝ) (des : N → Set (Finset M))
    {alloc : N → Finset M} (hfeas : IsFeasibleAlloc alloc) :
    welfareOn X val des alloc ≤ optWelfareOn X val des := by
  classical
  exact Finset.le_sup' (welfareOn X val des)
    (show alloc ∈ feasibleAllocs N M from Finset.mem_filter.2 ⟨Finset.mem_univ alloc, hfeas⟩)

/-- Some feasible allocation attains `optWelfareOn`. -/
theorem exists_feasibleAlloc_eq_optWelfareOn {N M : Type*} [Fintype N] [Fintype M]
    (X : Finset N) (val : N → ℝ) (des : N → Set (Finset M)) :
    ∃ alloc : N → Finset M, IsFeasibleAlloc alloc ∧
      welfareOn X val des alloc = optWelfareOn X val des := by
  classical
  obtain ⟨alloc, halloc, hEq⟩ :=
    Finset.exists_mem_eq_sup' (feasibleAllocs_nonempty N M) (welfareOn X val des)
  exact ⟨alloc, (Finset.mem_filter.1 halloc).2, hEq.symm⟩

end SingleValue

/-! ### The Iterative Wrapper and Implementation in Undominated Strategies -/

section WrapperCore

/-- State of the iterative wrapper at iteration `j` ([Lavi2007], Definition 12.36, p. 322). -/
@[ext]
structure WrapperState (N M : Type*) where
  /-- Current bid `v_i^j` (`0` if retired, `2^k` if active). -/
  val : N → ℕ
  /-- Current tentative winning bundle `s_i^j`. -/
  bundle : N → Finset M
  /-- Current tentative winner set `W_j`. -/
  winners : Finset N
  /-- Current permanently retired set `L_j`. -/
  losers : Finset N

/-- A subprocedure plugged into the iterative wrapper ([Lavi2007], Definition 12.36, p. 322). -/
structure WrapperProc (N M Strat : Type*) where
  /-- Initial tentative bundle `s_i^0` for each player `i`. -/
  initBundle : N → Finset M
  /-- Subprocedure `PROC(v^j, s^j, W_j)`: outputs `(W_{j+1}, s^{j+1})`. -/
  proc : (N → Strat) → List (WrapperState N M) → WrapperState N M → Finset N × (N → Finset M)
  /-- Step-2 doubling decision when `i ∉ W_{j+1} ∪ L_j`: `true` doubles, `false` retires. -/
  chooseDouble : Strat → List (WrapperState N M) → WrapperState N M → Finset N →
    (N → Finset M) → Bool

variable {N M Strat : Type*}

/-- Initial wrapper state at `j = 0`: `W_0 = L_0 = ∅`, `v_i^0 = 1`, `s_i^0 = initBundle i`. -/
@[expose] def initState (initBundle : N → Finset M) : WrapperState N M where
  val := fun _ => 1
  bundle := initBundle
  winners := ∅
  losers := ∅

/-- One step of the iterative wrapper (Definition 12.36, p. 322); stationary once
`W_j ∪ L_j = univ`. -/
@[expose] def wrapperNext [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) (past : List (WrapperState N M)) (st : WrapperState N M) :
    WrapperState N M :=
  if st.winners ∪ st.losers = Finset.univ then st
  else
    let res := P.proc σ past st
    let W' := res.1
    let s' := res.2
    let v' : N → ℕ := fun i =>
      if i ∈ W' ∪ st.losers then st.val i
      else if P.chooseDouble (σ i) past st W' s' then 2 * st.val i else 0
    let L' : Finset N := Finset.univ.filter fun i => v' i = 0
    ⟨v', s', W', L'⟩

/-- Execute `j` iterations of the wrapper, returning `(state_j, past_states)`. -/
@[expose] def wrapperRunHist [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) : ℕ → WrapperState N M × List (WrapperState N M)
  | 0 => (initState P.initBundle, [])
  | j + 1 =>
    let cur := wrapperRunHist P σ j
    (wrapperNext P σ cur.2 cur.1, cur.1 :: cur.2)

/-- Wrapper state at iteration `j`. -/
@[expose] def wrapperState [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) (j : ℕ) : WrapperState N M :=
  (wrapperRunHist P σ j).1

/-- The wrapper has terminated by iteration `j`: `W_j ∪ L_j = univ`. -/
@[expose] def TerminatedAt [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) (j : ℕ) : Prop :=
  (wrapperState P σ j).winners ∪ (wrapperState P σ j).losers = Finset.univ

/-- The wrapper terminates in finitely many iterations under strategy profile `σ`. -/
@[expose] def Terminates [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) : Prop :=
  ∃ j, TerminatedAt P σ j

/-- The first termination iteration `J` (or `0` if the wrapper does not terminate). -/
@[expose] noncomputable def termRound [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) : ℕ :=
  open Classical in if h : Terminates P σ then Nat.find h else 0

/-- Players who retire at iteration `j`: `L_{j+1} \ L_j`. -/
@[expose] def retiredAt [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) (j : ℕ) : Finset N :=
  (wrapperState P σ (j + 1)).losers \ (wrapperState P σ j).losers

/-- Desired bundles of player `i` restricted to subsets of `s i` ([Lavi2007], eq. (12.14)). -/
@[expose] def restrictedDesired (des : N → Set (Finset M)) (s : N → Finset M) (i : N) :
    Set (Finset M) :=
  {b ∈ des i | b ⊆ s i}

/-- The iteration at which player `i` retires (or `0` if `i` never retires). -/
@[expose] noncomputable def retireRound [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) (i : N) : ℕ :=
  open Classical in
  if h : ∃ j, i ∈ (wrapperState P σ (j + 1)).losers then Nat.find h else 0

/-- Desired-bundle collection of the union retired virtual instance `R̄ = ⋃_{j < J} R_j(v̄, S̄)`
([Lavi2007], p. 324). -/
@[expose] noncomputable def rBarDesired [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) (players : N → SingleValuePlayer M) (i : N) : Set (Finset M) :=
  restrictedDesired (fun k => (players k).desired)
    (wrapperState P σ (retireRound P σ i)).bundle i

section TermRound

variable [Fintype N] [DecidableEq N]

/-- When a profile terminates, `termRound P σ` is a terminating iteration. -/
theorem termRound_spec {P : WrapperProc N M Strat} {σ : N → Strat} (h : Terminates P σ) :
    TerminatedAt P σ (termRound P σ) := by
  classical
  simp only [termRound, h, ↓reduceDIte]
  exact Nat.find_spec h

/-- `termRound P σ` is bounded above by every terminating iteration `j`. -/
theorem termRound_le_of_terminatedAt {P : WrapperProc N M Strat} {σ : N → Strat} {j : ℕ}
    (h : TerminatedAt P σ j) : termRound P σ ≤ j := by
  classical
  have hT : Terminates P σ := ⟨j, h⟩
  simp only [termRound, hT, ↓reduceDIte]
  exact Nat.find_min' hT h

/-- The state at `termRound P σ` agrees with the state at any terminating iteration `K`. -/
theorem wrapperState_termRound_eq {P : WrapperProc N M Strat} {σ : N → Strat} {K : ℕ}
    (h : TerminatedAt P σ K) :
    wrapperState P σ (termRound P σ) = wrapperState P σ K := by
  suffices ∀ {j k}, TerminatedAt P σ j → j ≤ k → wrapperState P σ k = wrapperState P σ j from
    (this (termRound_spec ⟨K, h⟩) (termRound_le_of_terminatedAt h)).symm
  intro j k hj hjk
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    have hm : TerminatedAt P σ m := by simpa only [TerminatedAt, ih] using hj
    simp only [TerminatedAt, wrapperState] at hm
    simpa only [wrapperState, wrapperRunHist, wrapperNext, hm, ↓reduceIte] using ih

end TermRound

namespace WrapperProc

variable [Fintype N] [DecidableEq N]

/-- Final bundle allocation produced by the wrapper (Definition 12.36, p. 322). -/
@[expose] noncomputable def alloc (P : WrapperProc N M Strat) (σ : N → Strat) (i : N) : Finset M :=
  open Classical in
  if Terminates P σ then
    let stJ := wrapperState P σ (termRound P σ)
    if i ∈ stJ.winners then stJ.bundle i else ∅
  else ∅

/-- Final payment charged by the wrapper (Definition 12.36, p. 322). -/
@[expose] noncomputable def payment (P : WrapperProc N M Strat) (σ : N → Strat) (i : N) : ℝ :=
  open Classical in
  if Terminates P σ then
    let stJ := wrapperState P σ (termRound P σ)
    if i ∈ stJ.winners then (stJ.val i : ℝ) else 0
  else 0

/-- Quasilinear utility of player `i` with true single-value valuation `p` under profile `σ`. -/
@[expose] noncomputable def utility (P : WrapperProc N M Strat) (σ : N → Strat)
    (p : SingleValuePlayer M) (i : N) : ℝ :=
  p.eval (P.alloc σ i) - P.payment σ i

/-- Total realized social welfare `∑ i, v_i(alloc i)` under profile `σ`. -/
@[expose] noncomputable def socialWelfare (P : WrapperProc N M Strat) (σ : N → Strat)
    (players : N → SingleValuePlayer M) : ℝ :=
  ∑ i : N, (players i).eval (P.alloc σ i)

/-- Strategy `st'` *very weakly dominates* `st` for player `i`: reflexive (`∀ σ, u(st) ≤ u(st')`,
without a strict-improvement witness). -/
@[expose] def VeryWeaklyDominates (P : WrapperProc N M Strat) (p : SingleValuePlayer M)
    (i : N) (st' st : Strat) : Prop :=
  ∀ σ : N → Strat, P.utility (Function.update σ i st) p i ≤
    P.utility (Function.update σ i st') p i

/-- Strategy `st'` *weakly dominates* `st` for player `i` ([Lavi2007], §12.5, p. 321): weak
dominance against every opponent profile plus a strict-improvement witness on some profile. -/
@[expose] def WeaklyDominates (P : WrapperProc N M Strat) (p : SingleValuePlayer M)
    (i : N) (st' st : Strat) : Prop :=
  (∀ σ : N → Strat, P.utility (Function.update σ i st) p i ≤
    P.utility (Function.update σ i st') p i) ∧
  (∃ σ : N → Strat, P.utility (Function.update σ i st) p i <
    P.utility (Function.update σ i st') p i)

/-- Strategy `stStar` is a *(weakly) dominant strategy* for player `i` with valuation `p`. -/
@[expose] def IsDominantStrategy (P : WrapperProc N M Strat) (p : SingleValuePlayer M)
    (i : N) (stStar : Strat) : Prop :=
  ∀ (st : Strat) (σ : N → Strat), P.utility (Function.update σ i st) p i ≤
    P.utility (Function.update σ i stStar) p i

/-- Strategy `st` is *undominated* for player `i` if no strategy weakly dominates `st`. -/
@[expose] def IsUndominated (P : WrapperProc N M Strat) (p : SingleValuePlayer M)
    (i : N) (st : Strat) : Prop :=
  ¬ ∃ st' : Strat, P.WeaklyDominates p i st' st

/-- Every dominant strategy is genuinely undominated. -/
theorem IsDominantStrategy.isUndominated {P : WrapperProc N M Strat}
    {p : SingleValuePlayer M} {i : N} {stStar : Strat}
    (hdom : P.IsDominantStrategy p i stStar) : P.IsUndominated p i stStar :=
  fun ⟨st', _, σ, hlt⟩ => (hdom st' σ).not_gt hlt

/-- **Game-theoretic implementation of a `c`-approximation in undominated strategies**
(game-theoretic core of [Lavi2007], Definition 12.35, p. 321; machine-model running time and
polynomial-time dominance transitions tracked under `#7789`). -/
@[expose] def IsUndominatedImpl [Fintype M] (P : WrapperProc N M Strat)
    (players : N → SingleValuePlayer M) (D : N → Set Strat) (c : ℝ) : Prop :=
  (∀ σ : N → Strat, (∀ i, σ i ∈ D i) →
    Terminates P σ ∧ IsFeasibleAlloc (P.alloc σ) ∧
      optWelfare players ≤ c * P.socialWelfare σ players) ∧
  (∀ (i : N) (st : Strat), st ∉ D i →
    ∃ st' ∈ D i, P.WeaklyDominates (players i) i st' st)

/-- Every genuinely undominated strategy lies in `D i` under `IsUndominatedImpl`. -/
theorem IsUndominatedImpl.mem_of_isUndominated [Fintype M] {P : WrapperProc N M Strat}
    {players : N → SingleValuePlayer M} {D : N → Set Strat} {c : ℝ}
    (himpl : P.IsUndominatedImpl players D c) {i : N} {st : Strat}
    (hund : P.IsUndominated (players i) i st) : st ∈ D i :=
  by_contra fun hnot => (himpl.2 i st hnot).elim fun st' h => hund ⟨st', h.2⟩

/-- Every profile of genuinely undominated strategies attains a feasible `c`-approximation. -/
theorem IsUndominatedImpl.approx_of_isUndominated [Fintype M] {P : WrapperProc N M Strat}
    {players : N → SingleValuePlayer M} {D : N → Set Strat} {c : ℝ}
    (himpl : P.IsUndominatedImpl players D c) {σ : N → Strat}
    (hund : ∀ i, P.IsUndominated (players i) i (σ i)) :
    Terminates P σ ∧ IsFeasibleAlloc (P.alloc σ) ∧
      optWelfare players ≤ c * P.socialWelfare σ players :=
  himpl.1 σ fun i => himpl.mem_of_isUndominated (hund i)

/-- **Intermediate step: approximation on a very-weakly-dominating strategy class** (NOT
[Lavi2007], Definition 12.35; reflexive `VeryWeaklyDominates` does not exclude genuinely
undominated strategies outside `D`, tracked under `#7789`). -/
@[expose] def IsVeryWeaklyDominatedClassImpl [Fintype M] (P : WrapperProc N M Strat)
    (players : N → SingleValuePlayer M) (D : N → Set Strat) (c : ℝ) : Prop :=
  (∀ σ : N → Strat, (∀ i, σ i ∈ D i) →
    Terminates P σ ∧ IsFeasibleAlloc (P.alloc σ) ∧
      optWelfare players ≤ c * P.socialWelfare σ players) ∧
  (∀ (i : N) (st : Strat), ∃ st' ∈ D i, P.VeryWeaklyDominates (players i) i st' st)

/-- **Game-theoretic dominant-strategy implementation of a `c`-approximation** (game-theoretic
core of [Lavi2007], Theorem 12.45, p. 324; polynomial running time tracked under `#7789`). -/
@[expose] def IsDominantStrategyImpl [Fintype M] (P : WrapperProc N M Strat)
    (players : N → SingleValuePlayer M) (σStar : N → Strat) (c : ℝ) : Prop :=
  (∀ i, P.IsDominantStrategy (players i) i (σStar i)) ∧
  Terminates P σStar ∧
  IsFeasibleAlloc (P.alloc σStar) ∧
  optWelfare players ≤ c * P.socialWelfare σStar players

/-- **Proper procedure** along `σ` ([Lavi2007], Definition 12.37, p. 322): feasible winners
disjoint from losers, Pareto maximality, and shrinking bundles. -/
@[expose] def IsProperOn (P : WrapperProc N M Strat) (σ : N → Strat) : Prop :=
  ∀ j : ℕ, ¬ TerminatedAt P σ j →
    let cur := wrapperRunHist P σ j
    let res := P.proc σ cur.2 cur.1
    (res.1 : Set N).PairwiseDisjoint res.2 ∧
    Disjoint res.1 cur.1.losers ∧
    (∀ i, i ∉ res.1 ∪ cur.1.losers → ∃ l ∈ res.1, ¬ Disjoint (res.2 i) (res.2 l)) ∧
    (∀ i, res.2 i ⊆ cur.1.bundle i)

/-- **Improvement property** along `σ` ([Lavi2007], Definition 12.39, p. 323). -/
@[expose] def HasImprovementOn (P : WrapperProc N M Strat) (σ : N → Strat) : Prop :=
  ∀ j : ℕ, ¬ TerminatedAt P σ j →
    let cur := wrapperRunHist P σ j
    ∑ i ∈ cur.1.winners, cur.1.val i ≤ ∑ i ∈ (P.proc σ cur.2 cur.1).1, cur.1.val i

/-- **First-time shrink property** along `σ` ([Lavi2007], Definition 12.48, p. 326). -/
@[expose] def HasFirstTimeShrinkOn [Fintype M] (P : WrapperProc N M Strat)
    (σ : N → Strat) : Prop :=
  ∀ j : ℕ, ¬ TerminatedAt P σ j →
    ∀ ⦃i₁ i₂ : N⦄, i₁ ≠ i₂ →
      ((wrapperState P σ j).bundle i₁).card = Fintype.card M →
      ((wrapperState P σ (j + 1)).bundle i₁).card < Fintype.card M →
      ((wrapperState P σ j).bundle i₂).card = Fintype.card M →
      ((wrapperState P σ (j + 1)).bundle i₂).card < Fintype.card M →
      Disjoint ((wrapperState P σ (j + 1)).bundle i₁) ((wrapperState P σ (j + 1)).bundle i₂)

/-- **Local approximation** ([Lavi2007], Definition 12.42, p. 324, with winner index `W_{j+1}`
matching Lemma 12.47, p. 325). -/
@[expose] def IsLocalApproxOn [Fintype M] (P : WrapperProc N M Strat)
    (players : N → SingleValuePlayer M) (D : N → Set Strat) (c : ℝ) : Prop :=
  ∀ σ : N → Strat, (∀ i, σ i ∈ D i) →
    P.IsProperOn σ ∧
    P.HasImprovementOn σ ∧
    (∀ j : ℕ, ¬ TerminatedAt P σ j →
      optWelfareOn (retiredAt P σ j)
        (fun i => ((wrapperState P σ j).val i : ℝ))
        (restrictedDesired (fun i => (players i).desired) (wrapperState P σ j).bundle) ≤
      c * ∑ i ∈ (wrapperState P σ (j + 1)).winners, ((wrapperState P σ j).val i : ℝ)) ∧
    (∀ j i, (wrapperState P σ j).bundle i ∈ (players i).desired) ∧
    (∀ j i, ((wrapperState P σ j).val i : ℝ) ≤ (players i).value) ∧
    (∀ j i, i ∈ retiredAt P σ j → (players i).value / 2 ≤ ((wrapperState P σ j).val i : ℝ))

end WrapperProc

end WrapperCore

end Cslib.GameTheory.Mechanism.Wrapper
