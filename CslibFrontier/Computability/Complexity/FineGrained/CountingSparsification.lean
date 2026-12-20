/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Complexity.FineGrained.Exponents
public import CslibFrontier.Computability.Complexity.FineGrained.SparsificationRounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
public import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingSearch
public import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingPolyTime -- shake: keep
import CslibFrontier.Computability.Complexity.FineGrained.SearchStep
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# Algorithmic counting sparsification on native machines

Implements the depth-first counting-sparsification search
(`Cslib.Complexity.CountingSparsify.search`) for Lemma 6.3, Proposition 6.4, and Appendix A
[OpenAI2026ETH] on the native multi-tape Turing machines, parallel to the decision sparsifier
`Cslib.Complexity.Sparsify.search`
(`CslibFrontier/Computability/Complexity/FineGrained/Sparsification.lean`). In Lemma 6.3 (Section
6.4,
printed p. 43), *"The input count is the sum of the leaf counts"*, obtained in Appendix A (printed
p. 44) by *"repeatedly splitting a formula into two cases. Both children use the same n variables,
and every satisfying assignment of the parent satisfies exactly one child."*

Given a formula `φ : CNF ℕ` with `n = φ.numVars` occurring variables, the search maintains a state
`⟨n, stk, acc⟩` (`CountingSparsify.State`, with `numVars = n` in unary and `acc` in binary capped at
`2 ^ n`):
* Starting from `init k φ = ⟨φ.distinctVars.length, [root k φ], 0⟩` (where `root k φ` is
  `countingNormalize φ` if `φ` has clause width at most `k` and `[[]]` otherwise), each step
  (`CountingSparsify.step`) inspects the top formula `ψ` of `stk`.
* If `ψ` is sparse (`isSparse (countingThreshold M) K ψ = true`), it pops `ψ`, runs a leaf model
  counter `g : CNF ℕ → ℕ` on `ψ`, weights the result by `leafWeight n ψ (g ψ) =
  2 ^ (n - ψ.distinctVars.length) * g ψ` to account for the `n - ψ.numVars` declared variables of
  `φ` not occurring in `ψ` (`CNF.modelCountOn_eq_mul_modelCount`), and adds the weighted count into
  `acc` capped at `2 ^ n`.
* If `ψ` is not sparse (using the heavy-heart branching condition of Appendix A.1, equation (A.1),
  p. 44, with the unnumbered threshold schedule `countingThreshold M j = M ^ j`), it pushes the two
  disjoint counting children `countingNext (countingThreshold M) K ψ false` and
  `countingNext (countingThreshold M) K ψ true` (Appendix A.1, equation (A.2), pp. 44–45).

To mirror `Sparsify`, this module packages the quantitative tree depth (`w.length ≤ L_coeff * N`)
and fixed-parameter leaf-count (`W.card ≤ 2 ^ (N / B + 1)`) hypotheses into `CountingTreeBound`, a
library adaptation of Appendix A.2–A.3 (Lemmas A.2–A.3, pp. 46–47). The module
`CslibFrontier.Computability.Complexity.FineGrained.CountingTreeBound` supplies this hypothesis from
an explicit integer parameter budget. Under `CountingTreeBound`, running `step M K g` for
`Sparsify.rounds B φ = 2 ^ (n / B + 2)` steps (the round count shared with `Sparsify`) visits
every leaf of the counting-sparsification tree and returns `φ.modelCount`
(`CountingSparsify.search_eq_modelCount`). Given a total leaf routine `g`
with `hg : ComputableInOWithOutput g encCNF encNat t t` and a global bound `ht` holding for every
`ψ : CNF ℕ` (`(t ψ : ℝ) ≤ c * (2 ^ (δ * ψ.length) * (|encCNF ψ| + 1) ^ e) + c`),
`CountingSparsify.exists_computableInO_search` yields a combined time-and-space certificate
`ComputableInOWithOutput (search M K k B g) encCNF encNat T T` with the fixed-parameter
library-adaptation
transfer bound `T φ ≤ C₀ * (2 ^ ((1 / B + occBound K M * δ) * n) * (|encCNF φ| + 1) ^ E) + C₀`.
The independent-space extension `CountingSparsify.exists_computableInO_search_polySpace` instead
starts from one total certificate `ComputableInOWithOutput g encCNF encNat t s`, with separate
quantitative
promises for sparse width-`≤ k` leaf inputs. It preserves this exponential time envelope and gives
polynomial workspace in the full `encCNF` length. Initialization, every traversal prefix including
the terminal state, the binary clock, retained declared variables, and the final output are charged.
All parameters `M`, `K`, `k`, `B`, and `L_coeff` are fixed before the machine is chosen; runtime
parameter uniformity and the native subexponential counting endpoint remain separate obligations.

## Main definitions

* `Cslib.Complexity.CountingSparsify.State`, `Cslib.Complexity.CountingSparsify.leafWeight`,
  `Cslib.Complexity.CountingSparsify.leafUpdate`, `Cslib.Complexity.CountingSparsify.step`,
  `Cslib.Complexity.CountingSparsify.root`, `Cslib.Complexity.CountingSparsify.init`,
  `Cslib.Complexity.CountingSparsify.search`: the counting-sparsification search, which runs for
  `Cslib.Complexity.Sparsify.rounds` rounds.
* `Cslib.Complexity.CountingSparsify.occBound`: the sparse leaf clause-density bound
  `2 * ∑ j ∈ Finset.range K, countingThreshold M j`.
* `Cslib.Complexity.CountingSparsify.CountingTreeBound`: the fixed-parameter depth and leaf-count
  hypotheses for `countingRule` (a library adaptation of Appendix A.2–A.3).

## Main results

* `Cslib.Complexity.CountingSparsify.search_eq_modelCount`,
  `Cslib.Complexity.CountingSparsify.search_eq_ite_modelCount`: the search computes `φ.modelCount`
  on formulas of width `≤ k` (and `0` otherwise).
* `Cslib.Complexity.CountingSparsify.search_eq_ite_modelCount_of_normalized`: correctness only
  requires the leaf counter to be exact on normalized sparse formulas within the search's
  support and clause-count bounds.
* `Cslib.Complexity.CountingSparsify.searchDeclaredWith_eq_ite_modelCountOn_of_normalized`:
  the same invariant-restricted correctness contract for declared-variable counting, with either
  occurring-variable or declared-variable leaf counts. These are semantic extensions; native
  totality and resource certificates remain separate requirements.
* `Cslib.Complexity.CountingSparsify.acceptCount_search_error_le` and
  `Cslib.Complexity.CountingSparsify.acceptCount_search_pos_error_le`: shared-seed error bounds
  for exact model counting and for detecting satisfiability by testing the result for positivity.
* `Cslib.Complexity.CountingSparsify.searchDeclaredWith_pos_iff_of_normalized`: search
  positivity is a satisfiability test when the leaf routine only detects satisfiability.
* `Cslib.Complexity.CountingSparsify.exists_computableInO_search`: native
  `ComputableInOWithOutput ... T T`
  time-and-space transfer certificate for `CountingSparsify.search`.
* `Cslib.Complexity.CountingSparsify.exists_computableInO_search_polySpace`: the same time envelope
  with independent polynomial workspace, from separately promised leaf time and workspace.
* `Cslib.Complexity.CountingSparsify.stepWith`,
  `Cslib.Complexity.CountingSparsify.iterate_stepWith_fst`,
  `Cslib.Complexity.CountingSparsify.iterate_stepWith_countingThreshold`: the step with a captured
  runtime context, which keeps the context and agrees with `step` at the context's base.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Section 6.4,
  Lemma 6.3 and Proposition 6.4 (pp. 43–44) and Appendix A (pp. 44–47).
* [MITHardnessGroup2026SH], v2, §2.2, Corollary 2.3.
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification Turing.MultiTapeTM
open scoped List

namespace CountingSparsify

open ClauseSet.Sparsification (CountingBranchingRule)
open Sparsify (rounds computableInPolyTime_rounds length_encNat_rounds rounds_add_one_le)

/-! ### The counting-sparsification search -/

/-- A state of the counting-sparsification search: the declared (occurring) variable count
`numVars` (encoded in unary), the stack of formulas `stack`, and the binary accumulator `acc`
capped at `2 ^ numVars`. -/
structure State where
  /-- Number of variables retained from the root formula (encoded in unary). -/
  numVars : ℕ
  /-- Active depth-first stack of formulas still to process. -/
  stack : List (CNF ℕ)
  /-- Accumulated model count, capped at `2 ^ numVars`. -/
  acc : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encodes `CountingSparsify.State` with `numVars` in unary, `stack` as a framed list of CNFs,
and `acc` in binary; encoded words match
`encProd encUnary (encProd (encList encCNF) encNat)`. -/
enc_structure encState : State where
  numVars : encUnary,
  stack : (encList encCNF),
  acc : encNat

/-- Weight a leaf's occurring-variable model count `c` by `2 ^ (n - ψ.numVars)` for the unused
declared variables. -/
def leafWeight (n : ℕ) (ψ : CNF ℕ) (c : ℕ) : ℕ :=
  2 ^ (n - ψ.distinctVars.length) * c

/-- Update the search state when the top of the stack is a sparse leaf with occurring-variable
count `c`, popping the leaf and adding its weighted count (capped at `2 ^ s.numVars`). -/
def leafUpdate (s : State) (c : ℕ) : State :=
  ⟨s.numVars, s.stack.tail,
    min (2 ^ s.numVars) (s.acc + leafWeight s.numVars (s.stack.headD []) c)⟩

/-- One step of the depth-first search of the counting-sparsification tree, for threshold base `M`
and width `K`: a sparse formula on top of the stack is popped and weighted by `leafWeight` applied
to the leaf counter `g`; any other formula on top is replaced by its two counting children
(`countingNext`). -/
def step (M K : ℕ) (g : CNF ℕ → ℕ) (s : State) : State :=
  if s.stack.isEmpty then s
  else if isSparse (countingThreshold M) K (s.stack.headD []) then
    leafUpdate s (g (s.stack.headD []))
  else
    ⟨s.numVars,
      countingNext (countingThreshold M) K (s.stack.headD []) false ::
        countingNext (countingThreshold M) K (s.stack.headD []) true :: s.stack.tail,
      s.acc⟩

/-- The root of the counting-sparsification search: the nontautological normal form
(`countingNormalize`) of a formula of width `k`, and the unsatisfiable formula `[[]]` otherwise. -/
def root (k : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  if φ.all fun c => decide (c.length ≤ k) then countingNormalize φ else [[]]

/-- The initial state of the counting-sparsification search on `φ`. -/
def init (k : ℕ) (φ : CNF ℕ) : State :=
  ⟨φ.distinctVars.length, [root k φ], 0⟩

/-- **The counting-sparsification search**: run `step M K g` for `rounds B φ` rounds from
`init k φ`, and report the accumulated model count. -/
def search (M K k B : ℕ) (g : CNF ℕ → ℕ) (φ : CNF ℕ) : ℕ :=
  ((step M K g)^[rounds B φ] (init k φ)).acc

/-! ### Agreement with the depth-first tree search -/

variable {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)

/-- The list-level counting branching rule for width `K` and thresholds `countingThreshold M`. -/
abbrev rule : CountingBranchingRule (countingThreshold M) ℕ {ψ : CNF ℕ // CountingNormalized K ψ} :=
  CNF.Sparsification.countingRule (one_le_countingThreshold hM) hK

include hM hK in
private theorem step_map (g : CNF ℕ → ℕ) (n : ℕ)
    (stk : List {ψ : CNF ℕ // CountingNormalized K ψ}) (acc : ℕ) :
    step M K g ⟨n, stk.map Subtype.val, acc⟩ =
      let p := (rule hM hK).tree.searchStep
        (fun acc t => min (2 ^ n) (acc + leafWeight n t.val (g t.val)))
        (stk, acc)
      ⟨n, p.1.map Subtype.val, p.2⟩ := by
  cases stk with
  | nil => rfl
  | cons s rest =>
    cases hsp : isSparse (countingThreshold M) K s.val <;>
      simp [step, leafUpdate, BinaryBranching.searchStep,
        ← isSparse_eq_true_iff (one_le_countingThreshold hM) s.property.toNormalized, hsp,
        rule, CNF.Sparsification.countingRule]

include hM hK in
private theorem iterate_step_map (g : CNF ℕ → ℕ) (r n : ℕ)
    (stk : List {ψ : CNF ℕ // CountingNormalized K ψ}) (acc : ℕ) :
    (step M K g)^[r] ⟨n, stk.map Subtype.val, acc⟩ =
      let p := ((rule hM hK).tree.searchStep
        (fun acc t => min (2 ^ n) (acc + leafWeight n t.val (g t.val))))^[r] (stk, acc)
      ⟨n, p.1.map Subtype.val, p.2⟩ :=
  (Function.Semiconj.iterate_right (f := fun p : List {ψ : CNF ℕ // CountingNormalized K ψ} × ℕ =>
      (⟨n, p.1.map Subtype.val, p.2⟩ : State))
    (fun (stk, acc) => (step_map hM hK g n stk acc).symm) r (stk, acc)).symm

/-! ### The root -/

theorem countingNormalized_root {k : ℕ} (hkK : k ≤ K) (φ : CNF ℕ) :
    CountingNormalized K (root k φ) := by
  unfold root
  split_ifs with h
  · exact countingNormalized_countingNormalize fun C hC =>
      (decide_eq_true_eq.mp (List.all_eq_true.mp h C hC)).trans hkK
  · exact ⟨⟨by simp, by simp, by simp,
      by simp [CNF.toClauseSet, ClauseSet.Sparsification.Reduced]⟩, by simp [Nontautological]⟩

private theorem length_le_of_mem_root (k : ℕ) (φ : CNF ℕ) {C : Clause ℕ} (hC : C ∈ root k φ) :
    C.length ≤ k := by
  unfold root at hC
  split_ifs at hC with h
  · exact (countingNormalized_countingNormalize (by simpa using h)).length_le C hC
  · simp_all

/-- The root as a state of the list-level counting branching rule. -/
def rootState {k : ℕ} (hkK : k ≤ K) (φ : CNF ℕ) : {ψ : CNF ℕ // CountingNormalized K ψ} :=
  ⟨root k φ, countingNormalized_root hkK φ⟩

private theorem mem_vars_of_mem_root {k : ℕ} {φ : CNF ℕ} :
    ∀ C ∈ root k φ, ∀ l ∈ C, l.1 ∈ φ.vars.toFinset := by
  intro C hC l hl
  unfold root at hC
  split_ifs at hC with h
  · exact mem_vars_of_mem_countingNormalize C.toFinset (mem_toClauseSet.mpr ⟨C, hC, rfl⟩)
      l (List.mem_toFinset.mpr hl)
  · simp_all

/-! ### The states of the tree -/

/-- The bound `2 ∑_{j < K} countingThreshold M j` on the occurrences of a variable in a sparse
formula. -/
def occBound (K M : ℕ) : ℕ := 2 * ∑ j ∈ Finset.range K, countingThreshold M j

section Tree

variable {k : ℕ} (hkK : k ≤ K) {φ : CNF ℕ} {w : List Bool}
include hM hK hkK

private theorem mem_vars_of_mem_walk (w : List Bool) :
    ∀ C ∈ ((rule hM hK).tree.walk (rootState hkK φ) w).val, ∀ l ∈ C, l.1 ∈ φ.vars.toFinset :=
  support_walk_countingRule (one_le_countingThreshold hM) hK mem_vars_of_mem_root w

theorem vars_walk_subset (w : List Bool) :
    ((rule hM hK).tree.walk (rootState hkK φ) w).val.vars.toFinset ⊆ φ.vars.toFinset := by
  intro v hv
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨C, hC, hlC⟩ := List.mem_flatten.mp hl
  exact mem_vars_of_mem_walk hM hK hkK w C hC l hlC

theorem numVars_walk_le (w : List Bool) :
    ((rule hM hK).tree.walk (rootState hkK φ) w).val.numVars ≤ φ.numVars :=
  Finset.card_le_card (vars_walk_subset hM hK hkK w)

/-- Every state reached along a node word of length at most `h` has at most `φ.length + 1 + K * h`
clauses. -/
theorem length_walk_le (hw : (rule hM hK).tree.IsNodeWord (rootState hkK φ) w)
    {h : ℕ} (hwlen : w.length ≤ h) :
    ((rule hM hK).tree.walk (rootState hkK φ) w).val.length ≤ φ.length + 1 + K * h := by
  have hcard := CountingBranchingRule.card_walk_le (one_le_countingThreshold hM)
    (rootState hkK φ).property.card_le hw
  rw [← ((rule hM hK).tree.walk (rootState hkK φ) w).property.card_toClauseSet]
  refine hcard.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_left K hwlen))
  refine (rootState hkK φ).property.card_toClauseSet.trans_le ?_
  unfold rootState root
  split_ifs
  exacts [(length_countingNormalize_le φ).trans (Nat.le_succ _), by simp]

/-- **Sparse leaves are small.** The sparse states of the counting-sparsification tree have at most
`occBound K M * φ.numVars + 1` clauses. -/
theorem length_walk_le_of_isSparse
    (hs : isSparse (countingThreshold M) K
      ((rule hM hK).tree.walk (rootState hkK φ) w).val = true) :
    ((rule hM hK).tree.walk (rootState hkK φ) w).val.length ≤ occBound K M * φ.numVars + 1 := by
  set ψ := (rule hM hK).tree.walk (rootState hkK φ) w
  rw [← ψ.property.card_toClauseSet]
  refine ClauseSet.Sparsification.card_le_of_sparse (one_le_countingThreshold hM)
    ((isSparse_eq_true_iff (one_le_countingThreshold hM) ψ.property.toNormalized).mp hs)
    ψ.property.card_le φ.vars.toFinset fun C' hC' l hl => ?_
  obtain ⟨C, hC, rfl⟩ := mem_toClauseSet.mp hC'
  exact mem_vars_of_mem_walk hM hK hkK w C hC l (List.mem_toFinset.mp hl)

/-- Every state of the tree has clause width at most `k` (for every `φ : CNF ℕ` and every `k : ℕ`,
including `k = 0`). -/
theorem length_le_of_mem_walk (hw : (rule hM hK).tree.IsNodeWord (rootState hkK φ) w)
    {C : Clause ℕ} (hC : C ∈ ((rule hM hK).tree.walk (rootState hkK φ) w).val) : C.length ≤ k := by
  set ψ := (rule hM hK).tree.walk (rootState hkK φ) w
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · cases w with
    | nil => exact length_le_of_mem_root 0 φ hC
    | cons b u =>
      refine absurd (fun c H hH => ?_) hw.1
      obtain ⟨D', hD'⟩ := hH.flower_nonempty (one_le_countingThreshold hM)
      obtain ⟨hD'root, rfl, -⟩ := ClauseSet.Sparsification.mem_flower.mp hD'
      obtain ⟨D, hD, rfl⟩ := mem_toClauseSet.mp hD'root
      linarith [hH.1, hH.2.1, (List.toFinset_card_le D).trans (length_le_of_mem_root 0 φ hD)]
  · rw [← List.toFinset_card_of_nodup (ψ.property.nodup C hC)]
    refine CountingBranchingRule.card_le_of_mem_walk (R := rule hM hK)
      (one_le_countingThreshold hM) (fun D' hD' => ?_) hw C.toFinset
      (mem_toClauseSet.mpr ⟨C, hC, rfl⟩)
    obtain ⟨D, hD, rfl⟩ := mem_toClauseSet.mp hD'
    exact (List.toFinset_card_le D).trans (length_le_of_mem_root k φ hD)

private theorem isLeafWord_props (hw : (rule hM hK).tree.IsLeafWord (rootState hkK φ) w) :
    let ψ := ((rule hM hK).tree.walk (rootState hkK φ) w).val
    (∀ C ∈ ψ, C.length ≤ k) ∧
    isSparse (countingThreshold M) K ψ = true ∧
    ψ.vars.toFinset ⊆ φ.vars.toFinset ∧
    ψ.length ≤ occBound K M * φ.numVars + 1 := by
  set ψ := (rule hM hK).tree.walk (rootState hkK φ) w
  have hsp : isSparse (countingThreshold M) K ψ.val = true :=
    (isSparse_eq_true_iff (one_le_countingThreshold hM) ψ.property.toNormalized).mpr hw.isLeaf_walk
  exact ⟨fun _ hc => length_le_of_mem_walk hM hK hkK hw.isNodeWord hc, hsp,
    vars_walk_subset hM hK hkK w, length_walk_le_of_isSparse hM hK hkK hsp⟩

end Tree

/-! ### The run of the search -/

/-- The fixed-parameter quantitative depth and leaf-count hypotheses for the
counting-sparsification tree (a library adaptation of Appendix A.2–A.3, Lemmas A.2–A.3, pp. 46–47
[OpenAI2026ETH]): from any `CountingNormalized K` root formula `ψ` whose
occurring variables lie in a finite set `declared` of size `N = declared.card`, every leaf word of
`rule hM hK` has length at most `L_coeff * N`, and any finset of leaf words has cardinality at
most `2 ^ (N / B + 1)`. `countingTreeBound_of_budget` proves them with
`L_coeff = countingDepthCoeff K M` for `2 ≤ M` and `1 ≤ B` under an integer parameter budget, and
`countingTreeBound_countingThresholdBase` proves them, with the same `L_coeff`, at
`M = countingThresholdBase K B` for every `1 ≤ B`. -/
def CountingTreeBound (M K B L_coeff : ℕ) (hM : 1 ≤ M) (hK : 1 ≤ K) : Prop :=
  ∀ (ψ : {ψ : CNF ℕ // CountingNormalized K ψ}) (declared : Finset ℕ),
    (∀ C ∈ ψ.val, ∀ l ∈ C, l.1 ∈ declared) →
    (∀ w, (rule hM hK).tree.IsLeafWord ψ w → w.length ≤ L_coeff * declared.card) ∧
    ∀ W : Finset (List Bool), (∀ w ∈ W, (rule hM hK).tree.IsLeafWord ψ w) →
      W.card ≤ 2 ^ (declared.card / B + 1)

open Classical in
/-- **The run of the counting-sparsification search.** Under `CountingTreeBound`, after
`rounds B φ` rounds the stack is empty and the accumulator records the capped sum of `leafWeight`
over the leaf words of `rootState hkK φ`. At every round `i`, the stack holds at most
`L_coeff * φ.numVars + 1` nodes of depth at most `L_coeff * φ.numVars`, and the accumulator is at
most `2 ^ φ.numVars`. -/
theorem iterate_step (hM2 : 2 ≤ M) {k B L_coeff : ℕ} (hkK : k ≤ K)
    (hTB : CountingTreeBound M K B L_coeff hM hK) (g : CNF ℕ → ℕ) (φ : CNF ℕ) :
    (∃ W : Finset (List Bool),
      (∀ w, w ∈ W ↔ (rule hM hK).tree.IsLeafWord (rootState hkK φ) w) ∧
      (step M K g)^[rounds B φ] (init k φ) =
        ⟨φ.distinctVars.length, [], min (2 ^ φ.distinctVars.length)
          (∑ w ∈ W, leafWeight φ.distinctVars.length
            ((rule hM hK).tree.walk (rootState hkK φ) w).val
            (g ((rule hM hK).tree.walk (rootState hkK φ) w).val))⟩) ∧
    ∀ i, ∃ (stk : List {ψ : CNF ℕ // CountingNormalized K ψ}) (acc : ℕ),
      (step M K g)^[i] (init k φ) = ⟨φ.distinctVars.length, stk.map Subtype.val, acc⟩ ∧
      stk.length ≤ L_coeff * φ.numVars + 1 ∧
      acc ≤ 2 ^ φ.numVars ∧
      ∀ t ∈ stk, ∃ w, (rule hM hK).tree.IsNodeWord (rootState hkK φ) w ∧
        w.length ≤ L_coeff * φ.numVars ∧ (rule hM hK).tree.walk (rootState hkK φ) w = t := by
  set R := rule hM hK
  set s₀ := rootState hkK φ
  set n := φ.distinctVars.length
  let stepAcc (acc : ℕ) (t : {ψ : CNF ℕ // CountingNormalized K ψ}) :=
    min (2 ^ n) (acc + leafWeight n t.val (g t.val))
  have hn_eq : n = φ.numVars := CNF.length_distinctVars φ
  obtain ⟨hlen, hWbound⟩ := hTB s₀ φ.vars.toFinset mem_vars_of_mem_root
  obtain ⟨L, hnd, hL, N, hN, h⟩ := R.tree.exists_iterate_searchStep
    (CountingBranchingRule.tree_terminating fun _ => two_le_countingThreshold hM2)
    stepAcc s₀ hlen
  have hW (w : List Bool) : w ∈ L.toFinset ↔ R.tree.IsLeafWord s₀ w := by rw [List.mem_toFinset, hL]
  have hNr : N ≤ rounds B φ := by
    have : L.length ≤ 2 ^ (φ.numVars / B + 1) :=
      List.toFinset_card_of_nodup hnd ▸ hWbound _ fun w hw => (hW w).mp hw
    rw [rounds, CNF.length_distinctVars, pow_succ]
    omega
  obtain ⟨hfin, hmid⟩ := h [] 0
  have hge {m : ℕ} (hm : N ≤ m) : (step M K g)^[m] (init k φ) = ⟨n, [], min (2 ^ n)
      (∑ w ∈ L.toFinset, leafWeight n (R.tree.walk s₀ w).val (g (R.tree.walk s₀ w).val))⟩ := by
    rw [show m = (m - N) + N by omega, Function.iterate_add_apply,
      show init k φ = ⟨n, [s₀].map Subtype.val, 0⟩ from rfl, iterate_step_map hM hK, hfin]
    simp only [stepAcc, List.foldl_min_add_eq _ _ (Nat.zero_le _), zero_add,
      List.sum_toFinset _ hnd, List.map_map, Function.comp_def, List.map_nil]
    exact Function.iterate_fixed (f := step M K g) rfl (m - N)
  refine ⟨⟨L.toFinset, hW, hge hNr⟩, fun i => ?_⟩
  by_cases hi : i ≤ N
  · obtain ⟨stk, L', -, heq, hstk, hmem⟩ := hmid i hi
    refine ⟨stk, (L'.map (R.tree.walk s₀)).foldl stepAcc 0, ?_, hstk,
      (List.foldl_min_add_eq _ _ (Nat.zero_le _) _).symm ▸ hn_eq ▸ Nat.min_le_left _ _, hmem⟩
    rw [show init k φ = ⟨n, [s₀].map Subtype.val, 0⟩ from rfl, iterate_step_map hM hK, heq]
    simp
  · exact ⟨[], _, hge (by omega), by simp, hn_eq ▸ Nat.min_le_left _ _, by simp⟩

include hM hK in
/-- **Correctness from the invariants of sparse leaves.** The counter need only be exact on
normalized sparse formulas of width at most `k`, supported on the input's variables, with at most
`occBound K M * φ.numVars + 1` clauses. Its values outside this domain do not affect the result.
The additive `1` includes the normalized contradiction `[[]]` when the input has no variables. -/
theorem search_eq_ite_modelCount_of_normalized (hM2 : 2 ≤ M) {k B L_coeff : ℕ} (hkK : k ≤ K)
    (hTB : CountingTreeBound M K B L_coeff hM hK) {g : CNF ℕ → ℕ} {φ : CNF ℕ}
    (hg : ∀ ψ : CNF ℕ, CountingNormalized K ψ → (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true →
      ψ.vars.toFinset ⊆ φ.vars.toFinset →
      ψ.length ≤ occBound K M * φ.numVars + 1 → g ψ = ψ.modelCount) :
    search M K k B g φ =
      if (φ.all fun c => decide (c.length ≤ k)) then φ.modelCount else 0 := by
  classical
  obtain ⟨⟨W, hW, hfin⟩, -⟩ := iterate_step hM hK hM2 hkK hTB g φ
  simp only [search, hfin]
  rw [sum_leafWords_countingRule_modelCountOn (one_le_countingThreshold hM)
      (fun _ => two_le_countingThreshold hM2) hK φ.vars.toFinset
      (f := fun t => leafWeight φ.distinctVars.length t.val (g t.val))
      (rootState hkK φ) (fun w hw => ?_) hW,
    CNF.length_distinctVars]
  · unfold rootState root
    split_ifs with hφ
    · rw [modelCountOn_countingNormalize, CNF.modelCountOn_vars]
      exact Nat.min_eq_right φ.modelCount_le_two_pow_numVars
    · simp [CNF.modelCountOn_eq_zero_of_nil_mem]
  · obtain ⟨hw', hsp, hsub, hlen⟩ := isLeafWord_props hM hK hkK hw
    rw [leafWeight, hg _ ((rule hM hK).tree.walk (rootState hkK φ) w).property hw' hsp hsub hlen,
      CNF.length_distinctVars, CNF.length_distinctVars]
    exact (CNF.modelCountOn_eq_mul_modelCount _ φ.vars.toFinset hsub).symm

include hM hK in
/-- **The search computes the model count (occurring-variable support promise).** If `g` computes
`ψ.modelCount` on sparse formulas `ψ` of width at most `k` whose occurring variables lie in
`φ.vars.toFinset`, then `search M K k B g φ` returns `φ.modelCount` on formulas of width at most `k`
and `0` otherwise. -/
theorem search_eq_ite_modelCount_of_subset (hM2 : 2 ≤ M) {k B L_coeff : ℕ} (hkK : k ≤ K)
    (hTB : CountingTreeBound M K B L_coeff hM hK) {g : CNF ℕ → ℕ} {φ : CNF ℕ}
    (hg : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true →
      ψ.vars.toFinset ⊆ φ.vars.toFinset → g ψ = ψ.modelCount) :
    search M K k B g φ =
      if (φ.all fun c => decide (c.length ≤ k)) then φ.modelCount else 0 :=
  search_eq_ite_modelCount_of_normalized hM hK hM2 hkK hTB
    fun ψ _ hw hsp hsub _ => hg ψ hw hsp hsub

include hM hK in
/-- **The search computes the model count.** If `g` computes `ψ.modelCount` on sparse formulas `ψ`
of width at most `k`, then `search M K k B g φ` returns `φ.modelCount` on formulas of width at most
`k` and `0` otherwise. -/
theorem search_eq_ite_modelCount (hM2 : 2 ≤ M) {k B L_coeff : ℕ} (hkK : k ≤ K)
    (hTB : CountingTreeBound M K B L_coeff hM hK) {g : CNF ℕ → ℕ}
    (hg : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true → g ψ = ψ.modelCount)
    (φ : CNF ℕ) :
    search M K k B g φ =
      if (φ.all fun c => decide (c.length ≤ k)) then φ.modelCount else 0 :=
  search_eq_ite_modelCount_of_subset hM hK hM2 hkK hTB fun ψ hw hsp _ => hg ψ hw hsp

include hM hK in
/-- **The search computes `φ.modelCount` on formulas of width at most `k`.** -/
theorem search_eq_modelCount (hM2 : 2 ≤ M) {k B L_coeff : ℕ} (hkK : k ≤ K)
    (hTB : CountingTreeBound M K B L_coeff hM hK) {g : CNF ℕ → ℕ}
    (hg : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true → g ψ = ψ.modelCount)
    {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ k) :
    search M K k B g φ = φ.modelCount := by
  simp [search_eq_ite_modelCount hM hK hM2 hkK hTB hg φ,
    List.all_eq_true.mpr fun c hc => decide_eq_true (hφ c hc)]

include hM hK in
private theorem search_pos_iff_exists_leaf (hM2 : 2 ≤ M) {k B L_coeff : ℕ} (hkK : k ≤ K)
    (hTB : CountingTreeBound M K B L_coeff hM hK) (g : CNF ℕ → ℕ) (φ : CNF ℕ)
    {W : Finset (List Bool)}
    (hW : ∀ w, w ∈ W ↔ (rule hM hK).tree.IsLeafWord (rootState hkK φ) w) :
    0 < search M K k B g φ ↔
      ∃ w ∈ W, 0 < g ((rule hM hK).tree.walk (rootState hkK φ) w).val := by
  obtain ⟨⟨U, hU, hfin⟩, -⟩ := iterate_step hM hK hM2 hkK hTB g φ
  rw [show W = U from Finset.ext fun w => (hW w).trans (hU w).symm]
  simp only [search, hfin, lt_min_iff, Nat.two_pow_pos, true_and, Finset.sum_pos_iff,
    leafWeight, CanonicallyOrderedAdd.mul_pos]

include hM hK in
private theorem search_pos_iff_of_normalized (hM2 : 2 ≤ M) {k B L_coeff : ℕ} (hkK : k ≤ K)
    (hTB : CountingTreeBound M K B L_coeff hM hK) {g : CNF ℕ → ℕ} {φ : CNF ℕ}
    (hφ : ∀ c ∈ φ, c.length ≤ k)
    (hg : ∀ ψ : CNF ℕ, CountingNormalized K ψ → (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true →
      ψ.vars.toFinset ⊆ φ.vars.toFinset →
      ψ.length ≤ occBound K M * φ.numVars + 1 → (0 < g ψ ↔ ψ.Satisfiable)) :
    0 < search M K k B g φ ↔ φ.Satisfiable := by
  classical
  obtain ⟨⟨W, hW, -⟩, -⟩ := iterate_step hM hK hM2 hkK hTB g φ
  rw [← CNF.modelCount_pos_iff,
    ← search_eq_modelCount hM hK hM2 hkK hTB (fun _ _ _ => rfl) hφ,
    search_pos_iff_exists_leaf hM hK hM2 hkK hTB g φ hW,
    search_pos_iff_exists_leaf hM hK hM2 hkK hTB CNF.modelCount φ hW]
  exact exists_congr fun w => and_congr_right fun hw =>
    let ⟨hw', hsp, hsub, hlen⟩ := isLeafWord_props hM hK hkK ((hW w).mp hw)
    (hg _ ((rule hM hK).tree.walk (rootState hkK φ) w).property hw' hsp hsub hlen).trans
      CNF.modelCount_pos_iff.symm

/-! ### Polynomial-time parts -/

section PolyTime

open ComputableInPolyTime

private theorem computableInPolyTime_headCNF :
    ComputableInPolyTime (fun s : State => s.stack.headD []) encState encCNF :=
  (headD (encA := encCNF) []).comp (encState_stack_polyTime id')

/-- Popping a sparse leaf and adding its weighted count is polynomial-time. -/
theorem computableInPolyTime_leafUpdate :
    ComputableInPolyTime (fun p : State × ℕ => leafUpdate p.1 p.2)
      (encProd encState encNat) encState := by
  have hacc : ComputableInPolyTime (fun p : State × ℕ => min (2 ^ p.1.numVars)
      (p.1.acc + leafWeight p.1.numVars (p.1.stack.headD []) p.2))
      (encProd encState encNat) encNat := by
    unfold leafWeight
    exact binary_min' (by fun_prop) (by fun_prop)
  unfold leafUpdate
  fun_prop

private theorem computableInPolyTime_init (k : ℕ) :
    ComputableInPolyTime (init k) encCNF encState := by
  have hnorm := computableInPolyTime_countingNormalize encNat
  unfold init root encCNF
  fun_prop

end PolyTime

/-! ### Encoded state sizes -/

/-- A bound on the length of the encoded formulas in the counting-sparsification tree. -/
def nodeBound (K L_coeff : ℕ) (φ : CNF ℕ) : ℕ :=
  (φ.length + 1 + K * (L_coeff * φ.numVars)) * (2 * (K * (2 * (encCNF φ).length + 1)) + 1)

/-- A bound on the length of the encoded states of the counting-sparsification search. -/
def stateBound (K L_coeff : ℕ) (φ : CNF ℕ) : ℕ :=
  4 * φ.numVars + 4 * ((L_coeff * φ.numVars + 1) * (2 * nodeBound K L_coeff φ + 1)) + 10

/-- The number of occurring variables is at most the encoded length of the formula. -/
private theorem polyBounded_numVars :
    PolyBounded (fun φ : CNF ℕ => (encCNF φ).length) CNF.numVars :=
  PolyBounded.self.mono fun φ => φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)

/-- The encoded-node bound is polynomial in any input size that polynomially bounds both the
encoded formula length and the tree-depth coefficient. -/
theorem nodeBound_polyBounded {α : Type*} {size depth : α → ℕ} {φ : α → CNF ℕ} (K : ℕ)
    (hφ : PolyBounded size (fun x => (encCNF (φ x)).length))
    (hdepth : PolyBounded size depth) :
    PolyBounded size (fun x => nodeBound K (depth x) (φ x)) := by
  have hm := hφ.mono fun x => length_le_length_encList _ (φ x)
  growth_poly [polyBounded_numVars]

/-- `nodeBound` is polynomial in the encoded length of the formula at fixed depth coefficient. -/
theorem polyBounded_nodeBound (K L_coeff : ℕ) :
    PolyBounded (fun φ : CNF ℕ => (encCNF φ).length) (nodeBound K L_coeff) :=
  nodeBound_polyBounded K PolyBounded.self (PolyBounded.const L_coeff)

/-- `stateBound` is polynomial in the encoded length of the formula. -/
theorem polyBounded_stateBound (K L_coeff : ℕ) :
    PolyBounded (fun φ : CNF ℕ => (encCNF φ).length) (stateBound K L_coeff) := by
  unfold stateBound
  with_reducible growth_poly [polyBounded_numVars, polyBounded_nodeBound K L_coeff]

/-- The binary round counter has `φ.numVars / B + 3` digits, so its length is polynomial. -/
private theorem polyBounded_length_encNat_rounds (B : ℕ) :
    PolyBounded (fun φ : CNF ℕ => (encCNF φ).length) fun φ => (encNat (rounds B φ)).length := by
  growth_poly [length_encNat_rounds, polyBounded_numVars]

section Sizes

variable {k L_coeff : ℕ} (hkK : k ≤ K) {φ : CNF ℕ}
include hM hK hkK

theorem length_encCNF_walk_le {w : List Bool}
    (hw : (rule hM hK).tree.IsNodeWord (rootState hkK φ) w)
    (hwlen : w.length ≤ L_coeff * φ.numVars) :
    (encCNF ((rule hM hK).tree.walk (rootState hkK φ) w).val).length ≤ nodeBound K L_coeff φ := by
  set ψ := (rule hM hK).tree.walk (rootState hkK φ) w
  refine (length_encList_le _ ψ.val (b := K * (2 * (encCNF φ).length + 1)) fun C hC => ?_).trans
    (Nat.mul_le_mul_right _ (length_walk_le hM hK hkK hw hwlen))
  refine (length_encList_le _ C (b := (encCNF φ).length) fun l hl => ?_).trans
    (Nat.mul_le_mul_right _ (ψ.property.length_le C hC))
  obtain ⟨l', hl'F, hl'eq⟩ := List.mem_map.mp (List.mem_toFinset.mp
    (mem_vars_of_mem_walk hM hK hkK w C hC l hl))
  obtain ⟨D, hD, hl'D⟩ := List.mem_flatten.mp hl'F
  simpa only [encCNF, length_encProd, encBool_apply, List.length_singleton, hl'eq] using
    (length_le_encList_of_mem (encProd encNat encBool) hl'D).trans (length_le_encList_of_mem _ hD)

theorem length_encState_le {stk : List {ψ : CNF ℕ // CountingNormalized K ψ}} {acc : ℕ}
    (hstk : stk.length ≤ L_coeff * φ.numVars + 1) (hacc : acc ≤ 2 ^ φ.numVars)
    (hmem : ∀ t ∈ stk, ∃ w, (rule hM hK).tree.IsNodeWord (rootState hkK φ) w ∧
      w.length ≤ L_coeff * φ.numVars ∧ (rule hM hK).tree.walk (rootState hkK φ) w = t) :
    (encState ⟨φ.distinctVars.length, stk.map Subtype.val, acc⟩).length ≤
      stateBound K L_coeff φ := by
  have hlist' : (encList encCNF (stk.map Subtype.val)).length ≤
      (L_coeff * φ.numVars + 1) * (2 * nodeBound K L_coeff φ + 1) :=
    ((length_encList_le encCNF (stk.map Subtype.val) (b := nodeBound K L_coeff φ) fun ψ hψ => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hψ
      obtain ⟨w, hw, hwlen, rfl⟩ := hmem t ht
      exact length_encCNF_walk_le hM hK hkK hw hwlen).trans_eq
        (by rw [List.length_map])).trans (Nat.mul_le_mul_right _ hstk)
  have hacc' := length_encNat_le_of_le_two_pow hacc
  enc_len [encState_apply, encStateFields, CNF.length_distinctVars φ, stateBound]

end Sizes

include hM hK in
/-- **Packaged all-prefix invariants of `CountingSparsify.step`.**
Under `CountingTreeBound M K B L_coeff hM hK`, for every round `i : ℕ`:
1. the retained variable count `.numVars` is `φ.distinctVars.length` and the encoded state has
   length at most `stateBound K L_coeff φ` (with `φ.numVars + 1 ≤ stateBound K L_coeff φ`);
2. whenever the stack is nonempty and its top formula `ψ` is `(countingThreshold M, K)`-sparse,
   `ψ` has clause width `≤ k`, variable support contained in `φ.vars.toFinset`,
   `ψ.numVars ≤ φ.numVars`, `ψ.length ≤ occBound K M * φ.numVars + 1`, and
   `(encCNF ψ).length ≤ nodeBound K L_coeff φ`. -/
theorem iterate_step_prefix_bounds (hM2 : 2 ≤ M) {k B L_coeff : ℕ} (hkK : k ≤ K)
    (hTB : CountingTreeBound M K B L_coeff hM hK) (g : CNF ℕ → ℕ) (φ : CNF ℕ) (i : ℕ) :
    let s := (step M K g)^[i] (init k φ)
    s.numVars = φ.distinctVars.length ∧
    (encState s).length ≤ stateBound K L_coeff φ ∧
    φ.numVars + 1 ≤ stateBound K L_coeff φ ∧
    (s.stack.isEmpty = false ∧ isSparse (countingThreshold M) K (s.stack.headD []) = true →
      let ψ := s.stack.headD []
      (∀ c ∈ ψ, c.length ≤ k) ∧
      ψ.vars.toFinset ⊆ φ.vars.toFinset ∧
      ψ.numVars ≤ φ.numVars ∧
      ψ.length ≤ occBound K M * φ.numVars + 1 ∧
      (encCNF ψ).length ≤ nodeBound K L_coeff φ) := by
  obtain ⟨stk, acc, heq, hstk, hacc, hmem⟩ := (iterate_step hM hK hM2 hkK hTB g φ).2 i
  rw [heq]
  refine ⟨rfl, length_encState_le hM hK hkK hstk hacc hmem, by dsimp only [stateBound]; omega, ?_⟩
  intro hc
  cases stk with
  | nil => simp at hc
  | cons s rest =>
    obtain ⟨w, hw, hwlen, rfl⟩ := hmem s List.mem_cons_self
    simp only [List.map_cons, List.headD_cons] at hc ⊢
    exact ⟨fun _ => length_le_of_mem_walk hM hK hkK hw, vars_walk_subset hM hK hkK w,
      numVars_walk_le hM hK hkK w, length_walk_le_of_isSparse hM hK hkK hc.2,
      length_encCNF_walk_le hM hK hkK hw hwlen⟩

include hM hK in
private theorem acceptCount_search_readout_error_le {γ : Type} [BEq γ] [LawfulBEq γ]
    (readout : ℕ → γ) (hM2 : 2 ≤ M) {k B L_coeff : ℕ}
    (hkK : k ≤ K) (hTB : CountingTreeBound M K B L_coeff hM hK)
    {φ : CNF ℕ}
    (hcombine : ∀ (g : CNF ℕ → ℕ) (W : Finset (List Bool)),
      (∀ w, w ∈ W ↔ (rule hM hK).tree.IsLeafWord (rootState hkK φ) w) →
      (∀ w ∈ W,
        let ψ := ((rule hM hK).tree.walk (rootState hkK φ) w).val
        readout (g ψ) = readout ψ.modelCount) →
      readout (search M K k B g φ) = readout φ.modelCount)
    (V : CNF ℕ × List Bool → ℕ) (width : CNF ℕ → ℕ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hleaf : ∀ ψ : CNF ℕ, CountingNormalized K ψ → (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true → ψ.vars.toFinset ⊆ φ.vars.toFinset →
      ψ.length ≤ occBound K M * φ.numVars + 1 → (encCNF ψ).length ≤ nodeBound K L_coeff φ →
      width ψ ≤ n ∧ (acceptCount (fun p => readout (V p) != readout p.1.modelCount)
        ψ (width ψ) : ℝ) ≤ ε * (2 : ℝ) ^ width ψ) :
    (acceptCount (fun p => readout (search M K k B
      (fun ψ => V (ψ, p.2.take (width ψ))) p.1) != readout p.1.modelCount) φ n : ℝ) ≤
      (2 : ℝ) ^ (φ.numVars / B + 1) * (ε * (2 : ℝ) ^ n) := by
  classical
  obtain ⟨⟨W, hW, -⟩, -⟩ := iterate_step hM hK hM2 hkK hTB CNF.modelCount φ
  obtain ⟨hlen, hcard⟩ := hTB (rootState hkK φ) φ.vars.toFinset mem_vars_of_mem_root
  let leaf (w : List Bool) := ((rule hM hK).tree.walk (rootState hkK φ) w).val
  have hbounds (w : List Bool) (hw : w ∈ W) :=
    let hw' := (hW w).mp hw
    let ⟨hwidth, hs, hsub, hcl⟩ := isLeafWord_props hM hK hkK hw'
    hleaf _ ((rule hM hK).tree.walk (rootState hkK φ) w).property hwidth hs hsub hcl
      (length_encCNF_walk_le hM hK hkK hw'.isNodeWord (hlen w hw'))
  let err (p : CNF ℕ × List Bool) := readout (search M K k B
    (fun ψ => V (ψ, p.2.take (width ψ))) p.1) != readout p.1.modelCount
  have hcount : (acceptCount err φ n : ℝ) ≤ ∑ w ∈ W, (2 : ℝ) ^ (n - width (leaf w)) *
      (acceptCount (fun p => readout (V (leaf w, p.2)) != readout (leaf w).modelCount)
        φ (width (leaf w)) : ℝ) := by
    exact_mod_cast acceptCount_le_sum_of_take_cover W
      (fun w p => readout (V (leaf w, p.2)) != readout (leaf w).modelCount) (width ∘ leaf) err φ n
      (fun w hw => (hbounds w hw).1) fun seed _ herr =>
        by_contra fun hnone => bne_iff_ne.mp herr (hcombine _ W hW fun w hw =>
          by_contra fun hne => hnone ⟨w, hw, bne_iff_ne.mpr hne⟩)
  refine hcount.trans ((Finset.sum_le_sum (g := fun _ => ε * (2 : ℝ) ^ n) fun w hw => ?_).trans ?_)
  · refine (mul_le_mul_of_nonneg_left (hbounds w hw).2 (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (hbounds w hw).1]
  · rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast hcard W fun w hw => (hW w).mp hw

include hM hK in
/-- The counting-sparsification search detects satisfiability by testing its output for
positivity. With a shared seed, its error fraction is at most
`2 ^ (φ.numVars / B + 1) * ε` when each leaf routine has error fraction at most `ε`.
The leaf contract includes the root's variable support, the leaf clause bound, and the
encoded-length bound, so a shared seed can cover lengths that depend on the leaf encoding.
For a valid declared input the same positivity test applies to `searchDeclaredWith` by
`searchDeclaredWith_eq_ite_mul`. -/
theorem acceptCount_search_pos_error_le (hM2 : 2 ≤ M) {k B L_coeff : ℕ}
    (hkK : k ≤ K) (hTB : CountingTreeBound M K B L_coeff hM hK)
    {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ k)
    (V : CNF ℕ × List Bool → ℕ) (width : CNF ℕ → ℕ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hleaf : ∀ ψ : CNF ℕ, CountingNormalized K ψ → (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true → ψ.vars.toFinset ⊆ φ.vars.toFinset →
      ψ.length ≤ occBound K M * φ.numVars + 1 → (encCNF ψ).length ≤ nodeBound K L_coeff φ →
      width ψ ≤ n ∧ (acceptCount (fun p => decide (0 < V p) != decide (0 < p.1.modelCount))
        ψ (width ψ) : ℝ) ≤ ε * (2 : ℝ) ^ width ψ) :
    (acceptCount (fun p => decide (0 < search M K k B
      (fun ψ => V (ψ, p.2.take (width ψ))) p.1) != decide (0 < p.1.modelCount)) φ n : ℝ) ≤
      (2 : ℝ) ^ (φ.numVars / B + 1) * (ε * (2 : ℝ) ^ n) := by
  refine acceptCount_search_readout_error_le hM hK (fun n => decide (0 < n)) hM2 hkK hTB
    (fun g W hW heq => Bool.eq_iff_iff.mpr ?_) V width n hε hleaf
  simp only [decide_eq_true_eq]
  rw [← search_eq_modelCount hM hK hM2 hkK hTB (fun _ _ _ => rfl) hφ,
    search_pos_iff_exists_leaf hM hK hM2 hkK hTB g φ hW,
    search_pos_iff_exists_leaf hM hK hM2 hkK hTB CNF.modelCount φ hW]
  exact exists_congr fun w => and_congr_right fun hw => by
    simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp (heq w hw)

include hM hK in
/-- Counting sparsification on a shared uniform seed returns the exact model count except
with probability at most `2 ^ (φ.numVars / B + 1) * ε`. Each leaf reads a prefix of its
own prescribed width and returns the count over its occurring variables. The search supplies
the multiplicities for variables omitted from the leaf. -/
theorem acceptCount_search_error_le (hM2 : 2 ≤ M) {k B L_coeff : ℕ}
    (hkK : k ≤ K) (hTB : CountingTreeBound M K B L_coeff hM hK)
    {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ k)
    (V : CNF ℕ × List Bool → ℕ) (width : CNF ℕ → ℕ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hleaf : ∀ ψ : CNF ℕ, CountingNormalized K ψ → (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true → ψ.vars.toFinset ⊆ φ.vars.toFinset →
      ψ.length ≤ occBound K M * φ.numVars + 1 → (encCNF ψ).length ≤ nodeBound K L_coeff φ →
      width ψ ≤ n ∧ (acceptCount (fun p => V p != p.1.modelCount)
        ψ (width ψ) : ℝ) ≤ ε * (2 : ℝ) ^ width ψ) :
    (acceptCount (fun p => search M K k B
      (fun ψ => V (ψ, p.2.take (width ψ))) p.1 != p.1.modelCount) φ n : ℝ) ≤
      (2 : ℝ) ^ (φ.numVars / B + 1) * (ε * (2 : ℝ) ^ n) := by
  refine acceptCount_search_readout_error_le hM hK id hM2 hkK hTB
    (fun g W hW heq => ?_) V width n hε hleaf
  obtain ⟨⟨U, hU, hrun⟩, -⟩ := iterate_step hM hK hM2 hkK hTB g φ
  obtain ⟨⟨U', hU', hcount⟩, -⟩ := iterate_step hM hK hM2 hkK hTB CNF.modelCount φ
  rw [id_eq, ← search_eq_modelCount hM hK hM2 hkK hTB (fun _ _ _ => rfl) hφ, search, search,
    hrun, hcount, show U = W from Finset.ext fun w => (hU w).trans (hW w).symm,
    show U' = W from Finset.ext fun w => (hU' w).trans (hW w).symm]
  exact congrArg (min _) (Finset.sum_congr rfl fun w hw => congrArg _ (heq w hw))

/-! ### Independent time and workspace of the counting-sparsification search -/

include hM hK in
/-- The same prefix invariant bounds step time and workspace separately, including the terminal
empty stack, capped accumulator, retained declared-variable count, and binary loop clock, and
combines the time bound via `search_exp_time_bound`. -/
private theorem exists_computableInO_search_resources (hM2 : 2 ≤ M)
    {k B L_coeff : ℕ} (hkK : k ≤ K)
    (hTB : CountingTreeBound M K B L_coeff hM hK)
    {g : CNF ℕ → ℕ} {t u Q : CNF ℕ → ℕ}
    (hg : ComputableInOWithOutput g encCNF encNat t u)
    (hg_le : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true → g ψ ≤ 2 ^ ψ.numVars)
    {δ : ℝ} (hδ : 0 ≤ δ) {c e : ℕ}
    (ht : ∀ ψ : CNF ℕ, (∀ C ∈ ψ, C.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true →
      (t ψ : ℝ) ≤ c * (2 ^ (δ * ψ.length) * ((encCNF ψ).length + 1) ^ e) + c)
    (hu : ∀ φ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true →
      ψ.length ≤ occBound K M * φ.numVars + 1 →
      (encCNF ψ).length ≤ nodeBound K L_coeff φ → u ψ ≤ Q φ) :
    ∃ d dn di C₀ E : ℕ, ComputableInOWithOutput (search M K k B g) encCNF encNat
      (fun φ => ((encCNF φ).length + 1) ^ dn + ((encCNF φ).length + 1) ^ di +
        (rounds B φ + 1) * ((2 * (2 * stateBound K L_coeff φ + 1) ^ d +
          stateBound K L_coeff φ + ((encNat (rounds B φ)).length + 1) ^ 2) +
          expLeafTime δ c e (occBound K M * φ.numVars + 1) (nodeBound K L_coeff φ)))
      (fun φ => ((encCNF φ).length + 1) ^ dn + ((encCNF φ).length + 1) ^ di +
        (2 * (2 * stateBound K L_coeff φ + 1) ^ d + Q φ) +
        stateBound K L_coeff φ + (encNat (rounds B φ)).length) ∧
      ∀ φ : CNF ℕ,
        ((((encCNF φ).length + 1) ^ dn + ((encCNF φ).length + 1) ^ di +
          (rounds B φ + 1) * ((2 * (2 * stateBound K L_coeff φ + 1) ^ d +
            stateBound K L_coeff φ + ((encNat (rounds B φ)).length + 1) ^ 2) +
            expLeafTime δ c e (occBound K M * φ.numVars + 1) (nodeBound K L_coeff φ)) : ℕ) : ℝ) ≤
          C₀ * ((2 : ℝ) ^ ((1 / B + occBound K M * δ) * φ.numVars) *
            (((encCNF φ).length : ℝ) + 1) ^ E) + C₀ := by
  have hinv := iterate_step_prefix_bounds hM hK hM2 hkK hTB g
  have hnext := computableInPolyTime_countingNext encNat
    (computableInPolyTime_countingThreshold_le M) K
  obtain ⟨d, hstep⟩ := exists_computableInO_searchStep
    (by fun_prop : ComputableInPolyTime (fun s : State => s.stack.isEmpty) encState encBool)
    ((computableInPolyTime_isSparse encNat
      (computableInPolyTime_countingThreshold_le M) K).comp computableInPolyTime_headCNF)
    computableInPolyTime_headCNF
    (expand := fun s => ⟨s.numVars,
      countingNext (countingThreshold M) K (s.stack.headD []) false ::
        countingNext (countingThreshold M) K (s.stack.headD []) true :: s.stack.tail, s.acc⟩)
    (by fun_prop) computableInPolyTime_leafUpdate hg
  obtain ⟨dn, di, _, _, hloop, hT, hS⟩ := exists_computableInO_searchIterate
    (Valid := fun _ => True) (B := stateBound K L_coeff)
    (R := fun φ => expLeafTime δ c e (occBound K M * φ.numVars + 1) (nodeBound K L_coeff φ))
    (Q := Q) (computableInPolyTime_rounds B) (computableInPolyTime_init k) (step := step M K g)
    hstep (fun φ _ i _ => (hinv φ i).2.1)
    (fun φ _ i _ hc =>
      let ⟨hwidth, _, hnv, _, _⟩ := (hinv φ i).2.2.2 hc
      (length_encNat_le_of_le_two_pow ((hg_le _ hwidth hc.2).trans (by gcongr))).trans
        (hinv φ i).2.2.1)
    (fun φ _ i _ hc =>
      let ⟨hwidth, _, _, hlen, henc⟩ := (hinv φ i).2.2.2 hc
      le_expLeafTime hδ (ht _ hwidth hc.2) hlen henc)
    (fun φ _ i _ hc =>
      let ⟨hwidth, _, _, hlen, henc⟩ := (hinv φ i).2.2.2 hc
      hu φ _ hwidth hc.2 hlen henc)
  obtain ⟨C₀, E, hbound⟩ := search_exp_time_bound hδ
    (A := fun φ => ((encCNF φ).length + 1) ^ dn + ((encCNF φ).length + 1) ^ di)
    (B := fun φ => 2 * (2 * stateBound K L_coeff φ + 1) ^ d + stateBound K L_coeff φ +
      ((encNat (rounds B φ)).length + 1) ^ 2)
    (by growth_poly)
    (by
      with_reducible growth_poly [polyBounded_stateBound K L_coeff,
        polyBounded_length_encNat_rounds B])
    (polyBounded_nodeBound K L_coeff) (rounds_add_one_le B)
  exact ⟨d, dn, di, C₀, E,
    ((hloop.mono_le (fun φ => hT φ trivial) (fun φ => hS φ trivial)).of_enc_eq
      (encC := encStateFields)
      (g := fun φ => let s := (step M K g)^[rounds B φ] (init k φ); (s.numVars, (s.stack, s.acc)))
      fun _ => rfl).snd'.snd',
    fun φ => (hbound φ).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))⟩

include hM hK in
/-- **The time and space of the counting-sparsification search.** Given a total leaf routine `g`
with `hg : ComputableInOWithOutput g encCNF encNat t t` whose time and space `t ψ` satisfy the
global bound
`ht` (`O(2 ^ (δ * ψ.length) * (|encCNF ψ| + 1) ^ e)`) for every `ψ : CNF ℕ`, and whose output is at
most `2 ^ ψ.numVars` on sparse width-`≤ k` formulas, `search M K k B g` has a combined
time-and-space certificate `ComputableInOWithOutput (search M K k B g) encCNF encNat T T` with the
fixed-parameter transfer bound
`T φ ≤ C₀ * (2 ^ ((1 / B + occBound K M * δ) * φ.numVars) * (|encCNF φ| + 1) ^ E) + C₀` (a library
adaptation of the leaf-to-root runtime assembly, without an independent polynomial-space
certificate). -/
theorem exists_computableInO_search (hM2 : 2 ≤ M) {k B L_coeff : ℕ} (hkK : k ≤ K)
    (hTB : CountingTreeBound M K B L_coeff hM hK)
    {g : CNF ℕ → ℕ} {t : CNF ℕ → ℕ} (hg : ComputableInOWithOutput g encCNF encNat t t)
    (hg_le : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true → g ψ ≤ 2 ^ ψ.numVars)
    {δ : ℝ} (hδ : 0 ≤ δ) {c e : ℕ}
    (ht : ∀ ψ : CNF ℕ, (t ψ : ℝ) ≤ c * (2 ^ (δ * ψ.length) * ((encCNF ψ).length + 1) ^ e) + c) :
    ∃ T : CNF ℕ → ℕ, ∃ C₀ E : ℕ,
      ComputableInOWithOutput (search M K k B g) encCNF encNat T T ∧
      ∀ φ : CNF ℕ, (T φ : ℝ) ≤
        C₀ * ((2 : ℝ) ^ ((1 / B + occBound K M * δ) * φ.numVars) *
          (((encCNF φ).length : ℝ) + 1) ^ E) + C₀ := by
  obtain ⟨_, _, _, C₀, E, h, hT⟩ := exists_computableInO_search_resources hM hK hM2 hkK hTB
    hg hg_le hδ (fun ψ _ _ => ht ψ)
    (Q := fun φ => expLeafTime δ c e (occBound K M * φ.numVars + 1) (nodeBound K L_coeff φ))
    (fun _ ψ _ _ hlen henc => le_expLeafTime hδ (ht ψ) hlen henc)
  refine ⟨_, C₀, E, h.mono_le (fun _ => le_rfl) fun φ =>
    le_trans (by nlinarith)
      (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega : 0 < rounds B φ + 1)) _),
    hT⟩

include hM hK in
/-- **Independent polynomial workspace for counting sparsification.** A single total leaf machine
with separate time `t` and workspace `s` gives a single total machine for the existing `search`.
Only sparse width-`≤ k` inputs need satisfy the quantitative leaf promises `ht`, `hs`, and `hg_le`.
The workspace includes all traversal prefixes and the terminal state, the full encoded formulas,
initialization, binary loop clock, retained declared-variable count, and output accumulator.

The parameters `M`, `K`, `k`, `B`, and `L_coeff`, and all leaf-bound constants are fixed before the
machine is chosen. Polynomial workspace is measured in the full `encCNF` length, independently
of the exponential number of rounds and leaf time. This resource transfer does not construct a
leaf counter or provide a uniform machine for runtime choices of these parameters. -/
theorem exists_computableInO_search_polySpace (hM2 : 2 ≤ M) {k B L_coeff : ℕ} (hkK : k ≤ K)
    (hTB : CountingTreeBound M K B L_coeff hM hK)
    {g : CNF ℕ → ℕ} {t s : CNF ℕ → ℕ} (hg : ComputableInOWithOutput g encCNF encNat t s)
    (hg_le : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true → g ψ ≤ 2 ^ ψ.numVars)
    {δ : ℝ} (hδ : 0 ≤ δ) {c e a b : ℕ}
    (ht : ∀ ψ : CNF ℕ, (∀ C ∈ ψ, C.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true →
      (t ψ : ℝ) ≤ c * (2 ^ (δ * ψ.length) * ((encCNF ψ).length + 1) ^ e) + c)
    (hs : ∀ ψ : CNF ℕ, (∀ C ∈ ψ, C.length ≤ k) →
      isSparse (countingThreshold M) K ψ = true → s ψ ≤ a * ((encCNF ψ).length + 1) ^ b) :
    ∃ T S : CNF ℕ → ℕ, ∃ C₀ E : ℕ,
      ComputableInOWithOutput (search M K k B g) encCNF encNat T S ∧
      PolyBounded (fun φ : CNF ℕ => (encCNF φ).length) S ∧
      ∀ φ : CNF ℕ, (T φ : ℝ) ≤
        C₀ * ((2 : ℝ) ^ ((1 / B + occBound K M * δ) * φ.numVars) *
          (((encCNF φ).length : ℝ) + 1) ^ E) + C₀ := by
  obtain ⟨_, _, _, C₀, E, h, hT⟩ := exists_computableInO_search_resources hM hK hM2 hkK hTB
    hg hg_le hδ ht (Q := fun φ => a * (nodeBound K L_coeff φ + 1) ^ b)
    (fun _ ψ hw hsp _ henc => (hs ψ hw hsp).trans (by gcongr))
  exact ⟨_, _, C₀, E, h, by
    with_reducible growth_poly [polyBounded_stateBound K L_coeff, polyBounded_nodeBound K L_coeff,
      polyBounded_length_encNat_rounds B], hT⟩

/-! ### Captured runtime context and declared-variable wrapper -/

section ContextWrapper

open Cslib.Logic.PL.CNF (normalizeDeclaredLeaf normalizeDeclaredLeaf_eq_div
  normalizeDeclaredLeaf_eq_modelCount normalizeDeclaredLeaf_le_two_pow_numVars
  validDeclaredInput validDeclaredInput_eq_true_iff)

variable {P : Type*}

/-- One step of the depth-first search of the counting-sparsification tree carrying an unchanged
runtime context `p : P`, using threshold family `θ p` and context-aware leaf counter `g`
(returning the occurring-variable count `ψ.modelCount` on sparse leaves). -/
def stepWith (θ : P → ℕ → ℕ) (K : ℕ) (g : P × CNF ℕ → ℕ) (ps : P × State) : P × State :=
  (ps.1,
    if ps.2.stack.isEmpty then ps.2
    else if isSparse (θ ps.1) K (ps.2.stack.headD []) then
      leafUpdate ps.2 (g (ps.1, ps.2.stack.headD []))
    else
      ⟨ps.2.numVars,
        countingNext (θ ps.1) K (ps.2.stack.headD []) false ::
          countingNext (θ ps.1) K (ps.2.stack.headD []) true :: ps.2.stack.tail,
        ps.2.acc⟩)

@[simp]
theorem stepWith_fst (θ : P → ℕ → ℕ) (K : ℕ) (g : P × CNF ℕ → ℕ) (ps : P × State) :
    (stepWith θ K g ps).1 = ps.1 := rfl

@[simp]
theorem iterate_stepWith_fst (θ : P → ℕ → ℕ) (K : ℕ) (g : P × CNF ℕ → ℕ) (r : ℕ)
    (ps : P × State) : ((stepWith θ K g)^[r] ps).1 = ps.1 :=
  congrFun (Function.iterate_invariant (funext (stepWith_fst θ K g)) r) ps

@[simp]
theorem stepWith_countingThreshold (MOf : P → ℕ) (K : ℕ) (g : P × CNF ℕ → ℕ)
    (p : P) (s : State) :
    stepWith (fun q => countingThreshold (MOf q)) K g (p, s) =
      (p, step (MOf p) K (fun ψ => g (p, ψ)) s) := rfl

@[simp]
theorem iterate_stepWith_countingThreshold (MOf : P → ℕ) (K : ℕ) (g : P × CNF ℕ → ℕ)
    (r : ℕ) (p : P) (s : State) :
    (stepWith (fun q => countingThreshold (MOf q)) K g)^[r] (p, s) =
      (p, (step (MOf p) K (fun ψ => g (p, ψ)))^[r] s) :=
  (Function.Semiconj.iterate_right (f := Prod.mk p)
    (fun state => (stepWith_countingThreshold MOf K g p state).symm) r s).symm

/-- **Runtime-context counting-sparsification search** (occurring-variable count): run
`stepWith (fun q => countingThreshold (MOf q)) K g` for `rounds (BOf p) φ` steps from
`(p, init k φ)` and return the accumulated occurring-variable count. -/
def searchWith (MOf BOf : P → ℕ) (K k : ℕ) (g : P × CNF ℕ → ℕ) (p : P) (φ : CNF ℕ) : ℕ :=
  ((stepWith (fun q => countingThreshold (MOf q)) K g)^[rounds (BOf p) φ]
    (p, init k φ)).2.acc

@[simp]
theorem searchWith_eq_search (MOf BOf : P → ℕ) (K k : ℕ) (g : P × CNF ℕ → ℕ)
    (p : P) (φ : CNF ℕ) :
    searchWith MOf BOf K k g p φ =
      search (MOf p) K k (BOf p) (fun ψ => g (p, ψ)) φ := by
  rw [searchWith, iterate_stepWith_countingThreshold, search]

/-- **Declared-variable counting-sparsification wrapper**: guards width `≤ k` and variable support
`⊆ Finset.range (NOf p)`, runs `searchWith MOf BOf K k g p φ` (retaining
`State.numVars = φ.numVars`), and shifts left by `NOf p - φ.distinctVars.length`
(`= * 2 ^ (NOf p - φ.numVars)`). Returns `φ.modelCountOn (Finset.range (NOf p))` on valid inputs
(including `2 ^ NOf p` on the empty formula `[]`) and `0` otherwise. -/
def searchDeclaredWith (NOf MOf BOf : P → ℕ) (K k : ℕ) (g : P × CNF ℕ → ℕ)
    (p : P) (φ : CNF ℕ) : ℕ :=
  if validDeclaredInput k (NOf p) φ then
    searchWith MOf BOf K k g p φ <<< (NOf p - φ.distinctVars.length)
  else 0

theorem searchDeclaredWith_eq_ite_mul (NOf MOf BOf : P → ℕ) (K k : ℕ) (g : P × CNF ℕ → ℕ)
    (p : P) (φ : CNF ℕ) :
    searchDeclaredWith NOf MOf BOf K k g p φ =
      if validDeclaredInput k (NOf p) φ then
        2 ^ (NOf p - φ.numVars) * search (MOf p) K k (BOf p) (fun ψ => g (p, ψ)) φ
      else 0 := by
  rw [searchDeclaredWith, searchWith_eq_search, Nat.shiftLeft_eq, CNF.length_distinctVars,
    Nat.mul_comm]

/-- The declared search detects satisfiability if the leaf routine returns a positive value
exactly on satisfiable normalized sparse leaves within the declared support and clause bound.
An invalid width or support fails the test. This gives the semantic step for using a leaf
decision routine toward the decision transfer in
[MITHardnessGroup2026SH, v2, §2.2, Corollary 2.3], tracked in #8457. -/
theorem searchDeclaredWith_pos_iff_of_normalized
    {NOf MOf BOf : P → ℕ} {K k L_coeff : ℕ}
    {p : P} (hM : 1 ≤ MOf p) (hK : 1 ≤ K) (hM2 : 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : CountingTreeBound (MOf p) K (BOf p) L_coeff hM hK)
    {g : P × CNF ℕ → ℕ}
    (hg : ∀ ψ : CNF ℕ, CountingNormalized K ψ → (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold (MOf p)) K ψ = true →
      ψ.vars.toFinset ⊆ Finset.range (NOf p) →
      ψ.length ≤ occBound K (MOf p) * NOf p + 1 → (0 < g (p, ψ) ↔ ψ.Satisfiable))
    (φ : CNF ℕ) :
    0 < searchDeclaredWith NOf MOf BOf K k g p φ ↔
      validDeclaredInput k (NOf p) φ = true ∧ φ.Satisfiable := by
  rw [searchDeclaredWith_eq_ite_mul]
  split_ifs with hvalid
  · obtain ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hvalid
    have hn : φ.numVars ≤ NOf p := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    simp only [hvalid, true_and, CanonicallyOrderedAdd.mul_pos, Nat.two_pow_pos]
    exact search_pos_iff_of_normalized hM hK hM2 hkK hTB hw fun ψ hnorm hψw hsp hψsub hlen =>
      hg ψ hnorm hψw hsp (hψsub.trans hsub) (hlen.trans (by gcongr))
  · simp [hvalid]

/-- **Declared-variable correctness from normalized bounded leaves.** The occurring-variable
counter need only be exact on normalized sparse width-`≤ k` formulas supported on the declared
range and having at most `occBound K (MOf p) * NOf p + 1` clauses. -/
theorem searchDeclaredWith_eq_ite_modelCountOn_of_normalized
    {NOf MOf BOf : P → ℕ} {K k L_coeff : ℕ}
    {p : P} (hM : 1 ≤ MOf p) (hK : 1 ≤ K) (hM2 : 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : CountingTreeBound (MOf p) K (BOf p) L_coeff hM hK)
    {g : P × CNF ℕ → ℕ}
    (hg : ∀ ψ : CNF ℕ, CountingNormalized K ψ → (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold (MOf p)) K ψ = true →
      ψ.vars.toFinset ⊆ Finset.range (NOf p) →
      ψ.length ≤ occBound K (MOf p) * NOf p + 1 → g (p, ψ) = ψ.modelCount)
    (φ : CNF ℕ) :
    searchDeclaredWith NOf MOf BOf K k g p φ =
      if validDeclaredInput k (NOf p) φ then φ.modelCountOn (Finset.range (NOf p)) else 0 := by
  rw [searchDeclaredWith_eq_ite_mul]
  split_ifs with hvalid
  · obtain ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hvalid
    have hn : φ.numVars ≤ NOf p := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    simp only [search_eq_ite_modelCount_of_normalized hM hK hM2 hkK hTB
      (fun ψ hnorm hψw hsp hψsub hlen =>
        hg ψ hnorm hψw hsp (hψsub.trans hsub) (hlen.trans (by gcongr))),
      List.all_eq_true.mpr fun c hc => decide_eq_true (hw c hc), ↓reduceIte,
      CNF.modelCountOn_eq_mul_modelCount φ (Finset.range (NOf p)) hsub, Finset.card_range]
  · rfl

/-- Declared-variable correctness on valid inputs, from the invariants of sparse leaves. -/
theorem searchDeclaredWith_eq_modelCountOn_of_normalized
    {NOf MOf BOf : P → ℕ} {K k L_coeff : ℕ}
    {p : P} (hM : 1 ≤ MOf p) (hK : 1 ≤ K) (hM2 : 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : CountingTreeBound (MOf p) K (BOf p) L_coeff hM hK)
    {g : P × CNF ℕ → ℕ}
    (hg : ∀ ψ : CNF ℕ, CountingNormalized K ψ → (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold (MOf p)) K ψ = true →
      ψ.vars.toFinset ⊆ Finset.range (NOf p) →
      ψ.length ≤ occBound K (MOf p) * NOf p + 1 → g (p, ψ) = ψ.modelCount)
    {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ k) (hsub : φ.vars.toFinset ⊆ Finset.range (NOf p)) :
    searchDeclaredWith NOf MOf BOf K k g p φ = φ.modelCountOn (Finset.range (NOf p)) := by
  simp [searchDeclaredWith_eq_ite_modelCountOn_of_normalized hM hK hM2 hkK hTB hg φ,
    validDeclaredInput_eq_true_iff.mpr ⟨hw, hsub⟩]

/-- **Correctness of `searchDeclaredWith` under `CountingTreeBound`.**
If `g (p, ψ) = ψ.modelCount` on sparse formulas `ψ` of width `≤ k` whose occurring variables lie in
`Finset.range (NOf p)`, then `searchDeclaredWith` returns `φ.modelCountOn (Finset.range (NOf p))`
when `validDeclaredInput k (NOf p) φ = true` and `0` otherwise. -/
theorem searchDeclaredWith_eq_ite_modelCountOn {NOf MOf BOf : P → ℕ} {K k L_coeff : ℕ}
    {p : P} (hM : 1 ≤ MOf p) (hK : 1 ≤ K) (hM2 : 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : CountingTreeBound (MOf p) K (BOf p) L_coeff hM hK)
    {g : P × CNF ℕ → ℕ}
    (hg : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold (MOf p)) K ψ = true →
      ψ.vars.toFinset ⊆ Finset.range (NOf p) → g (p, ψ) = ψ.modelCount)
    (φ : CNF ℕ) :
    searchDeclaredWith NOf MOf BOf K k g p φ =
      if validDeclaredInput k (NOf p) φ then φ.modelCountOn (Finset.range (NOf p)) else 0 :=
  searchDeclaredWith_eq_ite_modelCountOn_of_normalized hM hK hM2 hkK hTB
    (fun ψ _ hw hsp hsub _ => hg ψ hw hsp hsub) φ

/-- **Correctness of `searchDeclaredWith` on valid inputs under `CountingTreeBound`.** -/
theorem searchDeclaredWith_eq_modelCountOn {NOf MOf BOf : P → ℕ} {K k L_coeff : ℕ}
    {p : P} (hM : 1 ≤ MOf p) (hK : 1 ≤ K) (hM2 : 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : CountingTreeBound (MOf p) K (BOf p) L_coeff hM hK)
    {g : P × CNF ℕ → ℕ}
    (hg : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold (MOf p)) K ψ = true →
      ψ.vars.toFinset ⊆ Finset.range (NOf p) → g (p, ψ) = ψ.modelCount)
    {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ k) (hsub : φ.vars.toFinset ⊆ Finset.range (NOf p)) :
    searchDeclaredWith NOf MOf BOf K k g p φ = φ.modelCountOn (Finset.range (NOf p)) := by
  simp [searchDeclaredWith_eq_ite_modelCountOn hM hK hM2 hkK hTB hg φ,
    validDeclaredInput_eq_true_iff.mpr ⟨hw, hsub⟩]

/-- Normalize a declared-variable leaf counter that is exact only on normalized bounded leaves,
then recover the original declared-variable count. The input guard returns zero on invalid inputs.
-/
theorem searchDeclaredWith_normalizeDeclaredLeaf_eq_ite_modelCountOn_of_normalized
    {NOf MOf BOf : P → ℕ} {K k L_coeff : ℕ}
    {p : P} (hM : 1 ≤ MOf p) (hK : 1 ≤ K) (hM2 : 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : CountingTreeBound (MOf p) K (BOf p) L_coeff hM hK)
    {h : P × CNF ℕ → ℕ}
    (hh : ∀ ψ : CNF ℕ, CountingNormalized K ψ → (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold (MOf p)) K ψ = true →
      ψ.vars.toFinset ⊆ Finset.range (NOf p) →
      ψ.length ≤ occBound K (MOf p) * NOf p + 1 →
      h (p, ψ) = ψ.modelCountOn (Finset.range (NOf p)))
    (φ : CNF ℕ) :
    searchDeclaredWith NOf MOf BOf K k (normalizeDeclaredLeaf NOf h) p φ =
      if validDeclaredInput k (NOf p) φ then φ.modelCountOn (Finset.range (NOf p)) else 0 :=
  searchDeclaredWith_eq_ite_modelCountOn_of_normalized hM hK hM2 hkK hTB
    (fun ψ hnorm hw hsp hsub hlen =>
      normalizeDeclaredLeaf_eq_modelCount hsub (hh ψ hnorm hw hsp hsub hlen)) φ

/-- Declared-variable correctness on valid inputs after normalizing a counter whose correctness
is restricted to normalized bounded sparse leaves. -/
theorem searchDeclaredWith_normalizeDeclaredLeaf_eq_modelCountOn_of_normalized
    {NOf MOf BOf : P → ℕ} {K k L_coeff : ℕ}
    {p : P} (hM : 1 ≤ MOf p) (hK : 1 ≤ K) (hM2 : 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : CountingTreeBound (MOf p) K (BOf p) L_coeff hM hK)
    {h : P × CNF ℕ → ℕ}
    (hh : ∀ ψ : CNF ℕ, CountingNormalized K ψ → (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold (MOf p)) K ψ = true →
      ψ.vars.toFinset ⊆ Finset.range (NOf p) →
      ψ.length ≤ occBound K (MOf p) * NOf p + 1 →
      h (p, ψ) = ψ.modelCountOn (Finset.range (NOf p)))
    {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ k) (hsub : φ.vars.toFinset ⊆ Finset.range (NOf p)) :
    searchDeclaredWith NOf MOf BOf K k (normalizeDeclaredLeaf NOf h) p φ =
      φ.modelCountOn (Finset.range (NOf p)) :=
  searchDeclaredWith_eq_modelCountOn_of_normalized hM hK hM2 hkK hTB
    (fun ψ hnorm hψw hsp hψsub hlen =>
      normalizeDeclaredLeaf_eq_modelCount hψsub (hh ψ hnorm hψw hsp hψsub hlen)) hw hsub

/-- **Correctness of `searchDeclaredWith` composed with `normalizeDeclaredLeaf`.**
When a leaf provider `h : P × CNF ℕ → ℕ` returns the declared-range count
`ψ.modelCountOn (Finset.range (NOf p))` on sparse width-`≤ k` leaves with
`ψ.vars.toFinset ⊆ Finset.range (NOf p)`, normalizing `h` via `normalizeDeclaredLeaf NOf h` makes
`searchDeclaredWith` compute `φ.modelCountOn (Finset.range (NOf p))` on valid inputs and `0`
otherwise. -/
theorem searchDeclaredWith_normalizeDeclaredLeaf_eq_ite_modelCountOn
    {NOf MOf BOf : P → ℕ} {K k L_coeff : ℕ}
    {p : P} (hM : 1 ≤ MOf p) (hK : 1 ≤ K) (hM2 : 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : CountingTreeBound (MOf p) K (BOf p) L_coeff hM hK)
    {h : P × CNF ℕ → ℕ}
    (hh : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold (MOf p)) K ψ = true →
      ψ.vars.toFinset ⊆ Finset.range (NOf p) →
      h (p, ψ) = ψ.modelCountOn (Finset.range (NOf p)))
    (φ : CNF ℕ) :
    searchDeclaredWith NOf MOf BOf K k (normalizeDeclaredLeaf NOf h) p φ =
      if validDeclaredInput k (NOf p) φ then φ.modelCountOn (Finset.range (NOf p)) else 0 :=
  searchDeclaredWith_eq_ite_modelCountOn hM hK hM2 hkK hTB
    (fun ψ hw hsp hsub => normalizeDeclaredLeaf_eq_modelCount hsub (hh ψ hw hsp hsub)) φ

/-- **Correctness of `searchDeclaredWith` composed with `normalizeDeclaredLeaf` on valid
inputs.** -/
theorem searchDeclaredWith_normalizeDeclaredLeaf_eq_modelCountOn
    {NOf MOf BOf : P → ℕ} {K k L_coeff : ℕ}
    {p : P} (hM : 1 ≤ MOf p) (hK : 1 ≤ K) (hM2 : 2 ≤ MOf p) (hkK : k ≤ K)
    (hTB : CountingTreeBound (MOf p) K (BOf p) L_coeff hM hK)
    {h : P × CNF ℕ → ℕ}
    (hh : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ k) →
      isSparse (countingThreshold (MOf p)) K ψ = true →
      ψ.vars.toFinset ⊆ Finset.range (NOf p) →
      h (p, ψ) = ψ.modelCountOn (Finset.range (NOf p)))
    {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ k) (hsub : φ.vars.toFinset ⊆ Finset.range (NOf p)) :
    searchDeclaredWith NOf MOf BOf K k (normalizeDeclaredLeaf NOf h) p φ =
      φ.modelCountOn (Finset.range (NOf p)) :=
  searchDeclaredWith_eq_modelCountOn hM hK hM2 hkK hTB
    (fun ψ hψw hsp hψsub => normalizeDeclaredLeaf_eq_modelCount hψsub (hh ψ hψw hsp hψsub))
    hw hsub

end ContextWrapper

end CountingSparsify

end Cslib.Complexity
