/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.FormulaCompilation
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Restriction Shrinkage and Andreev Bounds for Branching Programs

This module proves **original** random-restriction shrinkage (`Γ_BP = 1`), sink-canonical Shannon
counting, and worst-case / average-case `Ω(ε² N² / log² N)` Andreev lower bounds for deterministic
Boolean branching programs (`BranchingProgram`), building on partial-assignment restriction
(`BranchingProgram.Restriction`) and `bpQuerySize` (`BranchingProgram.FormulaCompilation`):

1. **Random-restriction shrinkage (`Γ_BP = 1`) and `parity` sharpness** (branching-program
   counterpart to De Morgan formula shrinkage [Subbotovskaya1961], [Jukna, Chapter 6][Jukna2012]):
   * Exact product `R_p` shrinkage (`rpExpect_branchCount_restrict`, `rpExpect_bpQuerySize_le`) and
     pure-`ℕ` uniform fixed-`k` extension shrinkage (`sum_extensions_branchCount_restrict`,
     `exists_withFree_bpQuerySize_mul_le`).
   * Exact sharpness on `parity n` (`n ≤ bpQuerySize (parity n) ≤ 2 * n`,
     `mul_le_rpExpect_bpQuerySize_parity`), pinning the shrinkage exponent `Γ_BP = 1`.
2. **Sink-canonical Shannon counting and worst-case / average-case `Ω(ε² N² / log² N)` Andreev
   lower bounds** (original branching-program adaptation of Andreev's block-parity method
   [Andreev1987], cf. [Jukna, Section 6.2][Jukna2012] for formulas and
   [Jukna, Section 15.1][Jukna2012] for Nechiporuk's worst-case `Ω(n² / log² n)` branching-program
   bound):
   * Sink-canonical counting (`card_bpQuerySize_le`) yields a pure-`ℕ` Shannon hard function
     (`exists_hard_function_bpQuerySize`: for `b ≥ 1`, `∃ h, 2 ^ b < 4 * b * bpQuerySize h`).
   * Under `1`-free-variable-per-block parity restriction, the surviving query count depends only on
     the block coordinate selection `t` (independent of the truth table `h` and fixed bits `z`).
     Selecting the minimum-query `t₀` gives:
     - **Universal reduction** (`bpQuerySize_mul_le_bpQuerySize_andreev`):
       `bpQuerySize h * m ≤ bpQuerySize (andreev b m)` for all `b, m : ℕ`.
     - **Worst-case bound** (`pow_two_le_mul_bpQuerySize_andreev_div`): for `b ≥ 1`,
       `m = 2 ^ b / b`, `N = 2 ^ b + b * m`, `N ^ 2 ≤ 32 * b ^ 2 * bpQuerySize (andreev b m)`.
     - **Average-case bound** (`sq_mul_two_pow_le_of_agree_andreev_bp`,
       `branchCount_ge_mul_sq_div_log_sq_of_agree_andreev`): via [Hoeffding1963] without a Markov
       `1 / ε` loss, `ε ^ 2 * N ^ 2 / (96 * b ^ 2) ≤ P.branchCount` whenever
       `8 * (Real.log (2 / ε) + b) ≤ ε ^ 2 * 2 ^ b` and `P` agrees with `andreev b m` on at least
       a `1 / 2 + ε` fraction of inputs.

All results in this module concern deterministic branching programs (`BranchingProgram`) measured by
query-node count `BranchingProgram.branchCount` (where `size = branchCount + 2` after sink
compression). They are original library formalizations and do not claim an external cited endpoint.

## Main results

* `Cslib.BranchingPrograms.rpExpect_branchCount_restrict`,
  `Cslib.BranchingPrograms.rpExpect_bpQuerySize_le`,
  `Cslib.BranchingPrograms.sum_extensions_branchCount_restrict`,
  `Cslib.BranchingPrograms.exists_withFree_bpQuerySize_mul_le`: `R_p` and fixed-`k`
  random-restriction shrinkage (`Γ_BP = 1`).
* `Cslib.BranchingPrograms.card_free_le_bpQuerySize_parity_restrict`,
  `Cslib.BranchingPrograms.le_bpQuerySize_parity`,
  `Cslib.BranchingPrograms.bpQuerySize_parity_le`,
  `Cslib.BranchingPrograms.mul_le_rpExpect_bpQuerySize_parity`: exact sharpness on `parity n`.
* `Cslib.BranchingPrograms.card_bpQuerySize_le`,
  `Cslib.BranchingPrograms.exists_hard_function_bpQuerySize`: sink-canonical Shannon counting.
* `Cslib.BranchingPrograms.bpQuerySize_mul_le_bpQuerySize_andreev`,
  `Cslib.BranchingPrograms.pow_two_le_mul_bpQuerySize_andreev_div`: worst-case `Ω(N² / log² N)`
  Andreev lower bound for deterministic branching programs.
* `Cslib.BranchingPrograms.sq_mul_two_pow_le_of_agree_andreev_bp`,
  `Cslib.BranchingPrograms.branchCount_ge_mul_sq_div_log_sq_of_agree_andreev`: average-case
  `Ω(ε² N² / log² N)` Andreev lower bound for deterministic branching programs.

## References

* [A. E. Andreev, *On a Method for Obtaining More Than Quadratic Effective Lower Bounds for the
  Complexity of π-Schemes*][Andreev1987]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapters 6 and 15][Jukna2012]
* [B. A. Subbotovskaya, *Realizations of linear functions by formulas*][Subbotovskaya1961]
-/

public section

namespace Cslib.BranchingPrograms

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset Function
open Cslib.ForMathlib.Fin (prodGraph mem_prodGraph_iff)

/-! ### Section 1: Random-Restriction Shrinkage (`Γ_BP = 1`) and `parity` Sharpness -/

section ShrinkageAndParity

variable {n : ℕ}

/-- Marginal expectation under `R_p` of a sum over free coordinates equals `p` times the full
sum. -/
private theorem sum_rpWeight_mul_sum_free (p : ℝ) (w : Fin n → ℝ) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * ∑ i ∈ ρ.free, w i =
      p * ∑ i : Fin n, w i := by
  have hrow (ρ : PartialAssignment (Fin n)) :
      rpWeight p ρ * ∑ i ∈ ρ.free, w i =
        ∑ i : Fin n, w i * if ρ i = none then rpWeight p ρ else 0 := by
    rw [Finset.mul_sum, show ρ.free = univ.filter (fun i => ρ i = none) from rfl, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  simp_rw [hrow]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.mul_sum, mul_comm,
      show ∑ ρ : PartialAssignment (Fin n), (if ρ i = none then rpWeight p ρ else 0) = p by
        simpa [rpProb, Finset.sum_filter] using rpProb_all_free_eq_pow p {i}]

/-- **Exact `R_p` random-restriction shrinkage for deterministic branching programs (`Γ_BP = 1`)**:
the expected surviving query count under `R_p` equals `p * P.branchCount`. -/
theorem rpExpect_branchCount_restrict (P : BranchingProgram (Fin n) Bool) (p : ℝ) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * ((P.restrict ρ).branchCount : ℝ) =
      p * (P.branchCount : ℝ) := by
  have h := sum_rpWeight_mul_sum_free p (fun i => (#(P.queriesIn {i}) : ℝ))
  rw [← Nat.cast_sum, ← P.branchCount_eq_sum_card_queriesIn] at h
  rw [← h]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [P.branchCount_restrict, P.card_queriesIn_eq_sum, Nat.cast_sum]

/-- Semantic `R_p` shrinkage: `𝔼_{R_p}[bpQuerySize (f ∘ ρ.fill)] ≤ p * bpQuerySize f`. -/
theorem rpExpect_bpQuerySize_le (f : BooleanFunction n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (bpQuerySize (f ∘ ρ.fill) : ℝ) ≤
      p * (bpQuerySize f : ℝ) := by
  obtain ⟨P, hP, hq⟩ := exists_bp_eval_eq_branchCount_eq f
  rw [← hq, ← rpExpect_branchCount_restrict P p]
  refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ (rpWeight_nonneg hp0 hp1 ρ)
  exact_mod_cast bpQuerySize_le (funext fun x => (P.eval_restrict ρ x).trans (congrFun hP _))

/-- **Exact fixed-`k` uniform random-restriction shrinkage for branching programs** (pure `ℕ`,
branching-program counterpart to Subbotovskaya's formula shrinkage). -/
theorem sum_extensions_branchCount_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι Bool) (ρ₀ : PartialAssignment ι) (k : ℕ) :
    (∑ ρ ∈ ρ₀.extensions k, (P.restrict ρ).branchCount) * #ρ₀.free =
      k * (P.restrict ρ₀).branchCount * #(ρ₀.extensions k) := by
  have hexpand : ∀ ρ ∈ ρ₀.extensions k,
      (P.restrict ρ).branchCount =
        ∑ i ∈ ρ₀.free, if i ∈ ρ.free then #(P.queriesIn {i}) else 0 := fun ρ hρ => by
    rw [P.branchCount_restrict, P.card_queriesIn_eq_sum, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 (PartialAssignment.mem_extensions.1 hρ).1.free_subset]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm, Finset.sum_mul,
    P.branchCount_restrict, P.card_queriesIn_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_right_comm,
    PartialAssignment.card_filter_extensions_mem_free ρ₀ k hi]
  ring

/-- Existential fixed-`k` shrinkage for `bpQuerySize`: for `k ≤ n`, some partial assignment with
`k` free bits satisfies `bpQuerySize (f ∘ ρ.fill) * n ≤ k * bpQuerySize f`. -/
theorem exists_withFree_bpQuerySize_mul_le (f : BooleanFunction n) {k : ℕ} (hkn : k ≤ n) :
    ∃ ρ ∈ PartialAssignment.withFree (Fin n) k,
      bpQuerySize (f ∘ ρ.fill) * n ≤ k * bpQuerySize f := by
  obtain ⟨P, hP, hq⟩ := exists_bp_eval_eq_branchCount_eq f
  have hne : (PartialAssignment.withFree (Fin n) k).Nonempty := Finset.card_pos.1 <| by
    simp [PartialAssignment.card_withFree, Nat.choose_pos hkn]
  have hsum := sum_extensions_branchCount_restrict P .empty k
  rw [PartialAssignment.free_empty, Finset.card_univ, Fintype.card_fin,
    P.branchCount_restrict .empty, PartialAssignment.free_empty, BranchingProgram.queriesIn,
    P.nodes.card_queriesIn_univ] at hsum
  obtain ⟨ρ, hρ, hρ_le⟩ := Finset.exists_le_of_sum_le hne (show
      ∑ ρ ∈ PartialAssignment.withFree (Fin n) k, (P.restrict ρ).branchCount * n ≤
        ∑ _ρ ∈ PartialAssignment.withFree (Fin n) k, k * P.branchCount by
    rw [← Finset.sum_mul, Finset.sum_const, smul_eq_mul, mul_comm _ (k * P.branchCount)]
    exact hsum.le)
  exact ⟨ρ, hρ, (Nat.mul_le_mul_right n <|
    bpQuerySize_le (funext fun x => (P.eval_restrict ρ x).trans (congrFun hP _))).trans
      (hq ▸ hρ_le)⟩

/-- Every free coordinate of `parity n ∘ ρ.fill` is essential, giving
`#ρ.free ≤ bpQuerySize (parity n ∘ ρ.fill)`. -/
theorem card_free_le_bpQuerySize_parity_restrict (ρ : PartialAssignment (Fin n)) :
    #ρ.free ≤ bpQuerySize (parity n ∘ ρ.fill) := by
  obtain ⟨P, hP, hq⟩ := exists_bp_eval_eq_branchCount_eq (parity n ∘ ρ.fill)
  rw [← hq, Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum fun i hi => ?_).trans
    ((P.card_queriesIn_eq_sum ρ.free).symm.trans_le (P.card_queriesIn_le_branchCount ρ.free))
  have hnone : ρ i = none := PartialAssignment.mem_free.1 hi
  refine P.one_le_card_queriesIn_of_essential hP (x := fun _ => false) (a := true) ?_
  simp only [Function.comp_apply, PartialAssignment.fill_update_of_eq_none hnone]
  rw [show true = !(ρ.fill (fun _ => false) i) by simp [hnone], parity_update_not]
  cases parity n (ρ.fill fun _ => false) <;> decide

/-- `n ≤ bpQuerySize (parity n)`. -/
theorem le_bpQuerySize_parity (n : ℕ) : n ≤ bpQuerySize (parity n) := by
  simpa [Function.comp_def] using card_free_le_bpQuerySize_parity_restrict (n := n) .empty

/-- Direct `2 * n`-query layered branching program computing `parity n` (and `!parity n`). -/
private def parityNodesAux : (n : ℕ) → BranchingProgram.Nodes (Fin n) Bool (2 * n + 2)
  | 0 => BranchingProgram.Nodes.twoSink (Fin 0)
  | n + 1 =>
    let Q := (parityNodesAux n).rename Fin.castSucc
    let q0 : BranchingProgram.Nodes (Fin (n + 1)) Bool (2 * n + 3) :=
      Q.node (.branch (Fin.last n) fun a =>
        if a then ⟨2 * n + 1, by omega⟩ else ⟨2 * n, by omega⟩)
    q0.node (.branch (Fin.last n) fun a =>
      (if a then (⟨2 * n, by omega⟩ : Fin (2 * n + 2)) else ⟨2 * n + 1, by omega⟩).castSucc)

private theorem parity_last_xor {m : ℕ} (x : BitString (m + 1)) :
    parity (m + 1) x = (x (Fin.last m) ^^ parity m fun i => x i.castSucc) := by
  conv_lhs => rw [← Fin.snoc_init_self x]
  rw [parity_snoc, Bool.xor_comm]
  rfl

private theorem parityNodesAux_spec :
    ∀ (n : ℕ),
      (parityNodesAux n).branchCount = 2 * n ∧
      (∀ x : BitString n,
        (parityNodesAux n).eval x ⟨2 * n, by omega⟩ = parity n x ∧
        (parityNodesAux n).eval x ⟨2 * n + 1, by omega⟩ = !(parity n x))
  | 0 => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  | n + 1 => by
    obtain ⟨hq, hev⟩ := parityNodesAux_spec n
    refine ⟨by
        simp only [parityNodesAux, BranchingProgram.Nodes.branchCount,
          BranchingProgram.Nodes.branchCount_rename, hq]
        omega,
      fun x => ?_⟩
    have ih := hev (fun i => x i.castSucc)
    rw [show (⟨2 * (n + 1), by omega⟩ : Fin (2 * (n + 1) + 2)) = (Fin.last (2 * n + 2)).castSucc
        from Fin.ext (by simp [Nat.mul_succ]),
      show (⟨2 * (n + 1) + 1, by omega⟩ : Fin (2 * (n + 1) + 2)) = Fin.last (2 * n + 3)
        from Fin.ext (by simp [Nat.mul_succ])]
    dsimp only [parityNodesAux]
    rw [BranchingProgram.Nodes.eval_node_castSucc, BranchingProgram.Nodes.eval_node_last_branch,
      BranchingProgram.Nodes.eval_node_last_branch, parity_last_xor]
    cases x (Fin.last n) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Bool.true_xor,
        BranchingProgram.Nodes.eval_node_castSucc, BranchingProgram.Nodes.eval_rename] <;>
      simp [Function.comp_def, ih]

/-- `bpQuerySize (parity n) ≤ 2 * n`. -/
theorem bpQuerySize_parity_le (n : ℕ) : bpQuerySize (parity n) ≤ 2 * n :=
  (bpQuerySize_le (P := ⟨parityNodesAux n, ⟨2 * n, by omega⟩⟩)
    (funext fun x => ((parityNodesAux_spec n).2 x).1)).trans_eq (parityNodesAux_spec n).1

/-- **Exact sharpness of `Γ_BP = 1` on `parity n`**: under `R_p`, the expected branching-program
query size of `parity n ∘ ρ.fill` is at least `p * n` (and at most `2 * p * n`). -/
theorem mul_le_rpExpect_bpQuerySize_parity (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (n : ℝ) ≤
      ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (bpQuerySize (parity n ∘ ρ.fill) : ℝ) := by
  have hexp := sum_rpWeight_mul_sum_free (n := n) p (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hexp
  rw [← hexp]
  refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ (rpWeight_nonneg hp0 hp1 ρ)
  exact_mod_cast card_free_le_bpQuerySize_parity_restrict ρ

end ShrinkageAndParity

/-! ### Section 2: Sink-Canonical Branching-Program Shannon Counting -/

section ShannonCounting

/-- Step table of a canonical `q`-query sink-compressed branching program on `Fin b`: each query
node `j : Fin q` specifies a variable in `Fin b` and two earlier targets in `Fin (j + 2)`. -/
private abbrev CanonSteps (b q : ℕ) : Type :=
  (j : Fin q) → Fin b × Fin (j.val + 2) × Fin (j.val + 2)

/-- Canonical encoding of a `q`-query sink-compressed branching program on `Fin b`, pairing its step
table with a start index in `Fin (q + 2)`. -/
private abbrev CanonBP (b q : ℕ) : Type :=
  CanonSteps b q × Fin (q + 2)

/-- Recursively decode a `CanonSteps b q` table into `BranchingProgram.Nodes (Fin b) Bool (q + 2)`
above the canonical two-sink base. -/
private def CanonSteps.toNodes {b : ℕ} :
    {q : ℕ} → CanonSteps b q → BranchingProgram.Nodes (Fin b) Bool (q + 2)
  | 0, _ => BranchingProgram.Nodes.twoSink (Fin b)
  | q + 1, s =>
    let (coord, onFalse, onTrue) := s (Fin.last q)
    (CanonSteps.toNodes (fun j : Fin q => s j.castSucc)).node
      (.branch coord fun a => if a then onTrue else onFalse)

/-- Decode a `CanonBP b q` into a deterministic branching program on `Fin b`. -/
private def CanonBP.toBP {b q : ℕ} (c : CanonBP b q) : BranchingProgram (Fin b) Bool :=
  ⟨c.1.toNodes, c.2⟩

/-- Upper bound on the number of `CanonBP b q` encodings. -/
private theorem card_canonBP_le (b q : ℕ) :
    Fintype.card (CanonBP b q) ≤ (q + 2) * (b * (q + 2) ^ 2) ^ q := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm, Fintype.card_pi]
  refine Nat.mul_le_mul_left _ <|
    (Finset.prod_le_prod (g := fun _ => b * (q + 2) ^ 2) fun j _ => ?_).trans_eq (by simp)
  simp only [Fintype.card_prod, Fintype.card_fin, sq]
  gcongr <;> omega

/-- Extending a canonical step table with one dummy query node preserves evaluation on all earlier
nodes. -/
private def padSteps {b : ℕ} (hb : 1 ≤ b) {m : ℕ} (s : CanonSteps b m) :
    ∀ {q : ℕ}, m ≤ q → CanonSteps b q
  | 0, h => (Nat.le_zero.1 h) ▸ s
  | q + 1, h =>
    if hmq : m = q + 1 then hmq ▸ s
    else
      let prev := padSteps hb s (by omega : m ≤ q)
      Fin.lastCases (⟨0, hb⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) prev

private theorem eval_padSteps {b : ℕ} (hb : 1 ≤ b) {m : ℕ} (s : CanonSteps b m) :
    ∀ {q : ℕ} (h : m ≤ q) (x : BitString b) (v : Fin (m + 2)),
      (padSteps hb s h).toNodes.eval x (v.castLE (by omega)) = s.toNodes.eval x v
  | 0, h, _, _ => by
    obtain rfl := Nat.le_zero.1 h
    rfl
  | q + 1, h, x, v => by
    dsimp only [padSteps]
    split_ifs with hmq
    · subst hmq
      rfl
    · rw [show v.castLE (by omega : m + 2 ≤ q + 1 + 2) =
        (v.castLE (by omega : m + 2 ≤ q + 2)).castSucc from rfl]
      simpa only [CanonSteps.toNodes, Fin.lastCases_castSucc,
        BranchingProgram.Nodes.eval_node_castSucc] using eval_padSteps hb s (by omega : m ≤ q) x v

/-- Compile any node table `P : Nodes (Fin b) Bool k` directly into an evaluation-equivalent
`CanonSteps b P.branchCount` table together with a node index map. -/
private def nodesToCanon {b : ℕ} :
    {k : ℕ} → (P : BranchingProgram.Nodes (Fin b) Bool k) →
      CanonSteps b P.branchCount × (Fin k → Fin (P.branchCount + 2))
  | _, .empty => (fun j => j.elim0, Fin.elim0)
  | _, .node P (.sink bit) =>
    ((nodesToCanon P).1, Fin.lastCases (BranchingProgram.Nodes.sinkIdx bit) (nodesToCanon P).2)
  | _, .node P (.branch i next) =>
    (Fin.lastCases (i, (nodesToCanon P).2 (next false), (nodesToCanon P).2 (next true))
        (nodesToCanon P).1,
      Fin.lastCases (Fin.last (P.branchCount + 2)) fun u => ((nodesToCanon P).2 u).castSucc)

private theorem CanonSteps.toNodes_lastCases {b m : ℕ}
    (step : Fin b × Fin (m + 2) × Fin (m + 2)) (s : CanonSteps b m) :
    CanonSteps.toNodes (fun j : Fin (m + 1) => Fin.lastCases step s j) =
      s.toNodes.node (.branch step.1 fun a => if a then step.2.2 else step.2.1) := by
  simp only [CanonSteps.toNodes, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem nodesToCanon_spec {b : ℕ} :
    ∀ {k : ℕ} (P : BranchingProgram.Nodes (Fin b) Bool k),
      (∀ x bit, (nodesToCanon P).1.toNodes.eval x (BranchingProgram.Nodes.sinkIdx bit) = bit) ∧
      (∀ x v, (nodesToCanon P).1.toNodes.eval x ((nodesToCanon P).2 v) = P.eval x v)
  | _, .empty => ⟨BranchingProgram.Nodes.eval_twoSink_sinkIdx, fun _ v => v.elim0⟩
  | _, .node P (.sink bit) => by
    obtain ⟨hsink, hev⟩ := nodesToCanon_spec P
    dsimp only [nodesToCanon, BranchingProgram.Nodes.branchCount]
    exact ⟨hsink, fun x => Fin.lastCases
      (by simpa only [Fin.lastCases_last, BranchingProgram.Nodes.eval_node_last_sink] using
        hsink x bit)
      fun u => by
        simpa only [Fin.lastCases_castSucc, BranchingProgram.Nodes.eval_node_castSucc] using
          hev x u⟩
  | _, .node P (.branch i next) => by
    obtain ⟨hsink, hev⟩ := nodesToCanon_spec P
    dsimp only [nodesToCanon, BranchingProgram.Nodes.branchCount]
    rw [CanonSteps.toNodes_lastCases]
    refine ⟨fun x bit => by
        rw [show BranchingProgram.Nodes.sinkIdx (m := P.branchCount + 1) bit =
          (BranchingProgram.Nodes.sinkIdx (m := P.branchCount) bit).castSucc by cases bit <;> rfl,
          BranchingProgram.Nodes.eval_node_castSucc]
        exact hsink x bit,
      fun x => Fin.lastCases ?_ fun u => by
        simpa only [Fin.lastCases_castSucc, BranchingProgram.Nodes.eval_node_castSucc] using
          hev x u⟩
    rw [Fin.lastCases_last, BranchingProgram.Nodes.eval_node_last_branch,
      BranchingProgram.Nodes.eval_node_last_branch]
    cases hx : x i <;> simpa [hx] using hev x (next _)

/-- **Branching-program function counting**: at most `(q + 2) * (b * (q + 2) ^ 2) ^ q` distinct
`b`-bit Boolean functions have branching-program query size at most `q`. -/
theorem card_bpQuerySize_le {b q : ℕ} (hb : 1 ≤ b) :
    #{f : BooleanFunction b | bpQuerySize f ≤ q} ≤ (q + 2) * (b * (q + 2) ^ 2) ^ q := by
  have hsub : (univ.filter fun f : BooleanFunction b => bpQuerySize f ≤ q) ⊆
      univ.image (fun c : CanonBP b q => c.toBP.eval) := fun f hf => by
    obtain ⟨P, hP, hPq⟩ := exists_bp_eval_eq_branchCount_eq f
    have hle : P.nodes.branchCount ≤ q := hPq.le.trans (Finset.mem_filter.1 hf).2
    refine Finset.mem_image.2 ⟨(padSteps hb (nodesToCanon P.nodes).1 hle,
      ((nodesToCanon P.nodes).2 P.start).castLE (by omega)), mem_univ _, funext fun x => ?_⟩
    exact ((eval_padSteps hb _ hle x _).trans ((nodesToCanon_spec P.nodes).2 x P.start)).trans
      (congrFun hP x)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    (by simpa [Finset.card_univ] using card_canonBP_le b q))

/-- Elementary power-of-2 cap on the counting bound: whenever `q + 2 ≤ 2 ^ b`,
`(q + 2) * (b * (q + 2) ^ 2) ^ q ≤ 2 ^ (b + 3 * b * q)`. -/
private theorem canonBP_bound_le_two_pow {b q : ℕ} (hq : q + 2 ≤ 2 ^ b) :
    (q + 2) * (b * (q + 2) ^ 2) ^ q ≤ 2 ^ (b + 3 * b * q) := by
  have hb : b ≤ 2 ^ b := Nat.le_of_lt Nat.lt_two_pow_self
  calc (q + 2) * (b * (q + 2) ^ 2) ^ q
      ≤ 2 ^ b * (2 ^ b * (2 ^ b) ^ 2) ^ q := by gcongr
    _ = 2 ^ (b + 3 * b * q) := by
      rw [pow_add, pow_mul]
      ring

private theorem four_mul_lt_two_pow {b : ℕ} (hb : 5 ≤ b) : 4 * b < 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ']
    omega

/-- **Pure-`ℕ` Shannon existence of a hard Boolean function for branching programs**:
for every `b ≥ 1`, there exists `h : BooleanFunction b` with `2 ^ b < 4 * b * bpQuerySize h`. -/
theorem exists_hard_function_bpQuerySize {b : ℕ} (hb : 1 ≤ b) :
    ∃ h : BooleanFunction b, 2 ^ b < 4 * b * bpQuerySize h := by
  by_cases hb5 : 5 ≤ b
  · have h4b := four_mul_lt_two_pow hb5
    set q := 2 ^ b / (4 * b)
    have h4bq : 4 * b * q ≤ 2 ^ b := Nat.mul_div_le (2 ^ b) (4 * b)
    have hcard :
        #{f : BooleanFunction b | bpQuerySize f ≤ q} < #(univ : Finset (BooleanFunction b)) :=
      (card_bpQuerySize_le hb).trans_lt <| (canonBP_bound_le_two_pow (by nlinarith)).trans_lt <| by
        simpa [BooleanFunction, BitString] using
          Nat.pow_lt_pow_right (by decide) (by nlinarith : b + 3 * b * q < 2 ^ b)
    obtain ⟨h, -, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨h, (Nat.lt_mul_div_succ (2 ^ b) (by omega : 0 < 4 * b)).trans_le
      (Nat.mul_le_mul_left (4 * b) (Nat.lt_of_not_ge (by simpa using hh)))⟩
  · refine ⟨parity b, lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (4 * b) (le_bpQuerySize_parity b))⟩
    rcases (show b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 by omega) with rfl | rfl | rfl | rfl <;> decide

end ShannonCounting

/-! ### Section 3: 1-Per-Block Shrinkage and Worst- and Average-Case Andreev Bounds -/

section AndreevBranchingProgram

/-- Number of query nodes in `P : BranchingProgram (Fin (2 ^ b + b * m)) Bool` reading one of the
`b` selected block variables `andreevBlockVar b m j (t j)`. Depends only on `P` and `t`. -/
private def blockQueryCount {b m : ℕ} (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool)
    (t : Fin b → Fin m) : ℕ :=
  ∑ j : Fin b, #(P.queriesIn {andreevBlockVar b m j (t j)})

/-- Partial assignment on Andreev's `2 ^ b + b * m` inputs fixing the truth-table prefix to `h`,
leaving coordinate `(j, t j)` free in each block `j`, and fixing all other block bits to `z`. -/
private def andreevBlockRestrict {b m : ℕ} (h : BooleanFunction b) (t : Fin b → Fin m)
    (z : BitString (b * m)) : PartialAssignment (Fin (2 ^ b + b * m)) :=
  Fin.addCases
    (fun idx => some (h ((BitString.equivFin b).symm idx)))
    (fun u => if u ∈ prodGraph t then none else some (z u))

private theorem free_andreevBlockRestrict {b m : ℕ} (h : BooleanFunction b)
    (t : Fin b → Fin m) (z : BitString (b * m)) :
    (andreevBlockRestrict h t z).free =
      univ.image (fun j : Fin b => andreevBlockVar b m j (t j)) := by
  ext w
  simp only [PartialAssignment.mem_free, Finset.mem_image, mem_univ, true_and]
  induction w using Fin.addCases with
  | left idx =>
    simp only [andreevBlockRestrict, Fin.addCases_left, reduceCtorEq, false_iff, not_exists]
    intro j hj
    fin_index [andreevBlockVar]
  | right u =>
    simp only [andreevBlockRestrict, Fin.addCases_right, andreevBlockVar]
    by_cases hu : u ∈ prodGraph t
    · refine iff_of_true (by simp [hu]) ⟨(finProdFinEquiv.symm u).1, ?_⟩
      rw [← (mem_prodGraph_iff t u).1 hu, Prod.mk.eta, Equiv.apply_symm_apply]
    · exact iff_of_false (by simp [hu]) fun ⟨j, hj⟩ =>
        hu ((Fin.natAdd_injective _ _ hj).symm ▸ by simp [mem_prodGraph_iff])

private theorem andreevBlockVar_diag_injective {b m : ℕ} (t : Fin b → Fin m) :
    Function.Injective (fun j : Fin b => andreevBlockVar b m j (t j)) :=
  fun _ _ h => (Prod.ext_iff.1 (finProdFinEquiv.injective (Fin.natAdd_injective _ _ h))).1

/-- Restrict `P` to the `b`-bit Boolean function `u ↦ P(h, blockEmbed t z u)` (`b ≥ 1`). -/
private def restrictBlock {b m : ℕ} (hb : 1 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool)
    (h : BooleanFunction b) (t : Fin b → Fin m) (z : BitString (b * m)) :
    BranchingProgram (Fin b) Bool :=
  let proj : Fin (2 ^ b + b * m) → Fin b :=
    Fin.addCases (fun _ => ⟨0, hb⟩) (fun u => (finProdFinEquiv.symm u).1)
  ((P.restrict (andreevBlockRestrict h t z)).rename proj).flipCoords (blockRestParity t z)

private theorem eval_restrictBlock {b m : ℕ} (hb : 1 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool)
    (h : BooleanFunction b) (t : Fin b → Fin m) (z : BitString (b * m)) (x : BitString b) :
    (restrictBlock hb P h t z).eval x =
      P.eval (Fin.append ((BitString.equivFin b).arrowCongr (Equiv.refl Bool) h)
        (blockEmbed t z x)) := by
  simp only [restrictBlock, BranchingProgram.eval_flipCoords, BranchingProgram.eval_rename,
    BranchingProgram.eval_restrict]
  congr 1
  funext w
  induction w using Fin.addCases with
  | left idx => simp [andreevBlockRestrict, PartialAssignment.fill, Fin.append_left]
  | right u =>
    simp only [andreevBlockRestrict, PartialAssignment.fill, Fin.addCases_right, Fin.append_right,
      blockEmbed, Finset.piecewise, Function.comp_apply]
    split_ifs <;> rfl

private theorem branchCount_restrictBlock {b m : ℕ} (hb : 1 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool)
    (h : BooleanFunction b) (t : Fin b → Fin m) (z : BitString (b * m)) :
    (restrictBlock hb P h t z).branchCount = blockQueryCount P t := by
  dsimp only [restrictBlock]
  rw [BranchingProgram.branchCount_flipCoords, BranchingProgram.branchCount_rename,
    BranchingProgram.branchCount_restrict, free_andreevBlockRestrict,
    BranchingProgram.card_queriesIn_eq_sum]
  exact Finset.sum_image fun _ _ _ _ h => andreevBlockVar_diag_injective t h

/-- Exact `1`-per-block average query count:
`m * ∑ t, blockQueryCount P t ≤ m ^ b * P.branchCount`. -/
private theorem mul_sum_blockQueryCount_le {b m : ℕ}
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool) :
    m * ∑ t : Fin b → Fin m, blockQueryCount P t ≤ m ^ b * P.branchCount := by
  unfold blockQueryCount
  rw [Finset.sum_comm, Finset.mul_sum]
  have hper (j : Fin b) :
      m * ∑ t : Fin b → Fin m, #(P.queriesIn {andreevBlockVar b m j (t j)}) =
        m ^ b * ∑ r : Fin m, #(P.queriesIn {andreevBlockVar b m j r}) := by
    let e := Equiv.piSplitAt j (fun _ : Fin b => Fin m)
    rw [← Fintype.sum_equiv e.symm (fun p => #(P.queriesIn {andreevBlockVar b m j (e.symm p j)}))
      _ (fun _ => rfl), Fintype.sum_prod_type]
    have hev (r : Fin m) (g : {k : Fin b // k ≠ j} → Fin m) : e.symm (r, g) j = r := by simp [e]
    simp_rw [hev, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_subtype_compl,
      Fintype.card_unique, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
    have hb : 1 ≤ b := Nat.pos_of_ne_zero fun h => (h ▸ j).elim0
    rw [← pow_succ', Nat.sub_add_cancel hb]
  rw [Finset.sum_congr rfl fun j _ => hper j, ← Finset.mul_sum]
  refine Nat.mul_le_mul_left _ ?_
  rw [← Fintype.sum_prod_type',
    ← Finset.sum_image (f := fun w => #(P.queriesIn {w}))
      (g := fun p : Fin b × Fin m => andreevBlockVar b m p.1 p.2)
      fun _ _ _ _ h => finProdFinEquiv.injective (Fin.natAdd_injective _ _ h),
    ← P.card_queriesIn_eq_sum]
  exact P.card_queriesIn_le_branchCount _

/-- Existence of a `1`-per-block selection `t` with `blockQueryCount P t * m ≤ P.branchCount`. -/
private theorem exists_blockQueryCount_mul_le {b m : ℕ} (hm : 1 ≤ m)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool) :
    ∃ t : Fin b → Fin m, blockQueryCount P t * m ≤ P.branchCount := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine (Finset.exists_le_of_sum_le Finset.univ_nonempty ?_).imp fun _ h => h.2
  rw [← Finset.sum_mul, mul_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
  exact mul_sum_blockQueryCount_le P

/-- **Universal worst-case Andreev branching-program reduction**: for every `b, m : ℕ` and
`h : BooleanFunction b`, `bpQuerySize h * m ≤ bpQuerySize (andreev b m)`. -/
theorem bpQuerySize_mul_le_bpQuerySize_andreev {b m : ℕ}
    (h : BooleanFunction b) : bpQuerySize h * m ≤ bpQuerySize (andreev b m) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [show h = fun _ => h Fin.elim0 from funext fun x => congrArg h (Subsingleton.elim x _),
      bpQuerySize_const]
    simp
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨P, hP, hPq⟩ := exists_bp_eval_eq_branchCount_eq (andreev b m)
      obtain ⟨t, ht⟩ := exists_blockQueryCount_mul_le hm P
      exact (Nat.mul_le_mul_right m <|
        (bpQuerySize_le (P := restrictBlock hb P h t (fun _ => false))
          (funext fun x => by rw [eval_restrictBlock, hP, andreev_append_blockEmbed])).trans_eq
            (branchCount_restrictBlock hb P h t _)).trans (ht.trans_eq hPq)

/-- Shared arithmetic bounds for `m = 2 ^ b / b` and `N = 2 ^ b + b * m`. -/
private theorem andreev_div_bounds {b : ℕ} (hb : 1 ≤ b) :
    2 ^ b + b * (2 ^ b / b) ≤ 2 * 2 ^ b ∧ 2 ^ b ≤ 2 * (b * (2 ^ b / b)) := by
  have hle := Nat.mul_div_le (2 ^ b) b
  have hb_le : b ≤ b * (2 ^ b / b) :=
    Nat.le_mul_of_pos_right b (Nat.div_pos (Nat.le_of_lt Nat.lt_two_pow_self) hb)
  have hrem := Nat.div_add_mod (2 ^ b) b
  have hmod := Nat.mod_lt (2 ^ b) hb
  omega

/-- **Worst-case `Ω(N² / log² N)` Andreev lower bound for deterministic branching programs**
(original adaptation of Andreev's block-parity method [Andreev1987] to branching programs):
for every `b ≥ 1` with `m = 2 ^ b / b` and `N = 2 ^ b + b * m`,
`N ^ 2 ≤ 32 * b ^ 2 * bpQuerySize (andreev b m)`. -/
theorem pow_two_le_mul_bpQuerySize_andreev_div {b : ℕ} (hb : 1 ≤ b) :
    (2 ^ b + b * (2 ^ b / b)) ^ 2 ≤ 32 * b ^ 2 * bpQuerySize (andreev b (2 ^ b / b)) := by
  obtain ⟨h, hh⟩ := exists_hard_function_bpQuerySize hb
  obtain ⟨hN, hbm⟩ := andreev_div_bounds hb
  have hred := bpQuerySize_mul_le_bpQuerySize_andreev (m := 2 ^ b / b) h
  have h1 : (2 ^ b + b * (2 ^ b / b)) ^ 2 ≤ 8 * b * (2 ^ b * (2 ^ b / b)) := by nlinarith
  have h2 : 8 * b * (2 ^ b * (2 ^ b / b)) ≤ 32 * b ^ 2 * (bpQuerySize h * (2 ^ b / b)) := by
    nlinarith
  exact h1.trans (h2.trans (Nat.mul_le_mul_left _ hred))

/-! ### Section 4: Average-Case `Ω(ε² N² / log² N)` Andreev Lower Bound -/

/-- Exact uniformity of `blockEmbed`: summing `φ (blockEmbed t z u)` over `(z, u)` hits every
`y : BitString (b * m)` exactly `2 ^ b` times. -/
private theorem sum_sum_blockEmbed {b m : ℕ} (t : Fin b → Fin m) (φ : BitString (b * m) → ℝ) :
    ∑ z : BitString (b * m), ∑ u : BitString b, φ (blockEmbed t z u) =
      2 ^ b * ∑ y : BitString (b * m), φ y := by
  have hinj : Function.Injective fun p : BitString (b * m) × BitString b =>
      (blockEmbed t p.1 p.2, fun j : Fin b => p.1 (finProdFinEquiv (j, t j))) := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    obtain ⟨hy, hv⟩ := Prod.mk.inj h
    have hz : z = z' := funext fun i => by
      by_cases hi : i ∈ prodGraph t
      · have := congrFun hv (finProdFinEquiv.symm i).1
        rwa [← (mem_prodGraph_iff t i).1 hi, Prod.mk.eta, Equiv.apply_symm_apply] at this
      · simpa [blockEmbed, hi] using congrFun hy i
    subst hz
    refine Prod.ext rfl (funext fun j => ?_)
    have hmem : finProdFinEquiv (j, t j) ∈ prodGraph t := by simp [mem_prodGraph_iff]
    simpa only [blockEmbed, Finset.piecewise_eq_of_mem _ _ _ hmem, Equiv.symm_apply_apply,
      Bool.xor_left_inj] using congrFun hy (finProdFinEquiv (j, t j))
  rw [← Fintype.sum_prod_type', Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 hinj)
    _ (fun q => φ q.1) fun _ => rfl, Fintype.sum_prod_type' (fun y (_ : BitString b) => φ y)]
  simp [Finset.mul_sum, BitString]

/-- Exact uniformity of the block embedding for any branching program `P` and any fixed
block selection `t : Fin b → Fin m`. -/
private theorem sum_sum_agree_restrictBlock {b m : ℕ} (hb : 1 ≤ b)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool) (t : Fin b → Fin m) :
    ∑ z : BitString (b * m), ∑ h : BooleanFunction b,
        (#{u : BitString b | (restrictBlock hb P h t z).eval u = h u} : ℝ) =
      (2 ^ b : ℝ) * (#{w : BitString (2 ^ b + b * m) | P.eval w = andreev b m w} : ℝ) := by
  let enc := (BitString.equivFin b).arrowCongr (Equiv.refl Bool)
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_boole (R := ℝ), eval_restrictBlock]
  have hstep (h : BooleanFunction b) := sum_sum_blockEmbed t fun y =>
    if P.eval (Fin.append (enc h) y) = andreev b m (Fin.append (enc h) y) then (1 : ℝ) else 0
  simp_rw [enc, andreev_append_blockEmbed] at hstep
  rw [Finset.sum_congr rfl fun h _ => hstep h, ← Finset.mul_sum]
  congr 1
  rw [← (Fin.appendEquiv (2 ^ b) (b * m)).sum_comp, Fintype.sum_prod_type]
  exact Fintype.sum_equiv enc _ _ fun _ => rfl

private theorem card_bitString_le_two_pow {k : ℕ} (s : Finset (BitString k)) :
    (#s : ℝ) ≤ (2 ^ k : ℝ) := by
  simpa [BitString] using (Nat.cast_le (α := ℝ)).2 (Finset.card_le_univ s)

/-- **Finite average-case Andreev branching-program bound** (original; uses [Hoeffding1963]):
if `P` agrees with `andreev b m` on at least a `1 / 2 + ε` fraction of all `2 ^ (2 ^ b + b * m)`
inputs (`b ≥ 1`, `m ≥ 1`, `ε > 0`), then for `q := P.branchCount / m`:
`ε ^ 2 * 2 ^ b / 2 ≤ Real.log (2 / ε) + Real.log ((q + 2) * (b * (q + 2) ^ 2) ^ q)`. -/
theorem sq_mul_two_pow_le_of_agree_andreev_bp {b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m)
    (P : BranchingProgram (Fin (2 ^ b + b * m)) Bool) {ε : ℝ} (hε : 0 < ε)
    (hagree :
      (1 / 2 + ε) * (2 ^ (2 ^ b + b * m) : ℝ) ≤
        (#{w : BitString (2 ^ b + b * m) | P.eval w = andreev b m w} : ℝ)) :
    ε ^ 2 * (2 ^ b : ℝ) / 2 ≤
      Real.log (2 / ε) +
        Real.log ((((P.branchCount / m + 2) *
          (b * (P.branchCount / m + 2) ^ 2) ^ (P.branchCount / m) : ℕ) : ℝ)) := by
  obtain ⟨t₀, ht₀⟩ := exists_blockQueryCount_mul_le hm P
  set q := P.branchCount / m
  let ag (z : BitString (b * m)) (h : BooleanFunction b) : ℝ :=
    (#{u : BitString b | (restrictBlock hb P h t₀ z).eval u = h u} : ℝ)
  obtain ⟨z₀, -, hz₀⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (show
      ∑ _z : BitString (b * m), (1 / 2 + ε) * (2 ^ (2 ^ b) : ℝ) * (2 ^ b : ℝ) ≤
        ∑ z : BitString (b * m), ∑ h : BooleanFunction b, ag z h by
    rw [sum_sum_agree_restrictBlock hb P t₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show (Fintype.card (BitString (b * m)) : ℝ) = (2 ^ (b * m) : ℝ) by simp [BitString]]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hagree (by positivity))
    rw [pow_add]
    ring_nf
    rfl)
  set τ : ℝ := (2 ^ b : ℝ) / 2 + ε / 2 * (2 ^ b : ℝ)
  let Good : Finset (BooleanFunction b) := univ.filter fun h => τ ≤ ag z₀ h
  have hGood_card : (ε / 2) * (2 ^ (2 ^ b) : ℝ) ≤ (#Good : ℝ) := by
    have hsum : ∑ h : BooleanFunction b, ag z₀ h ≤
        (2 ^ (2 ^ b) : ℝ) * τ + (#Good : ℝ) * (2 ^ b : ℝ) := by
      have := Finset.sum_le_sum (s := (univ : Finset (BooleanFunction b))) fun h _ =>
        show ag z₀ h ≤ τ + if h ∈ Good then (2 ^ b : ℝ) else 0 by
          split_ifs with hh
          · linarith [card_bitString_le_two_pow {u | (restrictBlock hb P h t₀ z₀).eval u = h u},
              show (0 : ℝ) ≤ τ by positivity]
          · simpa only [add_zero] using le_of_not_ge fun hge =>
              hh (Finset.mem_filter.2 ⟨mem_univ _, hge⟩)
      simpa [Finset.sum_add_distrib, Finset.sum_ite_mem, BooleanFunction, BitString] using this
    dsimp only [τ] at hsum
    nlinarith [show (0 : ℝ) < (2 ^ b : ℝ) by positivity]
  set M : ℝ := (((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)
  have hGood_upper :
      (#Good : ℝ) ≤ M * ((2 ^ (2 ^ b) : ℝ) * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2))) := by
    let Pool : Finset (BooleanFunction b) := univ.filter fun g => bpQuerySize g ≤ q
    have hsub : Good ⊆ Pool.biUnion fun g =>
        univ.filter fun h : BooleanFunction b => τ ≤ (#{u : BitString b | g u = h u} : ℝ) :=
      fun h hh => Finset.mem_biUnion.2 ⟨(restrictBlock hb P h t₀ z₀).eval,
        Finset.mem_filter.2 ⟨mem_univ _, (bpQuerySize_le rfl).trans
          ((branchCount_restrictBlock hb P h t₀ z₀).le.trans ((Nat.le_div_iff_mul_le hm).2 ht₀))⟩,
        Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hh).2⟩⟩
    refine ((Nat.cast_le (α := ℝ)).2
        ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun g _ => ?_).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      dsimp only [Pool, M]
      exact_mod_cast card_bpQuerySize_le (b := b) (q := q) hb
    simpa [BitString, τ, show 2 * (ε / 2 * (2 ^ b : ℝ)) ^ 2 / (2 ^ b : ℝ) =
        ε ^ 2 * (2 ^ b : ℝ) / 2 by field_simp] using
      BitString.card_filter_add_le_card_agree_le g (t := ε / 2 * (2 ^ b : ℝ)) (by positivity)
  have hlog := Real.log_le_log (by positivity)
    (show ε / 2 ≤ M * Real.exp (-(ε ^ 2 * (2 ^ b : ℝ) / 2)) by
      nlinarith [hGood_card.trans hGood_upper, show (0 : ℝ) < (2 ^ (2 ^ b) : ℝ) by positivity])
  rw [Real.log_mul (Nat.cast_pos.2 (by positivity)).ne' (Real.exp_pos _).ne', Real.log_exp,
    show Real.log (ε / 2) = -Real.log (2 / ε) by rw [← Real.log_inv, inv_div]] at hlog
  linarith

/-- **Explicit `Ω(ε² N² / log² N)` average-case Andreev lower bound for deterministic branching
programs** (original): for every `b : ℕ` with `m = 2 ^ b / b`, `N = 2 ^ b + b * m`, and `ε > 0`
satisfying `8 * (Real.log (2 / ε) + b) ≤ ε ^ 2 * 2 ^ b`, every deterministic branching program `P`
agreeing with `andreev b m` on at least a `1 / 2 + ε` fraction of all inputs satisfies
`ε ^ 2 * N ^ 2 / (96 * b ^ 2) ≤ P.branchCount`. -/
theorem branchCount_ge_mul_sq_div_log_sq_of_agree_andreev {b : ℕ}
    (P : BranchingProgram (Fin (2 ^ b + b * (2 ^ b / b))) Bool)
    {ε : ℝ} (hε0 : 0 < ε)
    (hregime : 8 * (Real.log (2 / ε) + (b : ℝ)) ≤ ε ^ 2 * (2 ^ b : ℝ))
    (hagree :
      (1 / 2 + ε) * (2 ^ (2 ^ b + b * (2 ^ b / b)) : ℝ) ≤
        (#{w : BitString (2 ^ b + b * (2 ^ b / b)) |
          P.eval w = andreev b (2 ^ b / b) w} : ℝ)) :
    ε ^ 2 * ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 2 / (96 * (b : ℝ) ^ 2) ≤
      (P.branchCount : ℝ) := by
  have hε1 : ε ≤ 1 / 2 := by
    nlinarith [card_bitString_le_two_pow {w | P.eval w = andreev b (2 ^ b / b) w},
      show (0 : ℝ) < (2 ^ (2 ^ b + b * (2 ^ b / b)) : ℝ) by positivity]
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hb : 5 ≤ b := by
    have hlog4 : (1 : ℝ) ≤ Real.log (2 / ε) := by
      refine le_trans ?_ (Real.log_le_log (by positivity)
        ((le_div_iff₀ hε0).2 (by linarith) : (2 : ℝ) ^ (2 : ℕ) ≤ 2 / ε))
      rw [Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_gt_d9]
    have h32 : 32 * (1 + b) ≤ 2 ^ b := by
      exact_mod_cast (show (32 : ℝ) * (1 + (b : ℝ)) ≤ (2 ^ b : ℝ) by
        nlinarith [hregime, hlog4, hε2, show (0 : ℝ) < (2 ^ b : ℝ) by positivity])
    by_contra hlt
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> omega
  have h4b := four_mul_lt_two_pow hb
  set q := P.branchCount / (2 ^ b / b)
  obtain ⟨hN_nat, hbm_nat⟩ := andreev_div_bounds (by omega : 1 ≤ b)
  have hN_le : ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ≤ 2 * (2 ^ b : ℝ) := by exact_mod_cast hN_nat
  have hbm : (2 ^ b : ℝ) ≤ 2 * ((b : ℝ) * ((2 ^ b / b : ℕ) : ℝ)) := by exact_mod_cast hbm_nat
  have hq_lower : ε ^ 2 * (2 ^ b : ℝ) ≤ 12 * (b : ℝ) * (q : ℝ) := by
    by_cases hq2 : q + 2 ≤ 2 ^ b
    · have hmain := sq_mul_two_pow_le_of_agree_andreev_bp (by omega)
        (Nat.div_pos (by omega) (by omega)) P hε0 hagree
      have hlog_cap : Real.log ((((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ)) ≤
          ((b : ℝ) + 3 * (b : ℝ) * (q : ℝ)) * Real.log 2 := by
        simpa [Nat.cast_add, Nat.cast_mul, mul_assoc] using
          (Real.log_le_log (Nat.cast_pos.2 (by positivity))
            (by exact_mod_cast canonBP_bound_le_two_pow hq2 :
              (((q + 2) * (b * (q + 2) ^ 2) ^ q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (b + 3 * b * q))).trans_eq
            (Real.log_pow 2 _)
      nlinarith [hmain, hregime, hlog_cap, Real.log_two_lt_d9,
        show (0 : ℝ) ≤ (b : ℝ) + 3 * (b : ℝ) * (q : ℝ) by positivity]
    · cast_nlinarith [hb, hε2, (by exact_mod_cast (show 2 ^ b ≤ 2 * q by omega) :
        (2 ^ b : ℝ) ≤ 2 * (q : ℝ))]
  have hNsq : ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 2 ≤ 4 * (2 ^ b : ℝ) ^ 2 := by nlinarith
  have hsq : (2 ^ b : ℝ) ^ 2 ≤ 2 * (2 ^ b : ℝ) * ((b : ℝ) * ((2 ^ b / b : ℕ) : ℝ)) := by
    nlinarith [show (0 : ℝ) ≤ (2 ^ b : ℝ) by positivity]
  have hqm : (q : ℝ) * ((2 ^ b / b : ℕ) : ℝ) ≤ (P.branchCount : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self P.branchCount (2 ^ b / b)
  exact (div_le_iff₀ (by positivity)).2 <| by
    nlinarith [show (0 : ℝ) ≤ ε ^ 2 by positivity,
      show (0 : ℝ) ≤ (b : ℝ) * ((2 ^ b / b : ℕ) : ℝ) by positivity,
      show (0 : ℝ) ≤ (b : ℝ) ^ 2 by positivity]

-- Concrete non-vacuity check of `branchCount_ge_mul_sq_div_log_sq_of_agree_andreev` at `b = 10`,
-- `ε = 1 / 2`: the regime guard holds and the resulting query lower bound exceeds `100`.
private example :
    8 * (Real.log (2 / (1 / 2 : ℝ)) + (10 : ℝ)) ≤ (1 / 2 : ℝ) ^ 2 * (2 ^ 10 : ℝ) ∧
    (100 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * ((2 ^ 10 + 10 * (2 ^ 10 / 10) : ℕ) : ℝ) ^ 2 /
      (96 * (10 : ℝ) ^ 2) := by
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) = 2 * Real.log 2 := by
    rw [show (2 : ℝ) / (1 / 2) = 2 ^ (2 : ℕ) by ring, Real.log_pow]
    ring
  rw [hlog4, show ((2 ^ 10 + 10 * (2 ^ 10 / 10) : ℕ) : ℝ) = 2044 by
    exact_mod_cast (show 2 ^ 10 + 10 * (2 ^ 10 / 10) = 2044 by decide)]
  constructor <;> linarith [Real.log_two_lt_d9]

end AndreevBranchingProgram

end Cslib.BranchingPrograms
