/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.AndOrTree.Randomized
public import CslibFrontier.Computability.QueryComplexity.PointerFunction
public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Data.Finset.Expect.Chebyshev
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import CslibFrontier.Foundations.NumberTheory.Harmonic
import CslibFrontier.Probability.UniformOrder
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Randomized query separations on the pointer function and refutation of Saks–Wigderson

Building on the direct-pointer (fan-out) `m × (m + 1)` pointer function `pointerFn m` defined in
`CslibFrontier.Computability.QueryComplexity.PointerFunction` (where
`D(pointerFn m) ≥ m * (m + 3) / 2` and `C(pointerFn m) ≤ 2 * (m + 1) * cellBits m`), this module
constructs explicit bounded-error (one-sided) and zero-error randomized decision trees and proves:

1. **Near-linear one-sided bounded-error randomized upper bound (`R_ε` for `ε ≥ 1 / 4`):**
   Maintaining an active column set `A` of size `k = r + 2`, the Monte Carlo algorithm
   (`mcPointerAlg`) samples `⌈m / (r + 1)⌉ * (⌊log₂ (m + 1)⌋ + 3)` uniformly random rows of the
   minimum active column `a = min A`. Whenever `a` is the unique valid column `j*`, each probe hits
   `A \ {j*}` with probability `(r + 1) / m` and eliminates a non-valid column; otherwise no valid
   column can ever be eliminated. After `m` elimination rounds, a single deterministic verification
   checks the surviving column, giving zero false positives
   (`Cslib.QueryComplexity.mcPointerAlg_errorProb_eq_zero_of_false`), worst-case error at most
   `m * 2 ^ (-(⌊log₂ (m + 1)⌋ + 3)) ≤ 1 / 4` (`Cslib.QueryComplexity.mcPointerAlg_computes`),
   depth `O(m log³ m)` (`Cslib.QueryComplexity.depth_mcPointerAlg_le`), and the corresponding upper
   bound on `R_ε(pointerFn m)` for every `ε ≥ 1 / 4`
   (`Cslib.QueryComplexity.randomizedComplexity_pointerFn_le`).
2. **Near-quadratic one-sided `R₁ = Õ(√D)` and `D = Ω̃(R_ε²)` separation**
   [MukhopadhyaySanyal2015] [GoosPitassiWatson2018] [AmbainisBalodisBelovsLeeSanthaSmotrovs2017]:
   For every exponent `α > 1 / 2`, eventually (`∀ᶠ m in Filter.atTop`)
   `((mcPointerAlg m).depth : ℝ) < (D(pointerFn m) : ℝ) ^ α`
   (`Cslib.QueryComplexity.eventually_depth_mcPointerAlg_lt_complexity_rpow`), and hence
   `(R_ε(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α` for every `ε ≥ 1 / 4`
   (`Cslib.QueryComplexity.eventually_randomizedComplexity_lt_complexity_rpow`). Because
   `mcPointerAlg m` has zero false positives and error at most `1 / 4`, this formally witnesses the
   one-sided `R₁ = Õ(√D)` separation of [MukhopadhyaySanyal2015] on the fan-out pointer function
   `pointerFn m`.
3. **Zero-error Las Vegas upper bound (`R₀(pointerFn m) = O(m^{3/2} log m) = Õ(D^{3/4})`):**
   Working on the direct-pointer (fan-out) `m × (m + 1)` variant `pointerFn m` (rather than the
   sequential pointer-chain variant of [MukhopadhyaySanyal2015]), in each elimination round
   (`|A| = k ≥ 2`) the Las Vegas algorithm (`lvPointerAlg`) scans column `a = min A` in a uniformly
   random row permutation `π : Equiv.Perm (Fin m)`, tracking seen target columns outside `A` and
   stopping on the first zero-error elimination witness (a `false` cell, a pointer into `A`, or a
   duplicate target column). Combining a first-hit symmetry bound when many rows stop immediately
   with a telescoping second-moment birthday bound over disjoint colliding pairs gives `O(m / √k)`
   expected cell probes per round, summing to `O(m^{3/2} log m)` expected bit queries
   (`Cslib.QueryComplexity.zeroErrorComplexity_pointerFn_le`) and eventually
   `R₀(pointerFn m) < c * D(pointerFn m) ^ α` for every `α > 3 / 4` and `c > 0`
   (`Cslib.QueryComplexity.eventually_zeroErrorComplexity_lt_mul_complexity_rpow`).
4. **Formal refutation of the Saks–Wigderson (1986) conjecture**
   [SaksWigderson1986] [MukhopadhyaySanyal2015] [AmbainisBalodisBelovsLeeSanthaSmotrovs2017]:
   Since `3 / 4 = 0.75 < log₂ ((1 + √33) / 4) ≈ 0.7537`
   (`Cslib.QueryComplexity.NandTree.three_quarters_lt_logb_directionalRate`), `pointerFn m`
   eventually beats the Saks–Wigderson NAND-tree exponent `Real.logb 2 NandTree.directionalRate` by
   any constant factor `c > 0`, yielding `Cslib.QueryComplexity.not_saksWigderson_conjecture`.

## Main definitions

* `Cslib.QueryComplexity.mcPointerAlg`: one-sided bounded-error Monte Carlo randomized decision
  tree for `pointerFn m`.
* `Cslib.QueryComplexity.lvPointerAlg`: zero-error Las Vegas randomized decision tree for the
  direct-pointer (fan-out) grid function `pointerFn m`.

## Main results

* `Cslib.QueryComplexity.mcPointerAlg_errorProb_eq_zero_of_false`,
  `Cslib.QueryComplexity.mcPointerAlg_computes`,
  `Cslib.QueryComplexity.depth_mcPointerAlg_le`:
  `mcPointerAlg m` has zero false positives, computes `pointerFn m` with error at most `1 / 4`,
  and has depth `O(m log³ m)`.
* `Cslib.QueryComplexity.randomizedComplexity_pointerFn_le`:
  explicit `O(m log³ m)` upper bound on `R_ε(pointerFn m)` for `ε ≥ 1 / 4`.
* `Cslib.QueryComplexity.eventually_depth_mcPointerAlg_lt_complexity_rpow`,
  `Cslib.QueryComplexity.eventually_randomizedComplexity_lt_complexity_rpow`:
  near-quadratic one-sided and bounded-error separations `∀ α > 1 / 2, ∀ᶠ m, (mcPointerAlg m).depth
  < D(pointerFn m) ^ α` and `(R_ε(pointerFn m) : ℝ) < D(pointerFn m) ^ α` (`ε ≥ 1 / 4`).
* `Cslib.QueryComplexity.lvPointerAlg_computes`,
  `Cslib.QueryComplexity.expectedCost_lvPointerAlg_le`:
  `lvPointerAlg m` computes `pointerFn m` with zero error (`Computes 0`) and expected query cost
  `O(m^{3/2} log m)`.
* `Cslib.QueryComplexity.zeroErrorComplexity_pointerFn_le`:
  explicit `O(m^{3/2} log m)` upper bound on `R₀(pointerFn m)`.
* `Cslib.QueryComplexity.eventually_zeroErrorComplexity_lt_mul_complexity_rpow`:
  `∀ α > 3 / 4, ∀ c > 0, ∀ᶠ m, R₀(pointerFn m) < c * D(pointerFn m) ^ α`.
* `Cslib.QueryComplexity.not_saksWigderson_conjecture`:
  formal refutation of the Saks–Wigderson (1986) conjecture.

## References

* [M. Saks, A. Wigderson, *Probabilistic Boolean decision trees and the complexity of evaluating
  game trees*][SaksWigderson1986]
* [S. Mukhopadhyay, S. Sanyal, *Towards better separation between deterministic and randomized
  query complexity*][MukhopadhyaySanyal2015]
* [M. Göös, T. Pitassi, T. Watson, *Deterministic communication vs. partition
  number*][GoosPitassiWatson2018]
* [A. Ambainis, K. Balodis, A. Belovs, T. Lee, M. Santha, J. Smotrovs, *Separations in query
  complexity based on pointer functions*][AmbainisBalodisBelovsLeeSanthaSmotrovs2017]
-/

public section

namespace Cslib.QueryComplexity

open Finset BitString DecisionTree RandomizedDecisionTree
open scoped BigOperators Nat NNReal

/-! ### Shared cell-reading, column-verification, and row-probing decision trees -/

section CellPrimitives

/-- Single-bit query reading `cellVal x i j`. -/
private def readValTree (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    DecisionTree (Fin (pointerBits m)) Bool :=
  .node (valBit m i j) (.leaf false) (.leaf true)

private theorem eval_readValTree (m : ℕ) (i : Fin m) (j : Fin (m + 1))
    (x : BitString (pointerBits m)) :
    (readValTree m i j).eval x = cellVal x i j := by
  simp only [readValTree, valBit, eval_node, eval_leaf, cellVal]
  cases x (pointerIndexEquiv m ((i, j), ⟨0, by unfold cellBits; omega⟩)) <;> rfl

private theorem depth_readValTree (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    (readValTree m i j).depth = 1 := rfl

/-- Decode `(val, rowPtr, colPtr)` from the `cellBits m` bits of cell `(i, j)` by constructing a
dummy input agreeing with `bits` on cell `(i, j)`. -/
private def decodeCellBits {m : ℕ} (i : Fin m) (j : Fin (m + 1))
    (bits : Fin (cellBits m) → Bool) : Bool × Fin m × Fin (m + 1) :=
  let y : BitString (pointerBits m) := fun idx => bits ((pointerIndexEquiv m).symm idx).2
  (cellVal y i j, cellRowPtr y i j, cellColPtr y i j)

/-- Query all `cellBits m` bits of cell `(i, j)` and output `(val, rowPtr, colPtr)`. -/
private def readCellTree (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    DecisionTree (Fin (pointerBits m)) (Bool × Fin m × Fin (m + 1)) :=
  (DecisionTree.seqFin fun off : Fin (cellBits m) =>
      .node (pointerIndexEquiv m ((i, j), off)) (.leaf false) (.leaf true)).bind
    fun bits => .leaf (decodeCellBits i j bits)

private theorem eval_readCellTree (m : ℕ) (i : Fin m) (j : Fin (m + 1))
    (x : BitString (pointerBits m)) :
    (readCellTree m i j).eval x = (cellVal x i j, cellRowPtr x i j, cellColPtr x i j) := by
  have hbit (b : Bool) : cond b true false = b := by cases b <;> rfl
  simp only [readCellTree, eval_bind, eval_seqFin, eval_leaf, eval_node, decodeCellBits, hbit]
  exact Prod.ext (by simp [cellVal])
    (Prod.ext (Fin.ext (by simp [cellRowPtr])) (Fin.ext (by simp [cellColPtr])))

private theorem depth_readCellTree_le (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    (readCellTree m i j).depth ≤ cellBits m := by
  refine (depth_bind_le _ _ fun _ => (depth_leaf _).le).trans ?_
  simpa using depth_seqFin_le
    (fun off : Fin (cellBits m) =>
      DecisionTree.node (pointerIndexEquiv m ((i, j), off)) (.leaf false) (.leaf true))
    fun _ => le_rfl

/-- Deterministically verify whether column `j` satisfies `IsValidCol x j`, querying all `m` cells
in column `j` and the `m` target value bits (`≤ m * (cellBits m + 1)` bit queries). -/
private def verifyColTree (m : ℕ) (j : Fin (m + 1)) :
    DecisionTree (Fin (pointerBits m)) Bool :=
  (DecisionTree.seqFin fun i : Fin m => readCellTree m i j).bind fun cells =>
    (DecisionTree.seqFin fun i : Fin m =>
        readValTree m (cells i).2.1 (cells i).2.2).bind fun targetVals =>
      .leaf (decide (
        (∀ i : Fin m, (cells i).1 = true) ∧
        (∀ i : Fin m, (cells i).2.2 ≠ j) ∧
        (∀ i₁ i₂ : Fin m, (cells i₁).2.2 = (cells i₂).2.2 → i₁ = i₂) ∧
        (∀ i : Fin m, targetVals i = false)))

private theorem eval_verifyColTree (m : ℕ) (j : Fin (m + 1)) (x : BitString (pointerBits m)) :
    (verifyColTree m j).eval x = decide (IsValidCol x j) := by
  simp only [verifyColTree, eval_bind, eval_seqFin, eval_readCellTree, eval_readValTree,
    eval_leaf, decide_eq_decide]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

private theorem depth_verifyColTree_le (m : ℕ) (j : Fin (m + 1)) :
    (verifyColTree m j).depth ≤ m * (cellBits m + 1) := by
  refine (depth_bind_le (d := m) _ _ fun cells => ?_).trans ?_
  · refine (depth_bind_le (d := 0) _ _ fun _ => (depth_leaf _).le).trans ?_
    have := depth_seqFin_le (fun i : Fin m => readValTree m (cells i).2.1 (cells i).2.2)
      fun _ => (depth_readValTree m _ _).le
    omega
  · have := depth_seqFin_le (fun i : Fin m => readCellTree m i j)
      fun i => depth_readCellTree_le m i j
    nlinarith

/-- Probe row `i` of active column `a ∈ A` with previously observed target columns `seen`:
returns `Sum.inl e` for a zero-error elimination of `e ∈ A`, or `Sum.inr c` if cell `(i, a)` has
`val = true` and points to `c ∉ A` with `c ∉ seen`. -/
private def probeRowTree (m : ℕ) (A seen : Finset (Fin (m + 1))) (a : Fin (m + 1)) (i : Fin m) :
    DecisionTree (Fin (pointerBits m)) (Sum (Fin (m + 1)) (Fin (m + 1))) :=
  (readCellTree m i a).bind fun ⟨v, r, c⟩ =>
    if !v || c == a || c ∈ seen then
      .leaf (Sum.inl a)
    else if c ∈ A then
      (readValTree m r c).bind fun tv =>
        if tv then .leaf (Sum.inl a) else .leaf (Sum.inl c)
    else
      .leaf (Sum.inr c)

private theorem depth_probeRowTree_le (m : ℕ) (A seen : Finset (Fin (m + 1)))
    (a : Fin (m + 1)) (i : Fin m) :
    (probeRowTree m A seen a i).depth ≤ cellBits m + 1 := by
  refine (depth_bind_le (d := 1) _ _ fun ⟨v, r, c⟩ => ?_).trans
    (Nat.add_le_add_right (depth_readCellTree_le m i a) 1)
  dsimp only
  split_ifs
  · simp
  · exact (depth_bind_le (d := 0) _ _ fun tv => by cases tv <;> simp).trans
      (by simp [depth_readValTree])
  · simp

/-- Every `Sum.inl e` returned by `probeRowTree` lies inside `A`. -/
private theorem probeRowTree_inl_mem {m : ℕ} {A seen : Finset (Fin (m + 1))} {a e : Fin (m + 1)}
    {i : Fin m} {x : BitString (pointerBits m)} (ha : a ∈ A)
    (he : (probeRowTree m A seen a i).eval x = Sum.inl e) : e ∈ A := by
  simp only [probeRowTree, eval_bind, eval_readCellTree] at he
  split_ifs at he with h1 h2
  · simp_all
  · simp only [eval_bind, eval_readValTree] at he
    split_ifs at he <;> simp_all
  · simp at he

/-- Zero-error soundness of `probeRowTree`: whenever `seen` contains only column pointers from
other rows `i' ≠ i` of column `a`, any column `e` eliminated by `probeRowTree` cannot be valid. -/
private theorem probeRowTree_inl_not_valid {m : ℕ} {A seen : Finset (Fin (m + 1))}
    {a e : Fin (m + 1)} {i : Fin m} {x : BitString (pointerBits m)}
    (hseen : ∀ c ∈ seen, ∃ i' : Fin m, i' ≠ i ∧ cellColPtr x i' a = c)
    (he : (probeRowTree m A seen a i).eval x = Sum.inl e) :
    ¬ IsValidCol x e := by
  simp only [probeRowTree, eval_bind, eval_readCellTree] at he
  split_ifs at he with h1 h2
  · simp only [eval_leaf, Sum.inl.injEq] at he
    subst he
    intro hv
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h1
    rcases h1 with (hf | hself) | hmem
    · have := hv.all_true i
      grind
    · exact hv.colPtr_ne i hself
    · obtain ⟨i', hne, hi'⟩ := hseen _ hmem
      exact hne (hv.colPtr_inj hi')
  · simp only [eval_bind, eval_readValTree] at he
    split_ifs at he with htv
    · simp only [eval_leaf, Sum.inl.injEq] at he
      exact fun hv => by have := hv.pointed_false i; grind
    · simp only [eval_leaf, Sum.inl.injEq] at he
      exact fun hv => by have := hv.all_true (cellRowPtr x i a); grind
  · simp at he

/-- Whenever `probeRowTree` returns `Sum.inr c`, we have `c = cellColPtr x i a`, `cellVal = true`,
`c ∉ A`, and `c ∉ seen`. -/
private theorem probeRowTree_inr_spec {m : ℕ} {A seen : Finset (Fin (m + 1))} {a c : Fin (m + 1)}
    {i : Fin m} {x : BitString (pointerBits m)}
    (hc : (probeRowTree m A seen a i).eval x = Sum.inr c) :
    c = cellColPtr x i a ∧ cellVal x i a = true ∧ c ∉ A ∧ c ∉ seen := by
  simp only [probeRowTree, eval_bind, eval_readCellTree] at hc
  split_ifs at hc with h1 h2
  · simp at hc
  · simp only [eval_bind, eval_readValTree] at hc
    split_ifs at hc <;> simp at hc
  · simp only [eval_leaf, Sum.inr.injEq] at hc
    subst hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, not_or] at h1
    grind

/-- If `a` is valid and `cellColPtr x i a ∈ A`, then `probeRowTree m A ∅ a i` eliminates
`cellColPtr x i a` (which is distinct from `a`). -/
private theorem probeRowTree_valid_hit {m : ℕ} {A : Finset (Fin (m + 1))} {a : Fin (m + 1)}
    {i : Fin m} {x : BitString (pointerBits m)} (hv : IsValidCol x a)
    (hmem : cellColPtr x i a ∈ A) :
    (probeRowTree m A ∅ a i).eval x = Sum.inl (cellColPtr x i a) := by
  simp [probeRowTree, eval_readCellTree, eval_readValTree, hv.all_true i, hv.colPtr_ne i,
    hmem, hv.pointed_false i]

/-- If `cellVal x i a = false` or `cellColPtr x i a ∈ A` or `cellColPtr x i a ∈ seen`, then
`probeRowTree` stops immediately with `Sum.inl`. -/
private theorem probeRowTree_isInl_of_stop {m : ℕ} {A seen : Finset (Fin (m + 1))}
    {a : Fin (m + 1)} {i : Fin m} {x : BitString (pointerBits m)}
    (h : cellVal x i a = false ∨ cellColPtr x i a ∈ A ∨ cellColPtr x i a ∈ seen) :
    ∃ e, (probeRowTree m A seen a i).eval x = Sum.inl e := by
  cases hres : (probeRowTree m A seen a i).eval x with
  | inl e => exact ⟨e, rfl⟩
  | inr c =>
    obtain ⟨rfl, hv, hA, hS⟩ := probeRowTree_inr_spec hres
    grind

end CellPrimitives

/-! ### Part A: Bounded-error Monte Carlo algorithm (`R_ε = O(m log³ m)`, `D = Ω̃(R_ε²)`) -/

section MonteCarlo

/-- Number of repetition blocks per round: `⌊log₂ (m + 1)⌋ + 3`. -/
private def mcReps (m : ℕ) : ℕ :=
  Nat.log 2 (m + 1) + 3

/-- Number of independent row samples drawn in a round with `r + 2` active columns. -/
private def mcSamples (m r : ℕ) : ℕ :=
  ((m + r) / (r + 1)) * mcReps m

private theorem mcSamples_mul_ge (m r : ℕ) :
    m * mcReps m ≤ mcSamples m r * (r + 1) := by
  have hq : m ≤ ((m + r) / (r + 1)) * (r + 1) := by
    nlinarith [Nat.div_add_mod (m + r) (r + 1), Nat.mod_lt (m + r) (Nat.succ_pos r)]
  dsimp only [mcSamples]
  nlinarith

/-- Coin-toss space for `r` remaining Monte Carlo elimination rounds on an `m × (m + 1)` grid. -/
private def MCCoins (m : ℕ) : ℕ → Type
  | 0 => Unit
  | r + 1 => (Fin (mcSamples m r) → Fin m) × MCCoins m r

private instance instFintypeMCCoins (m : ℕ) : (r : ℕ) → Fintype (MCCoins m r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r + 1 =>
    letI := instFintypeMCCoins m r
    inferInstanceAs (Fintype ((Fin (mcSamples m r) → Fin m) × MCCoins m r))

private instance instNonemptyMCCoins (m : ℕ) : (r : ℕ) → Nonempty (MCCoins m r)
  | 0 => ⟨()⟩
  | r + 1 =>
    let ⟨tail⟩ := instNonemptyMCCoins m r
    if hm : m = 0 then
      have hs : mcSamples m r = 0 := by
        simp [mcSamples, hm, Nat.div_eq_of_lt (Nat.lt_succ_self r)]
      ⟨(fun t => absurd (by omega : t.val < 0) (Nat.not_lt_zero _), tail)⟩
    else
      haveI : NeZero m := ⟨hm⟩
      ⟨(fun _ => 0, tail)⟩

/-- Probe `s` sampled rows of `a ∈ A` in order; stop at the first elimination, or eliminate `a`
if all `s` probes miss `A`. -/
private def mcProbeSeq (m : ℕ) (A : Finset (Fin (m + 1))) (a : Fin (m + 1)) :
    {s : ℕ} → (Fin s → Fin m) → DecisionTree (Fin (pointerBits m)) (Finset (Fin (m + 1)))
  | 0, _ => .leaf (A.erase a)
  | _ + 1, rows =>
    (probeRowTree m A ∅ a (rows 0)).bind fun res =>
      match res with
      | Sum.inl e => .leaf (A.erase e)
      | Sum.inr _ => mcProbeSeq m A a (fun t => rows t.succ)

private theorem depth_mcProbeSeq_le (m : ℕ) (A : Finset (Fin (m + 1))) (a : Fin (m + 1)) :
    ∀ {s : ℕ} (rows : Fin s → Fin m),
      (mcProbeSeq m A a rows).depth ≤ s * (cellBits m + 1)
  | 0, _ => by simp [mcProbeSeq]
  | s + 1, rows => by
    refine (depth_bind_le (d := s * (cellBits m + 1)) _ _ fun res => ?_).trans ?_
    · cases res with
      | inl _ => exact Nat.zero_le _
      | inr _ => exact depth_mcProbeSeq_le m A a (fun t => rows t.succ)
    · have := depth_probeRowTree_le m A ∅ a (rows 0)
      nlinarith

private theorem card_eval_mcProbeSeq {m : ℕ} {A : Finset (Fin (m + 1))} {a : Fin (m + 1)}
    (ha : a ∈ A) (x : BitString (pointerBits m)) :
    ∀ {s : ℕ} (rows : Fin s → Fin m),
      ((mcProbeSeq m A a rows).eval x).card = A.card - 1
  | 0, _ => by simp [mcProbeSeq, card_erase_of_mem ha]
  | s + 1, rows => by
    simp only [mcProbeSeq, eval_bind]
    cases h : (probeRowTree m A ∅ a (rows 0)).eval x with
    | inl e => simp [card_erase_of_mem (probeRowTree_inl_mem ha h)]
    | inr _ => exact card_eval_mcProbeSeq ha x (fun t => rows t.succ)

/-- If `j*` is valid, `j* ∈ A`, and `a ≠ j*`, then `mcProbeSeq` never eliminates `j*`. -/
private theorem valid_mem_eval_mcProbeSeq_of_ne {m : ℕ} {A : Finset (Fin (m + 1))}
    {a jstar : Fin (m + 1)} {x : BitString (pointerBits m)}
    (hv : IsValidCol x jstar) (hjA : jstar ∈ A) (hne : a ≠ jstar) :
    ∀ {s : ℕ} (rows : Fin s → Fin m), jstar ∈ (mcProbeSeq m A a rows).eval x
  | 0, _ => by simp [mcProbeSeq, Ne.symm hne, hjA]
  | s + 1, rows => by
    simp only [mcProbeSeq, eval_bind]
    cases h : (probeRowTree m A ∅ a (rows 0)).eval x with
    | inl e =>
      have hne_e : jstar ≠ e := fun heq => probeRowTree_inl_not_valid (by simp) (heq ▸ h) hv
      simp [hne_e, hjA]
    | inr _ => exact valid_mem_eval_mcProbeSeq_of_ne hv hjA hne (fun t => rows t.succ)

/-- If `a` is valid and `a ∈ A`, then `a` is eliminated by `mcProbeSeq` only if every sampled row
`rows t` points outside `A.erase a`. -/
private theorem valid_not_mem_eval_mcProbeSeq_imp {m : ℕ} {A : Finset (Fin (m + 1))}
    {a : Fin (m + 1)} {x : BitString (pointerBits m)} (hv : IsValidCol x a) (ha : a ∈ A) :
    ∀ {s : ℕ} (rows : Fin s → Fin m),
      a ∉ (mcProbeSeq m A a rows).eval x →
        ∀ t : Fin s, cellColPtr x (rows t) a ∉ A.erase a
  | 0, _, _, t => t.elim0
  | s + 1, rows, hnot, t => by
    simp only [mcProbeSeq, eval_bind] at hnot
    cases h : (probeRowTree m A ∅ a (rows 0)).eval x with
    | inl e =>
      have hne : e ≠ a := fun heq => probeRowTree_inl_not_valid (by simp) (heq ▸ h) hv
      simp [h, ha, hne.symm] at hnot
    | inr c =>
      rw [h] at hnot
      refine Fin.cases (fun hmem => ?_)
        (valid_not_mem_eval_mcProbeSeq_imp hv ha (fun u => rows u.succ) hnot) t
      have := probeRowTree_valid_hit hv (mem_erase.1 hmem).2
      grind

/-- Run `r` Monte Carlo elimination rounds on active set `A` (`|A| = r + 1`), then deterministically
verify the last surviving column. -/
private def mcRun (m : ℕ) : (r : ℕ) → Finset (Fin (m + 1)) → MCCoins m r →
    DecisionTree (Fin (pointerBits m)) Bool
  | 0, A, _ =>
    if hA : A.Nonempty then verifyColTree m (A.min' hA) else .leaf false
  | r + 1, A, (rows, tail) =>
    if hA : A.Nonempty then
      (mcProbeSeq m A (A.min' hA) rows).bind fun A' => mcRun m r A' tail
    else
      .leaf false

/-- The deterministic tree of `mcPointerAlg` for fixed coin tosses `coins : MCCoins m m`. -/
private def mcTree (m : ℕ) (coins : MCCoins m m) : DecisionTree (Fin (pointerBits m)) Bool :=
  mcRun m m Finset.univ coins

private theorem depth_mcRun_le (m : ℕ) :
    ∀ (r : ℕ) (A : Finset (Fin (m + 1))) (coins : MCCoins m r),
      (mcRun m r A coins).depth ≤
        (m + ∑ k ∈ Finset.range r, mcSamples m k) * (cellBits m + 1)
  | 0, A, _ => by
    simp only [mcRun, range_zero, sum_empty, add_zero]
    split_ifs
    · exact depth_verifyColTree_le m _
    · simp
  | r + 1, A, (rows, tail) => by
    simp only [mcRun]
    split_ifs with hA
    · refine (depth_bind_le _ _ fun A' => depth_mcRun_le m r A' tail).trans ?_
      have := depth_mcProbeSeq_le m A (A.min' hA) rows
      rw [Finset.sum_range_succ]
      nlinarith
    · simp

/-- `mcRun` has zero false positives: on any `0`-input, it always outputs `false`. -/
private theorem eval_mcRun_eq_false {m : ℕ} {x : BitString (pointerBits m)}
    (hx : pointerFn m x = false) :
    ∀ (r : ℕ) (A : Finset (Fin (m + 1))) (coins : MCCoins m r),
      (mcRun m r A coins).eval x = false
  | 0, A, _ => by
    simp only [mcRun]
    split_ifs with hA
    · rw [eval_verifyColTree, decide_eq_false_iff_not]
      exact (pointerFn_eq_false_iff x).1 hx _
    · rfl
  | r + 1, A, (_, tail) => by
    simp only [mcRun]
    split_ifs
    · simp only [eval_bind]
      exact eval_mcRun_eq_false hx r _ tail
    · rfl

/-- Single-round fraction of bad row samples when `a` is valid and `|A| = r + 2`. -/
private theorem card_bad_mcRows_le {m r : ℕ} {A : Finset (Fin (m + 1))}
    {a : Fin (m + 1)} {x : BitString (pointerBits m)}
    (hv : IsValidCol x a) (ha : a ∈ A) (hcard : A.card = r + 2) :
    (dens (Finset.univ.filter fun rows : Fin (mcSamples m r) → Fin m =>
        a ∉ (mcProbeSeq m A a rows).eval x) : ℝ) ≤
      (1 / 2 : ℝ) ^ mcReps m := by
  let miss : Finset (Fin m) := Finset.univ.filter fun i => cellColPtr x i a ∉ A.erase a
  have hmiss_img : miss.image (fun i => cellColPtr x i a) = Finset.univ \ A := by
    ext c
    simp only [miss, mem_image, mem_filter, mem_univ, true_and, mem_sdiff, mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩ hcA
      exact hi ⟨hv.colPtr_ne i, hcA⟩
    · intro hcA
      have hne : c ≠ a := fun h => hcA (h ▸ ha)
      obtain ⟨i, -, rfl⟩ := mem_image.1
        (hv.image_cellColPtr_eq_erase ▸ mem_erase.2 ⟨hne, mem_univ _⟩)
      exact ⟨i, fun h => hcA h.2, rfl⟩
  have hmiss_card : miss.card = m - (r + 1) := by
    rw [← Finset.card_image_of_injective _ hv.colPtr_inj, hmiss_img, card_sdiff,
      inter_univ, card_univ, Fintype.card_fin, hcard]
    omega
  have hrm : r + 1 ≤ m := by
    have : A.card ≤ m + 1 := (card_le_univ A).trans_eq (Fintype.card_fin (m + 1))
    omega
  have hcard_le : (Finset.univ.filter fun rows : Fin (mcSamples m r) → Fin m =>
        a ∉ (mcProbeSeq m A a rows).eval x).card ≤ miss.card ^ mcSamples m r :=
    (card_le_card (t := Fintype.piFinset fun _ : Fin (mcSamples m r) => miss) fun rows hrows =>
      Fintype.mem_piFinset.2 fun t => mem_filter.2 ⟨mem_univ _,
        valid_not_mem_eval_mcProbeSeq_imp hv ha rows (mem_filter.1 hrows).2 t⟩).trans_eq
      (by simp [Fintype.card_piFinset])
  have hm_pos : (0 : ℝ) < m := by cast_linarith
  have hfrac : (miss.card : ℝ) / (m : ℝ) = 1 - (r + 1 : ℝ) / (m : ℝ) := by
    rw [hmiss_card, Nat.cast_sub hrm]
    push_cast
    field_simp
  have hmul_ge : (mcReps m : ℝ) ≤ (mcSamples m r : ℝ) * ((r + 1 : ℝ) / (m : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hm_pos]
    exact_mod_cast (Nat.mul_comm (mcReps m) m ▸ mcSamples_mul_ge m r)
  rw [nnratCast_dens, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  calc ((Finset.univ.filter fun rows : Fin (mcSamples m r) → Fin m =>
          a ∉ (mcProbeSeq m A a rows).eval x).card : ℝ) / (m : ℝ) ^ mcSamples m r
      ≤ (1 - (r + 1 : ℝ) / (m : ℝ)) ^ mcSamples m r := by
        rw [← hfrac, div_pow]
        gcongr
        exact_mod_cast hcard_le
    _ ≤ Real.exp (-((r + 1 : ℝ) / (m : ℝ))) ^ mcSamples m r :=
        pow_le_pow_left₀ (sub_nonneg.2 ((div_le_one hm_pos).2 (by exact_mod_cast hrm)))
          (by linarith [Real.add_one_le_exp (-((r + 1 : ℝ) / (m : ℝ)))]) _
    _ = Real.exp (-((mcSamples m r : ℝ) * ((r + 1 : ℝ) / (m : ℝ)))) := by
        rw [← Real.exp_natCast_mul]
        ring_nf
    _ ≤ Real.exp (-(mcReps m : ℝ)) := by gcongr
    _ = (Real.exp 1)⁻¹ ^ mcReps m := by
        rw [Real.exp_neg, ← mul_one (mcReps m : ℝ), Real.exp_natCast_mul, inv_pow]
    _ ≤ (1 / 2 : ℝ) ^ mcReps m := by
        rw [one_div]
        gcongr
        linarith [Real.exp_one_gt_d9]

/-- Union bound over `r` Monte Carlo rounds: if `j*` is valid and `j* ∈ A` with `|A| = r + 1`,
then `mcRun m r A coins` errs with probability at most `r * (1 / 2) ^ mcReps m`. -/
private theorem error_mcRun_le {m : ℕ} {x : BitString (pointerBits m)}
    {jstar : Fin (m + 1)} (hv : IsValidCol x jstar) :
    ∀ (r : ℕ) (A : Finset (Fin (m + 1))), jstar ∈ A → A.card = r + 1 →
      𝔼 (coins : MCCoins m r), (if (mcRun m r A coins).eval x = true then (0 : ℝ) else 1) ≤
        (r : ℝ) * (1 / 2 : ℝ) ^ mcReps m
  | 0, A, hjA, hcard => by
    have hA : A.Nonempty := ⟨jstar, hjA⟩
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcard
    have heq : A.min' hA = jstar :=
      (mem_singleton.1 (hc ▸ min'_mem A hA)).trans (mem_singleton.1 (hc ▸ hjA)).symm
    simp [mcRun, hA, heq, eval_verifyColTree, hv]
  | r + 1, A, hjA, hcard => by
    have hA : A.Nonempty := ⟨jstar, hjA⟩
    have : NeZero m := ⟨by
      have : A.card ≤ m + 1 := (card_le_univ A).trans_eq (Fintype.card_fin (m + 1))
      omega⟩
    let A' : (Fin (mcSamples m r) → Fin m) → Finset (Fin (m + 1)) := fun rows =>
      (mcProbeSeq m A (A.min' hA) rows).eval x
    let err : Finset (Fin (m + 1)) → ℝ := fun S =>
      𝔼 (tail : MCCoins m r), (if (mcRun m r S tail).eval x = true then (0 : ℝ) else 1)
    have hstep (rows : Fin (mcSamples m r) → Fin m) :
        err (A' rows) ≤ (if jstar ∉ A' rows then (1 : ℝ) else 0) +
          (r : ℝ) * (1 / 2 : ℝ) ^ mcReps m := by
      by_cases hmem : jstar ∈ A' rows
      · simp only [hmem, not_true_eq_false, ↓reduceIte, zero_add]
        exact error_mcRun_le hv r (A' rows) hmem
          (by rw [card_eval_mcProbeSeq (min'_mem A hA) x rows, hcard]; omega)
      · simp only [hmem, not_false_eq_true, ↓reduceIte]
        have hle1 : err (A' rows) ≤ 1 :=
          (Finset.expect_le_expect fun _ _ => by split_ifs <;> norm_num).trans_eq
            (Fintype.expect_const _)
        linarith [show (0 : ℝ) ≤ (r : ℝ) * (1 / 2 : ℝ) ^ mcReps m by positivity]
    have hbad : (𝔼 (rows : Fin (mcSamples m r) → Fin m),
          if jstar ∉ A' rows then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ mcReps m := by
      by_cases hmin : A.min' hA = jstar
      · simpa only [Fintype.expect_boole, A', hmin] using card_bad_mcRows_le hv hjA hcard
      · simp only [A', valid_mem_eval_mcProbeSeq_of_ne hv hjA hmin, not_true_eq_false, ↓reduceIte,
          Fintype.expect_const]
        positivity
    calc _ = 𝔼 rows, err (A' rows) := by
          change 𝔼 (coins : (Fin (mcSamples m r) → Fin m) × MCCoins m r), _ = _
          rw [Fintype.expect_prod_type]
          simp only [mcRun, hA, ↓reduceDIte, eval_bind, err, A']
      _ ≤ 𝔼 rows, ((if jstar ∉ A' rows then (1 : ℝ) else 0) +
            (r : ℝ) * (1 / 2 : ℝ) ^ mcReps m) := Finset.expect_le_expect fun rows _ => hstep rows
      _ = (𝔼 rows, if jstar ∉ A' rows then (1 : ℝ) else 0) +
            (r : ℝ) * (1 / 2 : ℝ) ^ mcReps m := by rw [expect_add_distrib, Fintype.expect_const]
      _ ≤ ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ mcReps m := by cast_linarith

/-- The one-sided bounded-error Monte Carlo randomized decision tree for `pointerFn m`. -/
noncomputable def mcPointerAlg (m : ℕ) :
    RandomizedDecisionTree (Fin (pointerBits m)) Bool :=
  uniformMixture (mcTree m)

/-- **One-sided error (zero false positives):** on every `0`-input of `pointerFn m`,
`mcPointerAlg m` errs with probability `0`. -/
theorem mcPointerAlg_errorProb_eq_zero_of_false (m : ℕ)
    {x : BitString (pointerBits m)} (hx : pointerFn m x = false) :
    (mcPointerAlg m).errorProb (pointerFn m) x = 0 := by
  simp [mcPointerAlg, errorProb_uniformMixture, hx, mcTree, eval_mcRun_eq_false hx]

/-- `mcPointerAlg m` computes `pointerFn m` with one-sided error at most `1 / 4` (and zero false
positives by `mcPointerAlg_errorProb_eq_zero_of_false`). -/
theorem mcPointerAlg_computes (m : ℕ) :
    (mcPointerAlg m).Computes (1 / 4 : ℝ) (pointerFn m) := by
  intro x
  cases hx : pointerFn m x with
  | false =>
    rw [mcPointerAlg_errorProb_eq_zero_of_false m hx]
    norm_num
  | true =>
    unfold mcPointerAlg
    rw [errorProb_uniformMixture, hx]
    obtain ⟨jstar, hv⟩ := (pointerFn_eq_true_iff x).1 hx
    have hrew : ((Finset.univ.filter fun c : MCCoins m m => (mcTree m c).eval x ≠ true).card : ℝ) /
        (Fintype.card (MCCoins m m) : ℝ) =
        𝔼 (c : MCCoins m m), (if (mcTree m c).eval x = true then (0 : ℝ) else 1) := by
      rw [← nnratCast_dens, ← Fintype.expect_boole]
      exact Finset.expect_congr rfl fun c _ => by
        by_cases h : (mcTree m c).eval x = true <;> simp [h]
    have hpow_ge : (m + 1 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m + 1)
    have h2reps : (4 : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ mcReps m := by
      have : (2 : ℝ) ^ mcReps m = 4 * (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) := by
        rw [mcReps, show Nat.log 2 (m + 1) + 3 = (Nat.log 2 (m + 1) + 1) + 2 by omega, pow_add]
        ring
      linarith
    rw [hrew]
    calc _ ≤ (m : ℝ) * (1 / 2 : ℝ) ^ mcReps m :=
          error_mcRun_le hv m Finset.univ (mem_univ jstar) (by simp)
      _ ≤ 1 / 4 := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith

/-- Explicit `O(m log³ m)` worst-case depth upper bound on `mcPointerAlg m`. -/
theorem depth_mcPointerAlg_le (m : ℕ) :
    ((mcPointerAlg m).depth : ℝ) ≤
      ((m : ℝ) * (2 + Real.log (m : ℝ)) * ((Nat.log 2 (m + 1) + 3 : ℕ) : ℝ) + (m : ℝ)) *
        ((cellBits m + 1 : ℕ) : ℝ) := by
  have hdepth : (mcPointerAlg m).depth ≤
      (m + ∑ k ∈ Finset.range m, mcSamples m k) * (cellBits m + 1) := by
    rw [RandomizedDecisionTree.depth_le_iff]
    rintro t ht
    obtain ⟨c, rfl⟩ := exists_eq_of_mem_support_uniformMixture ht
    exact depth_mcRun_le m m Finset.univ c
  have hsum_samples : (∑ k ∈ Finset.range m, (mcSamples m k : ℝ)) ≤
      (m : ℝ) * (2 + Real.log (m : ℝ)) * (mcReps m : ℝ) := by
    have hharm : ∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log (m : ℝ) := by
      simpa only [cast_harmonic (K := ℝ), one_div] using harmonic_le_one_add_log m
    calc (∑ k ∈ Finset.range m, (mcSamples m k : ℝ))
        ≤ ∑ k ∈ Finset.range m, ((m : ℝ) / ((k : ℝ) + 1) + 1) * (mcReps m : ℝ) := by
          gcongr with k _
          unfold mcSamples
          rw [Nat.cast_mul]
          gcongr
          refine (Nat.cast_div_le (α := ℝ)).trans ?_
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          push_cast
          rw [div_le_iff₀ hkpos]
          field_simp
          linarith
      _ = ((m : ℝ) * (∑ k ∈ Finset.range m, (1 : ℝ) / ((k : ℝ) + 1)) + (m : ℝ)) *
            (mcReps m : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul,
            mul_one, Finset.mul_sum]
          congr 2
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ((m : ℝ) * (1 + Real.log (m : ℝ)) + (m : ℝ)) * (mcReps m : ℝ) := by gcongr
      _ = (m : ℝ) * (2 + Real.log (m : ℝ)) * (mcReps m : ℝ) := by ring
  refine (by exact_mod_cast hdepth : ((mcPointerAlg m).depth : ℝ) ≤
      ((m : ℝ) + ∑ k ∈ Finset.range m, (mcSamples m k : ℝ)) * ((cellBits m + 1 : ℕ) : ℝ)).trans
    (mul_le_mul_of_nonneg_right (by unfold mcReps at hsum_samples; linarith) (Nat.cast_nonneg _))

/-- **Near-linear bounded-error randomized query upper bound** on `pointerFn m`: for every error
budget `ε ≥ 1 / 4`,
`R_ε(pointerFn m) ≤ (m * (2 + Real.log m) * (Nat.log 2 (m + 1) + 3) + m) * (cellBits m + 1)`. -/
theorem randomizedComplexity_pointerFn_le {ε : ℝ≥0} (hε : (1 / 4 : ℝ≥0) ≤ ε) (m : ℕ) :
    (randomizedComplexity ε (pointerFn m) : ℝ) ≤
      ((m : ℝ) * (2 + Real.log (m : ℝ)) * ((Nat.log 2 (m + 1) + 3 : ℕ) : ℝ) + (m : ℝ)) *
        ((cellBits m + 1 : ℕ) : ℝ) := by
  have hcomp : (mcPointerAlg m).Computes ε (pointerFn m) :=
    (mcPointerAlg_computes m).mono (by exact_mod_cast hε)
  exact (Nat.cast_le.2 (randomizedComplexity_le_depth hcomp)).trans (depth_mcPointerAlg_le m)

end MonteCarlo

/-! ### Part B: Zero-error Las Vegas algorithm (`R₀ = O(m^{3/2} log m) = Õ(D^{3/4})`) -/

section LasVegasCombinatorics

/-- Probability that `π.symm` maps every element of `S : Finset (Fin m)` into `< t`:
`(t.descFactorial S.card : ℝ) / (m.descFactorial S.card : ℝ)`. -/
private theorem expect_perm_subset_lt {m t : ℕ} (ht : t ≤ m) (S : Finset (Fin m)) :
    𝔼 (π : Equiv.Perm (Fin m)), (if ∀ i ∈ S, (π.symm i).val < t then (1 : ℝ) else 0) =
      (t.descFactorial S.card : ℝ) / (m.descFactorial S.card : ℝ) := by
  let B : Finset (Fin m) := (Finset.univ : Finset (Fin t)).map (Fin.castLEEmb ht)
  have hmemB (x : Fin m) : x ∈ B ↔ x.val < t := by
    simp only [B, mem_map, mem_univ, true_and, Fin.castLEEmb_apply]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ j.isLt, fun h => ⟨⟨x.val, h⟩, Fin.ext rfl⟩⟩
  have hcard : #{π : Equiv.Perm (Fin m) | ∀ i ∈ S, (π.symm i).val < t} =
      t.descFactorial S.card * (m - S.card)! := by
    have heq : #{π : Equiv.Perm (Fin m) | ∀ i ∈ S, (π.symm i).val < t} =
        #{σ : Equiv.Perm (Fin m) | ∀ i ∈ S, σ i ∈ B} :=
      Finset.card_equiv (Equiv.symmEquiv (Fin m) (Fin m)) fun π => by
        simp only [mem_filter, mem_univ, true_and, hmemB]; rfl
    have h1 := Equiv.Perm.card_filter_forall_mem_eq S B
    simp only [B, card_map, card_univ, Fintype.card_fin] at h1
    rw [heq]
    convert h1
  have hS_le : S.card ≤ m := (card_le_univ S).trans_eq (Fintype.card_fin m)
  rw [Fintype.expect_boole, nnratCast_dens, hcard, Fintype.card_perm, Fintype.card_fin,
    ← Nat.factorial_mul_descFactorial hS_le, mul_comm (m - S.card)!]
  push_cast
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))

/-- First-hit symmetry in a uniformly random permutation: for `g ∉ B`, the probability that `g`
appears before every element of `B` is `1 / (B.card + 1)`. -/
private theorem expect_perm_before_set {m : ℕ} {B : Finset (Fin m)} {g : Fin m} (hg : g ∉ B) :
    𝔼 (π : Equiv.Perm (Fin m)), (if ∀ b ∈ B, π.symm g < π.symm b then (1 : ℝ) else 0) =
      1 / ((B.card : ℝ) + 1) := by
  have hcard : #{π : Equiv.Perm (Fin m) | ∀ b ∈ B, π.symm g < π.symm b} * (B.card + 1) = m ! := by
    have heq : #{π : Equiv.Perm (Fin m) | ∀ b ∈ B, π.symm g < π.symm b} =
        #{σ : Equiv.Perm (Fin m) | ∀ w ∈ insert g B, w ≠ g → σ g < σ w} :=
      Finset.card_equiv (Equiv.symmEquiv (Fin m) (Fin m)) fun π => by
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        exact ⟨fun h w hw hne => h w (hw.resolve_left hne),
          fun h b hb => h b (Or.inr hb) (fun heq => hg (heq ▸ hb))⟩
    have h1 := Cslib.Probability.card_filter_perm_least_mul_card (mem_insert_self g B)
    rw [card_insert_of_notMem hg, Fintype.card_fin] at h1
    rw [heq]
    convert h1
  rw [Fintype.expect_boole, nnratCast_dens, Fintype.card_perm, Fintype.card_fin,
    div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast hcard.trans (one_mul _).symm

/-- Extract at least `(G.card - Y.card) / 2` pairwise disjoint colliding pairs from any map
`f : Fin m → α` sending `G` into `Y`. -/
private theorem exists_disjoint_colliding_pairs {m : ℕ} {α : Type*}
    (G : Finset (Fin m)) (Y : Finset α) (f : Fin m → α) (hf : ∀ g ∈ G, f g ∈ Y) :
    ∃ (M : ℕ) (p : Fin M → Fin 2 → Fin m),
      G.card ≤ 2 * M + Y.card ∧
      Function.Injective (fun idx : Fin M × Fin 2 => p idx.1 idx.2) ∧
      (∀ r : Fin M, p r 0 ∈ G ∧ p r 1 ∈ G ∧ f (p r 0) = f (p r 1)) := by
  classical
  suffices ∀ (n : ℕ) (G : Finset (Fin m)), G.card ≤ n → (∀ g ∈ G, f g ∈ Y) →
      ∃ (M : ℕ) (p : Fin M → Fin 2 → Fin m),
        G.card ≤ 2 * M + Y.card ∧
        Function.Injective (fun idx : Fin M × Fin 2 => p idx.1 idx.2) ∧
        (∀ r : Fin M, p r 0 ∈ G ∧ p r 1 ∈ G ∧ f (p r 0) = f (p r 1)) from
    this G.card G le_rfl hf
  intro n
  induction n with
  | zero =>
    intro G hlen _
    exact ⟨0, Fin.elim0, by omega, fun idx => idx.1.elim0, fun r => r.elim0⟩
  | succ n ih =>
    intro G hlen hfG
    by_cases hle : G.card ≤ Y.card
    · exact ⟨0, Fin.elim0, by omega, fun idx => idx.1.elim0, fun r => r.elim0⟩
    · obtain ⟨a, ha, b, hb, hab, hfab⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by omega : Y.card < G.card) hfG
      let G' : Finset (Fin m) := (G.erase a).erase b
      have hG'card : G'.card + 2 = G.card := by
        have hb' : b ∈ G.erase a := mem_erase.2 ⟨hab.symm, hb⟩
        dsimp only [G']
        finset_card
      have hG'sub : ∀ g ∈ G', g ∈ G := fun g hg => (mem_erase.1 (mem_erase.1 hg).2).2
      obtain ⟨M, p, hM, hinj, hspec⟩ := ih G' (by omega) (fun g hg => hfG g (hG'sub g hg))
      let head : Fin 2 → Fin m := fun k => if k = 0 then a else b
      have hhead_ne (k₁ k₂ : Fin 2) (r' : Fin M) : head k₁ ≠ p r' k₂ := fun heq => by
        have hmem : p r' k₂ ∈ G' := by
          fin_cases k₂
          · exact (hspec r').1
          · exact (hspec r').2.1
        fin_cases k₁
        · exact (mem_erase.1 (mem_erase.1 (heq ▸ hmem)).2).1 rfl
        · exact (mem_erase.1 (heq ▸ hmem)).1 rfl
      refine ⟨M + 1, Fin.cons head p, by omega, ?_, ?_⟩
      · rintro ⟨r₁, k₁⟩ ⟨r₂, k₂⟩
        refine Fin.cases ?_ (fun r₁' => ?_) r₁ <;> refine Fin.cases ?_ (fun r₂' => ?_) r₂
        · intro heq
          simp only [Fin.cons_zero, head] at heq
          fin_cases k₁ <;> fin_cases k₂ <;> grind
        · exact fun heq => absurd heq (hhead_ne k₁ k₂ r₂')
        · exact fun heq => absurd heq.symm (hhead_ne k₂ k₁ r₁')
        · intro heq
          obtain ⟨hr, hk⟩ := Prod.mk.inj (hinj (a₁ := (r₁', k₁)) (a₂ := (r₂', k₂)) heq)
          exact Prod.ext (congrArg Fin.succ hr) hk
      · exact Fin.cases ⟨ha, hb, hfab⟩ fun r' =>
          ⟨hG'sub _ (hspec r').1, hG'sub _ (hspec r').2.1, (hspec r').2.2⟩

/-- Negative-correlation falling-factorial inequality: `t^{\underline 4} (m^{\underline 2})^2 ≤
(t^{\underline 2})^2 m^{\underline 4}` for `2 ≤ t ≤ m`. -/
private theorem descFactorial_four_mul_sq_le {t m : ℕ} (ht2 : 2 ≤ t) (htm : t ≤ m) :
    t.descFactorial 4 * m.descFactorial 2 ^ 2 ≤ t.descFactorial 2 ^ 2 * m.descFactorial 4 := by
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one]
  have h1 : (t - 2) * m ≤ t * (m - 2) := by
    nlinarith [Nat.sub_add_cancel ht2, Nat.sub_add_cancel (by omega : 2 ≤ m)]
  have h2 : (t - 3) * (m - 1) ≤ (t - 1) * (m - 3) := by
    by_cases ht3 : 3 ≤ t
    · nlinarith [Nat.sub_add_cancel ht3, Nat.sub_add_cancel (by omega : 3 ≤ m),
        Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.sub_add_cancel (by omega : 1 ≤ m)]
    · rw [Nat.sub_eq_zero_of_le (by omega), zero_mul]
      exact Nat.zero_le _
  have : (t - 1) * t * ((m - 1) * m) * ((t - 2) * m * ((t - 3) * (m - 1))) ≤
      (t - 1) * t * ((m - 1) * m) * (t * (m - 2) * ((t - 1) * (m - 3))) := by gcongr
  convert this using 1 <;> ring

/-- **Chebyshev tail bound for hitting a disjoint pair in a uniform permutation**: given `M ≥ 1`
pairwise disjoint pairs in `Fin m` (`m ≥ 2`), the probability that no pair has both elements among
the first `t` positions (`2 ≤ t ≤ m`) is at most `(m² / M) * (1 / (t - 1) - 1 / t)`. -/
private theorem prob_birthday_miss_le {m M t : ℕ} (hm : 2 ≤ m) (hM : 0 < M)
    (ht2 : 2 ≤ t) (htm : t ≤ m)
    (p : Fin M → Fin 2 → Fin m)
    (hp : Function.Injective (fun idx : Fin M × Fin 2 => p idx.1 idx.2))
    (steps : Equiv.Perm (Fin m) → ℕ)
    (hsteps_hit : ∀ (π : Equiv.Perm (Fin m)) (t : ℕ),
      (∃ r : Fin M, (π.symm (p r 0)).val < t ∧ (π.symm (p r 1)).val < t) →
        steps π ≤ t) :
    𝔼 (π : Equiv.Perm (Fin m)), (if t < steps π then (1 : ℝ) else 0) ≤
      ((m : ℝ) ^ 2 / (M : ℝ)) * (1 / ((t : ℝ) - 1) - 1 / (t : ℝ)) := by
  let ind : Fin M → Equiv.Perm (Fin m) → ℝ := fun r π =>
    if (π.symm (p r 0)).val < t ∧ (π.symm (p r 1)).val < t then 1 else 0
  let X : Equiv.Perm (Fin m) → ℝ := fun π => ∑ r : Fin M, ind r π
  let q : ℝ := (t.descFactorial 2 : ℝ) / (m.descFactorial 2 : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.2 (Nat.descFactorial_pos.2 ht2))
    (Nat.cast_pos.2 (Nat.descFactorial_pos.2 hm))
  have hp_ne {r₁ r₂ : Fin M} {b₁ b₂ : Fin 2} (h : (r₁, b₁) ≠ (r₂, b₂)) :
      p r₁ b₁ ≠ p r₂ b₂ := fun heq => h (hp heq)
  have hind_exp (r : Fin M) : 𝔼 π, ind r π = q := by
    have h2 : ({p r 0, p r 1} : Finset (Fin m)).card = 2 := card_pair (hp_ne (by simp))
    simpa only [ind, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, h2] using
      expect_perm_subset_lt htm {p r 0, p r 1}
  have hcross (r₁ r₂ : Fin M) (hne : r₁ ≠ r₂) : 𝔼 π, ind r₁ π * ind r₂ π ≤ q ^ 2 := by
    let S : Finset (Fin m) := {p r₁ 0, p r₁ 1, p r₂ 0, p r₂ 1}
    have hS4 : S.card = 4 := by
      rw [card_insert_of_notMem (by simp [hp_ne, hne]),
        card_insert_of_notMem (by simp [hp_ne, hne]), card_pair (hp_ne (by simp))]
    have hm4 : 4 ≤ m := hS4 ▸ (card_le_univ S).trans_eq (Fintype.card_fin m)
    have hrew (π : Equiv.Perm (Fin m)) : ind r₁ π * ind r₂ π =
        if ∀ i ∈ S, (π.symm i).val < t then (1 : ℝ) else 0 := by
      simp only [ind, S, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      split_ifs <;> simp_all
    simp_rw [hrew]
    rw [expect_perm_subset_lt htm S, hS4, div_pow,
      div_le_div_iff₀ (Nat.cast_pos.2 (Nat.descFactorial_pos.2 hm4))
        (pow_pos (Nat.cast_pos.2 (Nat.descFactorial_pos.2 hm)) 2)]
    exact_mod_cast descFactorial_four_mul_sq_le ht2 htm
  have hEX : 𝔼 π, X π = (M : ℝ) * q := by simp [X, Finset.expect_sum_comm, hind_exp]
  have hEX2 : 𝔼 π, (X π) ^ 2 ≤ (M : ℝ) * q + ((M : ℝ) * q) ^ 2 := by
    have hexp (π : Equiv.Perm (Fin m)) : (X π) ^ 2 = ∑ r₁, ∑ r₂, ind r₁ π * ind r₂ π := by
      simp only [X, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hexp, Finset.expect_sum_comm]
    calc ∑ r₁ : Fin M, ∑ r₂ : Fin M, 𝔼 π, ind r₁ π * ind r₂ π
        ≤ ∑ _r₁ : Fin M, (q + ((M : ℝ) - 1) * q ^ 2) := by
          gcongr with r₁ _
          rw [← Finset.add_sum_erase _ _ (mem_univ r₁)]
          have hdiag : 𝔼 π, ind r₁ π * ind r₁ π = q := by
            rw [← hind_exp r₁]
            refine Finset.expect_congr rfl fun π _ => ?_
            dsimp only [ind]
            split_ifs <;> ring
          have hoff : ∑ r₂ ∈ Finset.univ.erase r₁, 𝔼 π, ind r₁ π * ind r₂ π ≤
              ((M : ℝ) - 1) * q ^ 2 :=
            (Finset.sum_le_sum fun r₂ hr₂ => hcross r₁ r₂ (mem_erase.1 hr₂).1.symm).trans_eq
              (by simp [card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ M)])
          linarith
      _ ≤ (M : ℝ) * q + ((M : ℝ) * q) ^ 2 := by
          simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          nlinarith [sq_nonneg q]
  have hcheb : 𝔼 π, (if t < steps π then (1 : ℝ) else 0) ≤ 1 / ((M : ℝ) * q) := by
    classical
    let E : Finset (Equiv.Perm (Fin m)) :=
      Finset.univ.filter fun π => (M : ℝ) * q ≤ |X π - 𝔼 σ, X σ|
    have hsub : (Finset.univ.filter fun π : Equiv.Perm (Fin m) => t < steps π) ⊆ E := fun π hπ => by
      have hX0 : X π = 0 := Finset.sum_eq_zero fun r _ => by
        simp only [ind]
        exact ite_eq_right_iff.2 fun h =>
          absurd (hsteps_hit π t ⟨r, h⟩) (not_le_of_gt (mem_filter.1 hπ).2)
      simp only [E, mem_filter, mem_univ, true_and, hX0, hEX, zero_sub, abs_neg,
        abs_of_pos (mul_pos hM_pos hq_pos), le_rfl]
    calc 𝔼 π, (if t < steps π then (1 : ℝ) else 0)
        = (dens (Finset.univ.filter fun π : Equiv.Perm (Fin m) => t < steps π) : ℝ) :=
            Fintype.expect_boole _
      _ ≤ (dens E : ℝ) := by exact_mod_cast dens_le_dens hsub
      _ ≤ (𝔼 π, (X π - 𝔼 σ, X σ) ^ 2) / ((M : ℝ) * q) ^ 2 :=
          Fintype.dens_le_abs_le_expect_sq_div_sq _ (mul_pos hM_pos hq_pos)
      _ = (𝔼 π, X π ^ 2 - ((M : ℝ) * q) ^ 2) / ((M : ℝ) * q) ^ 2 := by
          rw [Fintype.expect_sub_expect_sq, hEX]
      _ ≤ ((M : ℝ) * q) / ((M : ℝ) * q) ^ 2 := by
          gcongr
          linarith
      _ = 1 / ((M : ℝ) * q) := by field_simp
  refine hcheb.trans ?_
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by cast_linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by cast_linarith
  simp only [q, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one,
    Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  field_simp [show (t : ℝ) ≠ 0 by positivity, show (m : ℝ) ≠ 0 by positivity,
    ht1_pos.ne', hm1_pos.ne', hM_pos.ne']
  nlinarith

/-- **Telescoping second-moment birthday bound**: given `M ≥ 1` pairwise disjoint pairs in `Fin m`
(`m ≥ 2`), the expected waiting time in a uniformly random permutation `π : Equiv.Perm (Fin m)`
to observe both elements of some pair is at most `2 * m / √M + 3`. -/
private theorem expect_birthday_hit_le {m M : ℕ} (hm : 2 ≤ m) (hM : 0 < M)
    (p : Fin M → Fin 2 → Fin m)
    (hp : Function.Injective (fun idx : Fin M × Fin 2 => p idx.1 idx.2))
    (steps : Equiv.Perm (Fin m) → ℕ)
    (hsteps_le : ∀ π, steps π ≤ m)
    (hsteps_hit : ∀ (π : Equiv.Perm (Fin m)) (t : ℕ),
      (∃ r : Fin M, (π.symm (p r 0)).val < t ∧ (π.symm (p r 1)).val < t) →
        steps π ≤ t) :
    𝔼 (π : Equiv.Perm (Fin m)), (steps π : ℝ) ≤
      2 * (m : ℝ) / Real.sqrt (M : ℝ) + 3 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  let tail : ℕ → ℝ := fun t => 𝔼 π, (if t < steps π then (1 : ℝ) else 0)
  have htail_sum (π : Equiv.Perm (Fin m)) :
      (steps π : ℝ) = ∑ t ∈ Finset.range m, if t < steps π then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    have hfilt : (Finset.range m).filter (fun t => t < steps π) = Finset.range (steps π) := by
      ext t
      simp only [mem_filter, mem_range]
      exact ⟨And.right, fun h => ⟨lt_of_lt_of_le h (hsteps_le π), h⟩⟩
    rw [hfilt, card_range]
  simp_rw [htail_sum]
  rw [Finset.expect_sum_comm]
  let T : ℕ := max 2 (Nat.ceil ((m : ℝ) / Real.sqrt (M : ℝ)) + 1)
  have hT_ge2 : 2 ≤ T := le_max_left _ _
  have hT_le : (T : ℝ) ≤ (m : ℝ) / Real.sqrt (M : ℝ) + 3 := by
    have hceil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (m : ℝ) / Real.sqrt (M : ℝ))
    have : (0 : ℝ) ≤ (m : ℝ) / Real.sqrt (M : ℝ) := by positivity
    simpa only [T, Nat.cast_max, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      max_le (by linarith : (2 : ℝ) ≤ _) (by linarith)
  have hsum_range (N : ℕ) : ∑ t ∈ Finset.range N, tail t ≤ (N : ℝ) :=
    (Finset.sum_le_sum fun _ _ =>
      (Finset.expect_le_expect (g := fun _ => (1 : ℝ)) fun _ _ => by
        split_ifs <;> norm_num).trans_eq (Fintype.expect_const _)).trans_eq (by simp)
  change ∑ t ∈ Finset.range m, tail t ≤ _
  by_cases hTm : m ≤ T
  · have h1 := hsum_range m
    have : (0 : ℝ) ≤ (m : ℝ) / Real.sqrt (M : ℝ) := by positivity
    cast_linarith [hTm,
      show 2 * (m : ℝ) / Real.sqrt (M : ℝ) = 2 * ((m : ℝ) / Real.sqrt (M : ℝ)) by ring]
  · push Not at hTm
    rw [← Finset.sum_range_add_sum_Ico tail hTm.le]
    have hhead := hsum_range T
    have htele : ∑ t ∈ Finset.Ico T m, (1 / ((t : ℝ) - 1) - 1 / (t : ℝ)) =
        1 / ((T : ℝ) - 1) - 1 / ((m : ℝ) - 1) := by
      have hsub := Finset.sum_Ico_sub (fun i : ℕ => -(1 / ((i : ℝ) - 1))) hTm.le
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sub_neg_eq_add,
        neg_add_eq_sub] at hsub
      exact hsub
    have htail_Ico : ∑ t ∈ Finset.Ico T m, tail t ≤
        ((m : ℝ) ^ 2 / (M : ℝ)) * (1 / ((T : ℝ) - 1)) := by
      calc _ ≤ ∑ t ∈ Finset.Ico T m,
            ((m : ℝ) ^ 2 / (M : ℝ)) * (1 / ((t : ℝ) - 1) - 1 / (t : ℝ)) := by
            gcongr with t ht
            exact prob_birthday_miss_le hm hM (le_trans hT_ge2 (mem_Ico.1 ht).1)
              (mem_Ico.1 ht).2.le p hp steps hsteps_hit
        _ = ((m : ℝ) ^ 2 / (M : ℝ)) * (1 / ((T : ℝ) - 1) - 1 / ((m : ℝ) - 1)) := by
            rw [← Finset.mul_sum, htele]
        _ ≤ ((m : ℝ) ^ 2 / (M : ℝ)) * (1 / ((T : ℝ) - 1)) := by
            gcongr
            have : (0 : ℝ) < (m : ℝ) - 1 := by cast_linarith
            linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) - 1) by positivity]
    have hTsub : (m : ℝ) / Real.sqrt (M : ℝ) ≤ (T : ℝ) - 1 := by
      cast_linarith [show Nat.ceil ((m : ℝ) / Real.sqrt (M : ℝ)) + 1 ≤ T from le_max_right _ _,
        Nat.le_ceil ((m : ℝ) / Real.sqrt (M : ℝ))]
    have htail_bd : ((m : ℝ) ^ 2 / (M : ℝ)) * (1 / ((T : ℝ) - 1)) ≤
        (m : ℝ) / Real.sqrt (M : ℝ) := by
      have hTsub_pos : (0 : ℝ) < (T : ℝ) - 1 := by cast_linarith
      have hinv : 1 / ((T : ℝ) - 1) ≤ Real.sqrt (M : ℝ) / (m : ℝ) :=
        (div_le_div_iff₀ hTsub_pos hm_pos).2
          (by linarith [(div_le_iff₀ (Real.sqrt_pos.2 hM_pos)).1 hTsub])
      calc _ ≤ ((m : ℝ) ^ 2 / (M : ℝ)) * (Real.sqrt (M : ℝ) / (m : ℝ)) := by gcongr
        _ = (m : ℝ) / Real.sqrt (M : ℝ) := by
            have hsq := Real.mul_self_sqrt hM_pos.le
            field_simp [(Real.sqrt_pos.2 hM_pos).ne', hm_pos.ne', hM_pos.ne']
            nlinarith
    linarith [show 2 * (m : ℝ) / Real.sqrt (M : ℝ) = 2 * ((m : ℝ) / Real.sqrt (M : ℝ)) by ring]

end LasVegasCombinatorics

section LasVegasAlgorithm

/-- Coin-toss space for `r` remaining Las Vegas elimination rounds: one uniform permutation of
`Fin m` per round. -/
private def LVCoins (m : ℕ) : ℕ → Type
  | 0 => Unit
  | r + 1 => Equiv.Perm (Fin m) × LVCoins m r

private instance instFintypeLVCoins (m : ℕ) : (r : ℕ) → Fintype (LVCoins m r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r + 1 =>
    letI := instFintypeLVCoins m r
    inferInstanceAs (Fintype (Equiv.Perm (Fin m) × LVCoins m r))

private instance instNonemptyLVCoins (m : ℕ) : (r : ℕ) → Nonempty (LVCoins m r)
  | 0 => ⟨()⟩
  | r + 1 =>
    letI := instNonemptyLVCoins m r
    inferInstanceAs (Nonempty (Equiv.Perm (Fin m) × LVCoins m r))

/-- Scan rows `π 0, π 1, ..., π (m - 1)` of column `a ∈ A` starting from step `step`, maintaining
the set `seen` of already observed target columns outside `A`, stopping at the first zero-error
elimination witness. -/
private def lvScanRows (m : ℕ) (A : Finset (Fin (m + 1))) (a : Fin (m + 1))
    (π : Equiv.Perm (Fin m)) :
    (rem : ℕ) → (step : ℕ) → (hsum : step + rem = m) → Finset (Fin (m + 1)) →
      DecisionTree (Fin (pointerBits m)) (Finset (Fin (m + 1)))
  | 0, _, _, _ => .leaf (A.erase a)
  | rem + 1, step, hsum, seen =>
    (probeRowTree m A seen a (π ⟨step, by omega⟩)).bind fun res =>
      match res with
      | Sum.inl e => .leaf (A.erase e)
      | Sum.inr c => lvScanRows m A a π rem (step + 1) (by omega) (insert c seen)

/-- Pure step counter (number of `probeRowTree` calls executed by `lvScanRows`). -/
private def lvScanSteps (m : ℕ) (A : Finset (Fin (m + 1))) (a : Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (x : BitString (pointerBits m)) :
    (rem : ℕ) → (step : ℕ) → (hsum : step + rem = m) → Finset (Fin (m + 1)) → ℕ
  | 0, _, _, _ => 0
  | rem + 1, step, hsum, seen =>
    match (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
    | Sum.inl _ => 1
    | Sum.inr c => 1 + lvScanSteps m A a π x rem (step + 1) (by omega) (insert c seen)

private theorem cost_lvScanRows_le (m : ℕ) (A : Finset (Fin (m + 1))) (a : Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (x : BitString (pointerBits m)) :
    ∀ (rem step : ℕ) (hsum : step + rem = m) (seen : Finset (Fin (m + 1))),
      (lvScanRows m A a π rem step hsum seen).cost x ≤
        lvScanSteps m A a π x rem step hsum seen * (cellBits m + 1)
  | 0, _, _, _ => by simp [lvScanRows, lvScanSteps]
  | rem + 1, step, hsum, seen => by
    simp only [lvScanRows, lvScanSteps, DecisionTree.cost, weightedCost_bind]
    have hp : (probeRowTree m A seen a (π ⟨step, by omega⟩)).cost x ≤ cellBits m + 1 :=
      (cost_le_depth _ x).trans (depth_probeRowTree_le m A seen a _)
    cases h : (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
    | inl e => simpa [DecisionTree.cost] using hp
    | inr c =>
      have ih := cost_lvScanRows_le m A a π x rem (step + 1) (by omega) (insert c seen)
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add hp ih

private theorem card_eval_lvScanRows {m : ℕ} {A : Finset (Fin (m + 1))} {a : Fin (m + 1)}
    (ha : a ∈ A) (π : Equiv.Perm (Fin m)) (x : BitString (pointerBits m)) :
    ∀ (rem step : ℕ) (hsum : step + rem = m) (seen : Finset (Fin (m + 1))),
      ((lvScanRows m A a π rem step hsum seen).eval x).card = A.card - 1
  | 0, _, _, _ => by simp [lvScanRows, card_erase_of_mem ha]
  | rem + 1, step, hsum, seen => by
    simp only [lvScanRows, eval_bind]
    cases h : (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
    | inl e => simp [card_erase_of_mem (probeRowTree_inl_mem ha h)]
    | inr c => exact card_eval_lvScanRows ha π x rem (step + 1) (by omega) (insert c seen)

/-- **Zero-error soundness of `lvScanRows`**: when `|A| ≥ 2` and `j* ∈ A` is valid, `lvScanRows`
never eliminates `j*` (the `rem = 0` fallback is unreachable by pigeonhole on `seen ⊆ univ \ A`).
-/
private theorem valid_mem_eval_lvScanRows {m : ℕ} {A : Finset (Fin (m + 1))} {a jstar : Fin (m + 1)}
    {π : Equiv.Perm (Fin m)} {x : BitString (pointerBits m)}
    (hA2 : 2 ≤ A.card) (hv : IsValidCol x jstar) (hjA : jstar ∈ A) :
    ∀ (rem step : ℕ) (hsum : step + rem = m) (seen : Finset (Fin (m + 1))),
      seen ⊆ Finset.univ \ A →
      seen.card = step →
      (∀ c ∈ seen, ∃ t : Fin m, t.val < step ∧ cellColPtr x (π t) a = c) →
      jstar ∈ (lvScanRows m A a π rem step hsum seen).eval x
  | 0, step, hsum, seen, hsub, hscard, _ => by
    -- Impossible by pigeonhole: `seen.card = m`, whereas `(univ \ A).card ≤ m - 1`.
    exfalso
    finset_card
  | rem + 1, step, hsum, seen, hsub, hscard, hseen => by
    simp only [lvScanRows, eval_bind]
    cases h : (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
    | inl e =>
      have hne_e : jstar ≠ e := fun heq =>
        probeRowTree_inl_not_valid (fun c hc => by
          obtain ⟨t, htlt, htc⟩ := hseen c hc
          exact ⟨π t, fun hpi => by
            have hval : t.val = step := congrArg Fin.val (π.injective hpi)
            omega, htc⟩)
          (heq ▸ h) hv
      simp [hne_e, hjA]
    | inr c =>
      obtain ⟨rfl, _, hcA, hcseen⟩ := probeRowTree_inr_spec h
      refine valid_mem_eval_lvScanRows hA2 hv hjA rem (step + 1) (by omega)
        (insert (cellColPtr x (π ⟨step, by omega⟩) a) seen)
        (insert_subset_iff.2 ⟨mem_sdiff.2 ⟨mem_univ _, hcA⟩, hsub⟩)
        (by rw [card_insert_of_notMem hcseen, hscard]) ?_
      intro c' hc'
      rcases mem_insert.1 hc' with rfl | hc'seen
      · exact ⟨⟨step, by omega⟩, Nat.lt_succ_self step, rfl⟩
      · obtain ⟨t, htlt, htc⟩ := hseen c' hc'seen
        exact ⟨t, Nat.lt_succ_of_lt htlt, htc⟩

private theorem lvScanSteps_le_rem (m : ℕ) (A : Finset (Fin (m + 1))) (a : Fin (m + 1))
    (π : Equiv.Perm (Fin m)) (x : BitString (pointerBits m)) :
    ∀ (rem step : ℕ) (hsum : step + rem = m) (seen : Finset (Fin (m + 1))),
      lvScanSteps m A a π x rem step hsum seen ≤ rem
  | 0, _, _, _ => le_rfl
  | rem + 1, step, hsum, seen => by
    simp only [lvScanSteps]
    cases (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
    | inl _ => simp
    | inr c =>
      have := lvScanSteps_le_rem m A a π x rem (step + 1) (by omega) (insert c seen)
      dsimp only
      omega

/-- If some row `π t` (`t < step + k`) is an instant-stop row (`val = false` or `colPtr ∈ A`),
then `lvScanSteps` stops within `t - step + 1` further steps. -/
private theorem lvScanSteps_le_of_stop {m : ℕ} {A : Finset (Fin (m + 1))} {a : Fin (m + 1)}
    {π : Equiv.Perm (Fin m)} {x : BitString (pointerBits m)} :
    ∀ (rem step : ℕ) (hsum : step + rem = m) (seen : Finset (Fin (m + 1))) (t : Fin m),
      step ≤ t.val →
      (cellVal x (π t) a = false ∨ cellColPtr x (π t) a ∈ A) →
      lvScanSteps m A a π x rem step hsum seen ≤ t.val - step + 1
  | 0, step, hsum, _, t, hle, _ => by omega
  | rem + 1, step, hsum, seen, t, hle, hstop => by
    simp only [lvScanSteps]
    by_cases hteq : t.val = step
    · rw [show (⟨step, by omega⟩ : Fin m) = t from Fin.ext hteq.symm]
      obtain ⟨e, he⟩ := probeRowTree_isInl_of_stop (seen := seen) (hstop.imp_right Or.inl)
      simp [he]
    · cases (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
      | inl _ => simp
      | inr c =>
        have := lvScanSteps_le_of_stop rem (step + 1) (by omega) (insert c seen) t (by omega) hstop
        dsimp only
        omega

/-- If two distinct indices `t₁ < t₂` have the same column pointer `cellColPtr x (π t₁) a =
cellColPtr x (π t₂) a`, then `lvScanSteps` stops by step `t₂ + 1`. -/
private theorem lvScanSteps_le_of_collision {m : ℕ} {A : Finset (Fin (m + 1))} {a : Fin (m + 1)}
    {π : Equiv.Perm (Fin m)} {x : BitString (pointerBits m)} :
    ∀ (rem step : ℕ) (hsum : step + rem = m) (seen : Finset (Fin (m + 1))) (t₁ t₂ : Fin m),
      t₁.val < t₂.val →
      cellColPtr x (π t₁) a = cellColPtr x (π t₂) a →
      (t₁.val < step → cellColPtr x (π t₁) a ∈ seen) →
      step ≤ t₂.val →
      lvScanSteps m A a π x rem step hsum seen ≤ t₂.val - step + 1
  | 0, step, hsum, _, _, t₂, _, _, _, hle => by omega
  | rem + 1, step, hsum, seen, t₁, t₂, hlt, hcol, hmem, hle => by
    simp only [lvScanSteps]
    by_cases ht2eq : t₂.val = step
    · rw [show (⟨step, by omega⟩ : Fin m) = t₂ from Fin.ext ht2eq.symm]
      obtain ⟨e, he⟩ := probeRowTree_isInl_of_stop (A := A) (seen := seen)
        (Or.inr (Or.inr (hcol ▸ hmem (by omega))))
      simp [he]
    · cases h : (probeRowTree m A seen a (π ⟨step, by omega⟩)).eval x with
      | inl _ =>
        dsimp only
        omega
      | inr c =>
        obtain ⟨rfl, -, -, -⟩ := probeRowTree_inr_spec h
        have := lvScanSteps_le_of_collision (A := A) rem (step + 1) (by omega)
          (insert (cellColPtr x (π ⟨step, by omega⟩) a) seen) t₁ t₂ hlt hcol
          (fun ht1lt => by
            by_cases ht1eq : t₁.val = step
            · rw [show (⟨step, by omega⟩ : Fin m) = t₁ from Fin.ext ht1eq.symm]
              exact mem_insert_self ..
            · exact mem_insert_of_mem (hmem (by omega)))
          (by omega)
        dsimp only
        omega

/-- Unordered collision bound: if two distinct positions `t₁ ≠ t₂` both lie below `t` and share
the same column pointer, then `lvScanSteps` stops within `t` steps. -/
private theorem lvScanSteps_le_of_collision_ne {m : ℕ} {A : Finset (Fin (m + 1))}
    {a : Fin (m + 1)} {π : Equiv.Perm (Fin m)} {x : BitString (pointerBits m)}
    {t₁ t₂ : Fin m} {t : ℕ} (hne : t₁ ≠ t₂) (h1 : t₁.val < t) (h2 : t₂.val < t)
    (hcol : cellColPtr x (π t₁) a = cellColPtr x (π t₂) a) :
    lvScanSteps m A a π x m 0 (Nat.zero_add m) ∅ ≤ t := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := lvScanSteps_le_of_collision (A := A) (a := a) (π := π) (x := x) m 0
      (Nat.zero_add m) ∅ t₁ t₂ hlt hcol (by omega) (Nat.zero_le _)
    omega
  · have := lvScanSteps_le_of_collision (A := A) (a := a) (π := π) (x := x) m 0
      (Nat.zero_add m) ∅ t₂ t₁ hlt hcol.symm (by omega) (Nat.zero_le _)
    omega

/-- **Per-round expected probe bound**: for any active set `A` with `|A| = k ≥ 5`, the expected
number of `probeRowTree` calls in a random-permutation scan of `a` is at most
`4 * (m + 1) / √k + 3`. -/
private theorem expect_lvScanSteps_le {m : ℕ}
    (A : Finset (Fin (m + 1))) (a : Fin (m + 1)) (x : BitString (pointerBits m))
    (hA5 : 5 ≤ A.card) :
    𝔼 (π : Equiv.Perm (Fin m)), (lvScanSteps m A a π x m 0 (Nat.zero_add m) ∅ : ℝ) ≤
      4 * ((m : ℝ) + 1) / Real.sqrt (A.card : ℝ) + 3 := by
  let B : Finset (Fin m) := Finset.univ.filter fun i : Fin m =>
    cellVal x i a = false ∨ cellColPtr x i a ∈ A
  let G : Finset (Fin m) := Finset.univ \ B
  have hBG : B.card + G.card = m := by dsimp only [G]; finset_card
  have hm4 : 4 ≤ m := by
    have : A.card ≤ m + 1 := (card_le_univ A).trans_eq (Fintype.card_fin (m + 1))
    omega
  let k : ℕ := A.card
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  by_cases hB : k ≤ 4 * B.card
  · have hBne : B.Nonempty := Finset.card_pos.1 (by omega)
    have hstep_le (π : Equiv.Perm (Fin m)) :
        (lvScanSteps m A a π x m 0 (Nat.zero_add m) ∅ : ℝ) ≤
          1 + ∑ g ∈ G, if ∀ b ∈ B, π.symm g < π.symm b then (1 : ℝ) else 0 := by
      obtain ⟨b₀, hb₀B, hb₀min⟩ := B.exists_min_image (fun b => π.symm b) hBne
      have hstop0 := lvScanSteps_le_of_stop (A := A) (a := a) (π := π) (x := x)
        m 0 (Nat.zero_add m) ∅ (π.symm b₀) (Nat.zero_le _) (by simpa using (mem_filter.1 hb₀B).2)
      have hcnt : (π.symm b₀).val ≤ (G.filter fun g => ∀ b ∈ B, π.symm g < π.symm b).card := by
        rw [← Fin.card_Iio (π.symm b₀)]
        refine Finset.card_le_card_of_injOn (fun j => π j) ?_ (fun _ _ _ _ h => π.injective h)
        intro j hj
        have hjlt : j < π.symm b₀ := Finset.mem_Iio.1 hj
        have hnotB : π j ∉ B := fun hmemB =>
          not_lt_of_ge (by simpa using hb₀min (π j) hmemB) hjlt
        refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hnotB⟩, fun b hb => ?_⟩
        simpa only [Equiv.symm_apply_apply] using lt_of_lt_of_le hjlt (hb₀min b hb)
      rw [Finset.sum_boole]
      exact_mod_cast (show lvScanSteps m A a π x m 0 (Nat.zero_add m) ∅ ≤
        1 + (G.filter fun g => ∀ b ∈ B, π.symm g < π.symm b).card by omega)
    calc 𝔼 π, (lvScanSteps m A a π x m 0 (Nat.zero_add m) ∅ : ℝ)
        ≤ 𝔼 π, (1 + ∑ g ∈ G, if ∀ b ∈ B, π.symm g < π.symm b then (1 : ℝ) else 0) :=
          Finset.expect_le_expect fun π _ => hstep_le π
      _ = 1 + ∑ g ∈ G, 𝔼 (π : Equiv.Perm (Fin m)),
            (if ∀ b ∈ B, π.symm g < π.symm b then (1 : ℝ) else 0) := by
          rw [expect_add_distrib, Fintype.expect_const, Finset.expect_sum_comm]
      _ = ((m : ℝ) + 1) / ((B.card : ℝ) + 1) := by
          rw [Finset.sum_congr rfl fun g hg => expect_perm_before_set (mem_sdiff.1 hg).2]
          simp only [Finset.sum_const, nsmul_eq_mul]
          have : (0 : ℝ) < (B.card : ℝ) + 1 := by positivity
          field_simp
          cast_linarith [hBG]
      _ ≤ 4 * ((m : ℝ) + 1) / (k : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hk_pos]
          cast_nlinarith [hB]
      _ ≤ 4 * ((m : ℝ) + 1) / Real.sqrt (k : ℝ) + 3 := by
          have hsq : Real.sqrt (k : ℝ) ≤ (k : ℝ) :=
            Real.sqrt_le_iff.2 ⟨hk_pos.le, by cast_nlinarith [hA5]⟩
          have : 4 * ((m : ℝ) + 1) / (k : ℝ) ≤ 4 * ((m : ℝ) + 1) / Real.sqrt (k : ℝ) := by gcongr
          linarith
  · push Not at hB
    let Y : Finset (Fin (m + 1)) := Finset.univ \ A
    have hYcard : Y.card = m + 1 - k := by dsimp only [Y, k]; finset_card
    have hfY : ∀ g ∈ G, cellColPtr x g a ∈ Y := fun g hg => by
      have hnotB := (mem_sdiff.1 hg).2
      simp only [B, mem_filter, mem_univ, true_and, not_or] at hnotB
      exact mem_sdiff.2 ⟨mem_univ _, hnotB.2⟩
    obtain ⟨M, p, hM_card, hp_inj, hp_spec⟩ :=
      exists_disjoint_colliding_pairs G Y (fun i => cellColPtr x i a) hfY
    have h4M : k ≤ 4 * M := by
      have : k ≤ m + 1 := (card_le_univ A).trans_eq (Fintype.card_fin (m + 1))
      omega
    have hbd := expect_birthday_hit_le (m := m) (M := M) (by omega) (by omega) p hp_inj
      (fun π => lvScanSteps m A a π x m 0 (Nat.zero_add m) ∅)
      (fun π => lvScanSteps_le_rem m A a π x m 0 (Nat.zero_add m) ∅)
      (fun π t ⟨r, h0, h1⟩ =>
        lvScanSteps_le_of_collision_ne
          (fun h => by
            have := congrArg Prod.snd (hp_inj (a₁ := (r, 0)) (a₂ := (r, 1)) (π.symm.injective h))
            simp at this)
          h0 h1 (by simpa only [Equiv.apply_symm_apply] using (hp_spec r).2.2))
    have hsqrt_le : Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt (M : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt hk_pos.le]
      cast_linarith [h4M]
    calc 𝔼 π, (lvScanSteps m A a π x m 0 (Nat.zero_add m) ∅ : ℝ)
        ≤ 2 * (m : ℝ) / Real.sqrt (M : ℝ) + 3 := hbd
      _ ≤ 2 * (m : ℝ) / (Real.sqrt (k : ℝ) / 2) + 3 := by gcongr
      _ = 4 * (m : ℝ) / Real.sqrt (k : ℝ) + 3 := by ring
      _ ≤ 4 * ((m : ℝ) + 1) / Real.sqrt (k : ℝ) + 3 := by gcongr; linarith

/-- Run `r` Las Vegas elimination rounds on active set `A` (`|A| = r + 1`), then deterministically
verify the last surviving column. -/
private def lvRun (m : ℕ) : (r : ℕ) → Finset (Fin (m + 1)) → LVCoins m r →
    DecisionTree (Fin (pointerBits m)) Bool
  | 0, A, _ =>
    if hA : A.Nonempty then verifyColTree m (A.min' hA) else .leaf false
  | r + 1, A, (π, tail) =>
    if hA : A.Nonempty then
      (lvScanRows m A (A.min' hA) π m 0 (Nat.zero_add m) ∅).bind fun A' => lvRun m r A' tail
    else
      .leaf false

/-- The deterministic tree of `lvPointerAlg` for fixed permutations `coins : LVCoins m m`. -/
private def lvTree (m : ℕ) (coins : LVCoins m m) : DecisionTree (Fin (pointerBits m)) Bool :=
  lvRun m m Finset.univ coins

/-- Every tree in `lvRun` computes `pointerFn m` with **zero error** whenever `A` contains the valid
column (if any) and `|A| = r + 1`. -/
private theorem eval_lvRun_eq {m : ℕ} (x : BitString (pointerBits m)) :
    ∀ (r : ℕ) (A : Finset (Fin (m + 1))) (coins : LVCoins m r),
      A.card = r + 1 →
      (∀ jstar : Fin (m + 1), IsValidCol x jstar → jstar ∈ A) →
      (lvRun m r A coins).eval x = pointerFn m x
  | 0, A, _, hcard, hcont => by
    have hA : A.Nonempty := Finset.card_pos.1 (by omega)
    simp only [lvRun, hA, ↓reduceDIte, eval_verifyColTree]
    cases hx : pointerFn m x with
    | false =>
      rw [decide_eq_false_iff_not]
      exact (pointerFn_eq_false_iff x).1 hx _
    | true =>
      obtain ⟨jstar, hv⟩ := (pointerFn_eq_true_iff x).1 hx
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcard
      have heq : A.min' hA = jstar :=
        (mem_singleton.1 (hc ▸ min'_mem A hA)).trans (mem_singleton.1 (hc ▸ hcont jstar hv)).symm
      simp [heq, hv]
  | r + 1, A, (π, tail), hcard, hcont => by
    have hA : A.Nonempty := Finset.card_pos.1 (by omega)
    simp only [lvRun, hA, ↓reduceDIte, eval_bind]
    refine eval_lvRun_eq x r _ tail
      (by rw [card_eval_lvScanRows (min'_mem A hA) π x, hcard]; omega) fun jstar hv =>
      valid_mem_eval_lvScanRows (by omega) hv (hcont jstar hv)
        m 0 (Nat.zero_add m) ∅ (empty_subset _) rfl (by simp)

/-- Per-round probe budget summed over `r` rounds: `m` for `k ≤ 4` and `4(m+1)/√k + 3` for `k ≥ 5`.
-/
private noncomputable def lvRoundBound (m k : ℕ) : ℝ :=
  if 5 ≤ k then 4 * ((m : ℝ) + 1) / Real.sqrt (k : ℝ) + 3 else (m : ℝ)

private theorem expect_cost_lvRun_le {m : ℕ} (x : BitString (pointerBits m)) :
    ∀ (r : ℕ) (A : Finset (Fin (m + 1))), A.card = r + 1 →
      𝔼 (coins : LVCoins m r), ((lvRun m r A coins).cost x : ℝ) ≤
        ((m : ℝ) + ∑ j ∈ Finset.range r, lvRoundBound m (j + 2)) *
          ((cellBits m + 1 : ℕ) : ℝ)
  | 0, A, hcard => by
    have hA : A.Nonempty := Finset.card_pos.1 (by omega)
    simp only [lvRun, hA, ↓reduceDIte, Fintype.expect_const, range_zero, sum_empty, add_zero]
    exact_mod_cast (cost_le_depth _ x).trans (depth_verifyColTree_le m (A.min' hA))
  | r + 1, A, hcard => by
    have hA : A.Nonempty := Finset.card_pos.1 (by omega)
    let scan : Equiv.Perm (Fin m) → DecisionTree (Fin (pointerBits m)) (Finset (Fin (m + 1))) :=
      fun π => lvScanRows m A (A.min' hA) π m 0 (Nat.zero_add m) ∅
    have hprod : 𝔼 (coins : LVCoins m (r + 1)), ((lvRun m (r + 1) A coins).cost x : ℝ) =
        (𝔼 π, ((scan π).cost x : ℝ)) +
          𝔼 π, 𝔼 (tail : LVCoins m r), ((lvRun m r ((scan π).eval x) tail).cost x : ℝ) := by
      change 𝔼 (coins : Equiv.Perm (Fin m) × LVCoins m r), _ = _
      rw [Fintype.expect_prod_type]
      simp only [lvRun, hA, ↓reduceDIte, DecisionTree.cost, weightedCost_bind, Nat.cast_add, scan,
        expect_add_distrib, Fintype.expect_const]
    have hhead : 𝔼 π, ((scan π).cost x : ℝ) ≤
        lvRoundBound m (r + 2) * ((cellBits m + 1 : ℕ) : ℝ) := by
      calc _ ≤ 𝔼 π, ((lvScanSteps m A (A.min' hA) π x m 0 (Nat.zero_add m) ∅ : ℝ) *
              ((cellBits m + 1 : ℕ) : ℝ)) :=
            Finset.expect_le_expect fun π _ => by
              exact_mod_cast cost_lvScanRows_le m A (A.min' hA) π x m 0 (Nat.zero_add m) ∅
        _ = (𝔼 π, (lvScanSteps m A (A.min' hA) π x m 0 (Nat.zero_add m) ∅ : ℝ)) *
              ((cellBits m + 1 : ℕ) : ℝ) := (Finset.expect_mul ..).symm
        _ ≤ lvRoundBound m (r + 2) * ((cellBits m + 1 : ℕ) : ℝ) := by
            gcongr
            unfold lvRoundBound
            split_ifs with h5
            · have hbd := expect_lvScanSteps_le A (A.min' hA) x (by omega)
              rwa [show (A.card : ℝ) = ((r + 2 : ℕ) : ℝ) by exact_mod_cast hcard] at hbd
            · exact (Finset.expect_le_expect fun π _ => by
                exact_mod_cast lvScanSteps_le_rem m A (A.min' hA) π x m 0
                  (Nat.zero_add m) ∅).trans_eq (Fintype.expect_const _)
    have htail : 𝔼 π, 𝔼 (tail : LVCoins m r),
        ((lvRun m r ((scan π).eval x) tail).cost x : ℝ) ≤
        ((m : ℝ) + ∑ j ∈ Finset.range r, lvRoundBound m (j + 2)) *
          ((cellBits m + 1 : ℕ) : ℝ) :=
      (Finset.expect_le_expect fun π _ => expect_cost_lvRun_le x r _
        (by rw [card_eval_lvScanRows (min'_mem A hA) π x, hcard]; omega)).trans_eq
        (Fintype.expect_const _)
    rw [hprod, Finset.sum_range_succ]
    linarith

/-- The zero-error Las Vegas randomized decision tree for the direct-pointer (fan-out) `m × (m + 1)`
grid function `pointerFn m` (from `PointerFunction.lean`, as opposed to the sequential
pointer-chain variant of [MukhopadhyaySanyal2015]). -/
noncomputable def lvPointerAlg (m : ℕ) :
    RandomizedDecisionTree (Fin (pointerBits m)) Bool :=
  uniformMixture (lvTree m)

/-- `lvPointerAlg m` computes `pointerFn m` with zero error (`Computes 0`). -/
theorem lvPointerAlg_computes (m : ℕ) :
    (lvPointerAlg m).Computes 0 (pointerFn m) :=
  computes_uniformMixture fun coins x =>
    eval_lvRun_eq x m Finset.univ coins (by simp) (fun _ _ => mem_univ _)

/-- Explicit `O(m^{3/2} log m)` expected query-cost upper bound on `lvPointerAlg m` for every
input `x`. -/
theorem expectedCost_lvPointerAlg_le (m : ℕ) (x : BitString (pointerBits m)) :
    (lvPointerAlg m).expectedCost x ≤
      (8 * ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) + 7 * (m : ℝ)) *
        ((cellBits m + 1 : ℕ) : ℝ) := by
  unfold lvPointerAlg
  rw [expectedCost_uniformMixture]
  refine (expect_cost_lvRun_le x m Finset.univ (by simp)).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hsum_le : ∑ j ∈ Finset.range m, lvRoundBound m (j + 2) ≤
      (∑ j ∈ Finset.range m, (if j < 3 then (m : ℝ) else 0)) +
      (∑ j ∈ Finset.range m, (4 * ((m : ℝ) + 1) / Real.sqrt ((j + 2 : ℕ) : ℝ) + 3)) := by
    rw [← Finset.sum_add_distrib]
    gcongr with j _
    unfold lvRoundBound
    split_ifs <;> first | omega | linarith [show (0 : ℝ) ≤
      4 * ((m : ℝ) + 1) / Real.sqrt ((j + 2 : ℕ) : ℝ) + 3 by positivity]
  have hfirst3 : ∑ j ∈ Finset.range m, (if j < 3 then (m : ℝ) else 0) ≤ 3 * (m : ℝ) := by
    have hcard : ((Finset.range m).filter (fun j => j < 3)).card ≤ 3 :=
      (card_le_card fun j hj => mem_range.2 (mem_filter.1 hj).2).trans_eq (card_range 3)
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    gcongr
    exact_mod_cast hcard
  have hinv_sqrt : ∑ j ∈ Finset.range m, (1 : ℝ) / Real.sqrt ((j + 2 : ℕ) : ℝ) ≤
      2 * Real.sqrt ((m : ℝ) + 1) := by
    have hsum := Finset.sum_range_one_div_sqrt_succ_le m
    rw [Finset.sum_range_succ'] at hsum
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one] at hsum
    have hrew : ∑ j ∈ Finset.range m, (1 : ℝ) / Real.sqrt ((j + 2 : ℕ) : ℝ) =
        ∑ j ∈ Finset.range m, 1 / Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) :=
      Finset.sum_congr rfl fun j _ => by
        congr 2
        push_cast
        ring
    linarith
  have hmain : ∑ j ∈ Finset.range m,
      (4 * ((m : ℝ) + 1) / Real.sqrt ((j + 2 : ℕ) : ℝ) + 3) ≤
      8 * ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) + 3 * (m : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
    have hmul : ∑ j ∈ Finset.range m, 4 * ((m : ℝ) + 1) / Real.sqrt ((j + 2 : ℕ) : ℝ) =
        4 * ((m : ℝ) + 1) * ∑ j ∈ Finset.range m, (1 : ℝ) / Real.sqrt ((j + 2 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hmul]
    have : 4 * ((m : ℝ) + 1) * ∑ j ∈ Finset.range m, (1 : ℝ) / Real.sqrt ((j + 2 : ℕ) : ℝ) ≤
        4 * ((m : ℝ) + 1) * (2 * Real.sqrt ((m : ℝ) + 1)) := by gcongr
    linarith
  linarith

/-- **Zero-error Las Vegas query upper bound** on the direct-pointer (fan-out) grid function
`pointerFn m`: `R₀(pointerFn m) ≤ (8 * (m + 1) * √(m + 1) + 7 * m) * (cellBits m + 1)`. -/
theorem zeroErrorComplexity_pointerFn_le (m : ℕ) :
    zeroErrorComplexity (pointerFn m) ≤
      (8 * ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) + 7 * (m : ℝ)) *
        ((cellBits m + 1 : ℕ) : ℝ) :=
  zeroErrorComplexity_le (lvPointerAlg_computes m) (expectedCost_lvPointerAlg_le m)

end LasVegasAlgorithm

/-! ### Part C: Asymptotic separations and formal refutation of Saks–Wigderson (1986) -/

section AsymptoticSeparations

/-- Helper: `Nat.log 2 (m + 1) ≤ 4 * Real.log m` and `1 ≤ Real.log m` for `m ≥ 16`. -/
private theorem log_bounds_of_ge_16 {m : ℕ} (hm16 : 16 ≤ m) :
    (1 : ℝ) ≤ Real.log (m : ℝ) ∧
    (Nat.log 2 (m + 1) : ℝ) ≤ 4 * Real.log (m : ℝ) ∧
    ((cellBits m + 1 : ℕ) : ℝ) ≤ 12 * Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by cast_linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (by positivity)
      (by cast_linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (m : ℝ))
  have hlog2 : (Nat.log 2 (m + 1) : ℝ) ≤ Real.log ((m : ℝ) + 1) / Real.log 2 := by
    have hlog_le := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : m + 1 ≠ 0) :
        (2 : ℝ) ^ Nat.log 2 (m + 1) ≤ (m : ℝ) + 1)
    rw [Real.log_pow] at hlog_le
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hlog_le
  have hlog_m1 : Real.log ((m : ℝ) + 1) ≤ 2 * Real.log (m : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity)
      (by cast_nlinarith : (m : ℝ) + 1 ≤ (m : ℝ) ^ 2)
  have hlog2_le : (Nat.log 2 (m + 1) : ℝ) ≤ 4 * Real.log (m : ℝ) :=
    calc (Nat.log 2 (m + 1) : ℝ)
        ≤ Real.log ((m : ℝ) + 1) / Real.log 2 := hlog2
      _ ≤ (2 * Real.log (m : ℝ)) / (1 / 2) := by
          gcongr
          linarith [Real.log_two_gt_d9]
      _ = 4 * Real.log (m : ℝ) := by ring
  have hcb : ((cellBits m + 1 : ℕ) : ℝ) ≤ 12 * Real.log (m : ℝ) := by
    have hnat : cellBits m + 1 ≤ 4 + 2 * Nat.log 2 (m + 1) := by
      have h1 : Nat.clog 2 m ≤ Nat.clog 2 (m + 1) := Nat.clog_mono_right 2 (Nat.le_succ m)
      have h2 : Nat.clog 2 (m + 1) ≤ Nat.log 2 (m + 1) + 1 :=
        Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by omega) (m + 1)).le
      unfold cellBits
      omega
    cast_linarith [hnat, hlog2_le, hlog_ge1]
  exact ⟨hlog_ge1, hlog2_le, hcb⟩

/-- Helper: `m ^ (2 * α₀) / 2 ≤ (D(pointerFn m) : ℝ) ^ α` for `m ≥ 16` and `0 < α₀ ≤ min α 1`. -/
private theorem pow_div_two_le_complexity_rpow {m : ℕ} (hm16 : 16 ≤ m) {α₀ α : ℝ}
    (hα₀_pos : 0 ≤ α₀) (hα₀_le1 : α₀ ≤ 1) (hα₀_le : α₀ ≤ α) :
    (m : ℝ) ^ (2 * α₀) / 2 ≤ (DecisionTree.complexity (pointerFn m) : ℝ) ^ α := by
  have hm_pos : (0 : ℝ) < m := by cast_linarith
  have hD_nat : m * m ≤ 2 * DecisionTree.complexity (pointerFn m) := by
    have hD := le_complexity_pointerFn m
    nlinarith [Nat.div_add_mod (m * (m + 3)) 2, Nat.mod_lt (m * (m + 3)) two_pos]
  have hD_real : (m : ℝ) ^ 2 / 2 ≤ (DecisionTree.complexity (pointerFn m) : ℝ) := by
    cast_nlinarith [hD_nat]
  have hD_ge1 : (1 : ℝ) ≤ (DecisionTree.complexity (pointerFn m) : ℝ) := by cast_nlinarith [hD_real]
  have hsplit : ((m : ℝ) ^ 2 / 2) ^ α₀ = (m : ℝ) ^ (2 * α₀) / (2 : ℝ) ^ α₀ := by
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (m : ℝ) 2,
      ← Real.rpow_mul hm_pos.le]
    norm_num
  have h2le : (2 : ℝ) ^ α₀ ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα₀_le1
  calc (m : ℝ) ^ (2 * α₀) / 2
      ≤ (m : ℝ) ^ (2 * α₀) / (2 : ℝ) ^ α₀ := by gcongr
    _ = ((m : ℝ) ^ 2 / 2) ^ α₀ := hsplit.symm
    _ ≤ (DecisionTree.complexity (pointerFn m) : ℝ) ^ α₀ := by gcongr
    _ ≤ (DecisionTree.complexity (pointerFn m) : ℝ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le hD_ge1 hα₀_le

/-- Helper: for any `δ > 0` and `η > 0`, eventually `16 ≤ m` and `Real.log m / m ^ δ < η`. -/
private theorem eventually_ge_16_and_log_div_rpow_lt {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ m : ℕ in Filter.atTop, 16 ≤ m ∧ Real.log (m : ℝ) / (m : ℝ) ^ δ < η := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_atTop hδ |>.tendsto_div_nhds_zero).eventually (gt_mem_nhds hη))
  exact Filter.eventually_atTop.2 ⟨max 16 (Nat.ceil M), fun m hm =>
    ⟨(le_max_left ..).trans hm,
      hM m ((Nat.le_ceil M).trans (by exact_mod_cast (le_max_right ..).trans hm))⟩⟩

/-- **Near-quadratic one-sided randomized separation `R₁ = Õ(√D)`** [MukhopadhyaySanyal2015]
[GoosPitassiWatson2018] [AmbainisBalodisBelovsLeeSanthaSmotrovs2017]: for every exponent
`α > 1 / 2`, eventually `((mcPointerAlg m).depth : ℝ) < (D(pointerFn m) : ℝ) ^ α` (where
`mcPointerAlg m` has zero false positives and worst-case error at most `1 / 4`). -/
theorem eventually_depth_mcPointerAlg_lt_complexity_rpow {α : ℝ} (hα : 1 / 2 < α) :
    ∀ᶠ m in Filter.atTop, ((mcPointerAlg m).depth : ℝ) <
      (DecisionTree.complexity (pointerFn m) : ℝ) ^ α := by
  set α₀ : ℝ := min α 1
  have hα₀_gt : 1 / 2 < α₀ := lt_min hα (by norm_num)
  set δ : ℝ := (2 * α₀ - 1) / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  filter_upwards [eventually_ge_16_and_log_div_rpow_lt hδ_pos (by positivity : (0 : ℝ) < 1 / 10)]
    with m ⟨hm16, hlog_bd⟩
  have hm_pos : (0 : ℝ) < m := by cast_linarith
  have hlog_lt : 10 * Real.log (m : ℝ) < (m : ℝ) ^ δ := by
    rw [div_lt_iff₀ (by positivity)] at hlog_bd
    linarith
  have hlog_cube : 1000 * (Real.log (m : ℝ)) ^ 3 < (m : ℝ) ^ (2 * α₀ - 1) := by
    have hcub : (10 * Real.log (m : ℝ)) ^ 3 < ((m : ℝ) ^ δ) ^ 3 := by gcongr
    have hrpow : ((m : ℝ) ^ δ) ^ 3 = (m : ℝ) ^ (2 * α₀ - 1) := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ δ) 3, ← Real.rpow_mul hm_pos.le]
      congr 1
      simp only [δ]
      ring
    linarith [show (10 * Real.log (m : ℝ)) ^ 3 = 1000 * (Real.log (m : ℝ)) ^ 3 by ring]
  obtain ⟨hlog_ge1, hlog2_le, hcb⟩ := log_bounds_of_ge_16 hm16
  have hR_real : ((mcPointerAlg m).depth : ℝ) ≤ 264 * (m : ℝ) * (Real.log (m : ℝ)) ^ 3 := by
    have hlog2_plus : ((Nat.log 2 (m + 1) + 3 : ℕ) : ℝ) ≤ 7 * Real.log (m : ℝ) := by
      cast_linarith [hlog2_le, hlog_ge1]
    have h2log : 2 + Real.log (m : ℝ) ≤ 3 * Real.log (m : ℝ) := by linarith
    have hprod_log : (2 + Real.log (m : ℝ)) * ((Nat.log 2 (m + 1) + 3 : ℕ) : ℝ) ≤
        21 * (Real.log (m : ℝ)) ^ 2 := by
      have : (2 + Real.log (m : ℝ)) * ((Nat.log 2 (m + 1) + 3 : ℕ) : ℝ) ≤
          (3 * Real.log (m : ℝ)) * (7 * Real.log (m : ℝ)) := by gcongr
      nlinarith
    have h1 : (m : ℝ) * (2 + Real.log (m : ℝ)) * ((Nat.log 2 (m + 1) + 3 : ℕ) : ℝ) + (m : ℝ) ≤
        22 * (m : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 by nlinarith]
    calc ((mcPointerAlg m).depth : ℝ)
        ≤ ((m : ℝ) * (2 + Real.log (m : ℝ)) * ((Nat.log 2 (m + 1) + 3 : ℕ) : ℝ) + (m : ℝ)) *
            ((cellBits m + 1 : ℕ) : ℝ) := depth_mcPointerAlg_le m
      _ ≤ (22 * (m : ℝ) * (Real.log (m : ℝ)) ^ 2) * (12 * Real.log (m : ℝ)) := by gcongr
      _ = 264 * (m : ℝ) * (Real.log (m : ℝ)) ^ 3 := by ring
  have hlow := pow_div_two_le_complexity_rpow hm16 (by linarith) (min_le_right α 1)
    (min_le_left α 1)
  have hm2α : (m : ℝ) ^ (2 * α₀) = (m : ℝ) * (m : ℝ) ^ (2 * α₀ - 1) := by
    rw [← Real.rpow_one_add' hm_pos.le (by linarith : 1 + (2 * α₀ - 1) ≠ 0)]
    congr 1
    ring
  rw [hm2α] at hlow
  nlinarith

/-- **Near-quadratic separation between deterministic and bounded-error randomized query
complexity** [MukhopadhyaySanyal2015] [GoosPitassiWatson2018]
[AmbainisBalodisBelovsLeeSanthaSmotrovs2017]: for every error budget `ε ≥ 1 / 4` and every
exponent `α > 1 / 2`, eventually `(R_ε(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`. -/
theorem eventually_randomizedComplexity_lt_complexity_rpow {ε : ℝ≥0} (hε : (1 / 4 : ℝ≥0) ≤ ε)
    {α : ℝ} (hα : 1 / 2 < α) :
    ∀ᶠ m in Filter.atTop, (randomizedComplexity ε (pointerFn m) : ℝ) <
      (DecisionTree.complexity (pointerFn m) : ℝ) ^ α := by
  filter_upwards [eventually_depth_mcPointerAlg_lt_complexity_rpow hα] with m hm
  exact (Nat.cast_le.2 (randomizedComplexity_le_depth
    ((mcPointerAlg_computes m).mono (by exact_mod_cast hε)))).trans_lt hm

/-- **Zero-error separation `R₀ = Õ(D^{3/4})`** on the direct-pointer (fan-out) `m × (m + 1)` grid
function `pointerFn m` (achieving the same exponent as [MukhopadhyaySanyal2015]): for every
exponent `α > 3 / 4` and every constant `c > 0`, eventually
`zeroErrorComplexity (pointerFn m) < c * (D(pointerFn m) : ℝ) ^ α`. -/
theorem eventually_zeroErrorComplexity_lt_mul_complexity_rpow {α c : ℝ} (hα : 3 / 4 < α)
    (hc : 0 < c) :
    ∀ᶠ m in Filter.atTop, zeroErrorComplexity (pointerFn m) <
      c * (DecisionTree.complexity (pointerFn m) : ℝ) ^ α := by
  set α₀ : ℝ := min α 1
  have hα₀_gt : 3 / 4 < α₀ := lt_min hα (by norm_num)
  have hgap : (0 : ℝ) < 2 * α₀ - 3 / 2 := by linarith
  filter_upwards [eventually_ge_16_and_log_div_rpow_lt hgap (by positivity : (0 : ℝ) < c / 1000)]
    with m ⟨hm16, hlog_bd⟩
  have hm_pos : (0 : ℝ) < m := by cast_linarith
  have hlog_mul : 1000 * Real.log (m : ℝ) < c * (m : ℝ) ^ (2 * α₀ - 3 / 2) := by
    rw [div_lt_iff₀ (by positivity)] at hlog_bd
    linarith
  obtain ⟨-, -, hcb⟩ := log_bounds_of_ge_16 hm16
  have hsqrt_le : Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt (m : ℝ) := by
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt (4 * (m : ℝ)) := by gcongr; cast_linarith
      _ = 2 * Real.sqrt (m : ℝ) := by rw [Real.sqrt_mul (by norm_num), hsqrt4]
  have hR0_real : zeroErrorComplexity (pointerFn m) ≤
      468 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.log (m : ℝ) := by
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      simpa using Real.sqrt_le_sqrt (by cast_linarith : (1 : ℝ) ≤ (m : ℝ))
    have hterm1 : 8 * ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) ≤
        32 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      have : (8 * ((m : ℝ) + 1)) * Real.sqrt ((m : ℝ) + 1) ≤
          (16 * (m : ℝ)) * (2 * Real.sqrt (m : ℝ)) :=
        mul_le_mul (by cast_linarith) hsqrt_le (by positivity) (by positivity)
      linarith
    have h1 : 8 * ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) + 7 * (m : ℝ) ≤
        39 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by nlinarith
    calc zeroErrorComplexity (pointerFn m)
        ≤ (8 * ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) + 7 * (m : ℝ)) *
            ((cellBits m + 1 : ℕ) : ℝ) := zeroErrorComplexity_pointerFn_le m
      _ ≤ (39 * ((m : ℝ) * Real.sqrt (m : ℝ))) * (12 * Real.log (m : ℝ)) := by gcongr
      _ = 468 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.log (m : ℝ) := by ring
  have hlow := pow_div_two_le_complexity_rpow hm16 (by linarith) (min_le_right α 1)
    (min_le_left α 1)
  have hm32 : (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  have hm2α : (m : ℝ) ^ (2 * α₀) =
      ((m : ℝ) * Real.sqrt (m : ℝ)) * (m : ℝ) ^ (2 * α₀ - 3 / 2) := by
    rw [hm32, ← Real.rpow_add hm_pos]
    congr 1
    ring
  rw [hm2α] at hlow
  have hmsq_pos : 0 < (m : ℝ) * Real.sqrt (m : ℝ) := by positivity
  have hclow : c * (((m : ℝ) * Real.sqrt (m : ℝ)) * (m : ℝ) ^ (2 * α₀ - 3 / 2) / 2) ≤
      c * (DecisionTree.complexity (pointerFn m) : ℝ) ^ α := by gcongr
  nlinarith

/-- **Refutation of the Saks–Wigderson (1986) conjecture** [SaksWigderson1986]
[MukhopadhyaySanyal2015] [AmbainisBalodisBelovsLeeSanthaSmotrovs2017]: no positive constant
`c > 0` satisfies `c * D(f) ^ (log₂ ((1 + √33) / 4)) ≤ R₀(f)` for all total Boolean functions
`f`. -/
theorem not_saksWigderson_conjecture :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (f : BooleanFunction n),
        c * (DecisionTree.complexity f : ℝ) ^ Real.logb 2 NandTree.directionalRate ≤
          zeroErrorComplexity f := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨m, hm⟩ :=
    (eventually_zeroErrorComplexity_lt_mul_complexity_rpow
      NandTree.three_quarters_lt_logb_directionalRate hc).exists
  exact not_le_of_gt hm (hbound (pointerBits m) (pointerFn m))

end AsymptoticSeparations

end Cslib.QueryComplexity
