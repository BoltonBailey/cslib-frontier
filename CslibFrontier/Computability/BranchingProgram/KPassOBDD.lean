/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.WidthBP
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Positivity

/-!
# `k`-pass fixed-order width-`w` branching programs: `#SAT` and `dotProduct` width bounds

This module formalizes `k`-pass ordered `WidthBPInstance`s in the **fixed natural variable order**
`0 ≤ 1 ≤ …` (allowing consecutive repeated queries to the same variable within a pass, rather than
arbitrary variable permutations `π`) and proves three original results:

1. **Optimal greedy pass decomposition** (`splitPasses`, `WidthBPInstance.IsKPassOrdered`,
   `flatten_splitPasses`, `pairwise_of_mem_splitPasses`,
   `WidthBPInstance.isKPassOrdered_iff_exists_partition`): `splitPasses` splits `P.steps` into the
   minimum number of contiguous non-decreasing-variable passes, so `P.IsKPassOrdered k` holds iff
   `P.steps` admits a partition into at most `k` non-decreasing passes.
2. **Native `MultiTapeTM` polynomial-time exact `#SAT`**
   (`exists_kPassOBDD_polyTime_sharpSatCounter`): for every fixed pass count `k` and width bound
   `w`, a single polynomial-time multi-tape Turing machine computes `P.satCount` on every
   `k`-pass fixed-order `WidthBPInstance` with `P.width ≤ w` via a base-`w` pull dynamic program
   over `w ^ (k - 1)` pass-boundary state tuples.
3. **Monochromatic rectangle cover and exponential width lower bound on `dotProduct`**
   (`WidthBPInstance.exists_monochromatic_rectangle_cover_of_isKPassOrdered`,
   `two_pow_le_width_pow_of_kPassOrdered_dotProduct`): any `k`-pass fixed-order `WidthBPInstance`
   on `m + m` inputs admits a cover of `BitString m × BitString m` by at most
   `2 * (max 1 P.width) ^ (2 * k - 1)` monochromatic rectangles (for `k ≥ 1`; `1` for `k = 0`),
   yielding via Lindsey's lemma (`card_mul_le_two_pow_of_dotProduct_eq`) the unconditional bound
   `2 ^ m ≤ 2 * (max 1 P.width) ^ (2 * k - 1)` on `(x, y) ↦ x ⬝ᵥ y`.

## Main definitions

* `Cslib.BranchingPrograms.splitPasses`: greedy partition of `List WidthBPStep` into maximal
  contiguous passes non-decreasing in the fixed natural variable order `0 ≤ 1 ≤ …`.
* `Cslib.BranchingPrograms.WidthBPInstance.IsKPassOrdered`: `k`-pass fixed-order predicate.

## Main results

* `Cslib.BranchingPrograms.flatten_splitPasses`,
  `Cslib.BranchingPrograms.pairwise_of_mem_splitPasses`,
  `Cslib.BranchingPrograms.WidthBPInstance.isKPassOrdered_iff_exists_partition`: exact
  characterization of `splitPasses` and `IsKPassOrdered`.
* `Cslib.BranchingPrograms.exists_kPassOBDD_polyTime_sharpSatCounter`: native `MultiTapeTM`
  polynomial-time exact `#SAT` for fixed-`(k, w)` fixed-order `k`-pass branching programs.
* `Cslib.BranchingPrograms.WidthBPInstance.exists_monochromatic_rectangle_cover_of_isKPassOrdered`:
  monochromatic rectangle cover of size `≤ 2 * (max 1 P.width) ^ (2 * k - 1)` (for `k ≥ 1`).
* `Cslib.BranchingPrograms.two_pow_le_width_pow_of_kPassOrdered_dotProduct`: unconditional
  `2 ^ m ≤ 2 * (max 1 P.width) ^ (2 * k - 1)` width lower bound on `dotProduct`.
-/

public section

namespace Cslib.BranchingPrograms

open Finset Cslib.BitString Turing.MultiTapeTM

/-! ### Greedy fixed-order pass decomposition and characterization -/

private def splitPassesStep (acc : List (List WidthBPStep)) (st : WidthBPStep) :
    List (List WidthBPStep) :=
  match acc with
  | (prev :: cur) :: rest =>
    if prev.var ≤ st.var then (st :: prev :: cur) :: rest
    else [st] :: (prev :: cur) :: rest
  | _ => [[st]]

/-- Greedily partition `steps` into maximal contiguous passes whose queried variable indices are
non-decreasing in the **fixed natural order** `0 ≤ 1 ≤ …` (consecutive repeated queries to the same
variable stay in the same pass). -/
def splitPasses (steps : List WidthBPStep) : List (List WidthBPStep) :=
  (steps.foldl splitPassesStep []).reverse.map List.reverse

/-- A `WidthBPInstance` is `k`-pass ordered in the **fixed natural variable order** `0 ≤ 1 ≤ …`
(allowing consecutive repeated queries to the same variable) when `splitPasses P.steps` has at most
`k` passes; equivalently (`WidthBPInstance.isKPassOrdered_iff_exists_partition`), `P.steps` splits
into at most `k` contiguous non-decreasing-variable passes. -/
@[expose] def WidthBPInstance.IsKPassOrdered (P : WidthBPInstance) (k : ℕ) : Prop :=
  (splitPasses P.steps).length ≤ k

/-- Splitting an empty step list produces zero passes. -/
@[simp] theorem splitPasses_nil : splitPasses [] = [] := by
  simp only [splitPasses, List.foldl_nil, List.reverse_nil, List.map_nil]

private theorem foldl_splitPassesStep_invariants (acc : List (List WidthBPStep))
    (l : List WidthBPStep) (hne : ∀ c ∈ acc, c ≠ [])
    (hsort : ∀ c ∈ acc, c.reverse.Pairwise fun a b => a.var ≤ b.var) :
    (∀ c ∈ l.foldl splitPassesStep acc, c ≠ []) ∧
    ((l.foldl splitPassesStep acc).reverse.map List.reverse).flatten =
      (acc.reverse.map List.reverse).flatten ++ l ∧
    (∀ c ∈ l.foldl splitPassesStep acc, c.reverse.Pairwise fun a b => a.var ≤ b.var) := by
  induction l generalizing acc with
  | nil => exact ⟨hne, by simp only [List.foldl_nil, List.append_nil], hsort⟩
  | cons st l ih =>
    rw [List.foldl_cons]
    have hstep :
        (∀ c ∈ splitPassesStep acc st, c ≠ []) ∧
        ((splitPassesStep acc st).reverse.map List.reverse).flatten =
          (acc.reverse.map List.reverse).flatten ++ [st] ∧
        (∀ c ∈ splitPassesStep acc st, c.reverse.Pairwise fun a b => a.var ≤ b.var) := by
      rcases acc with _ | ⟨_ | ⟨prev, cur'⟩, rest⟩
      · exact ⟨by simp [splitPassesStep], rfl, by simp [splitPassesStep]⟩
      · exact absurd rfl (hne [] (List.mem_cons_self ..))
      · obtain ⟨_, hne'⟩ := List.forall_mem_cons.1 hne
        obtain ⟨hprev, hsort'⟩ := List.forall_mem_cons.1 hsort
        simp only [splitPassesStep]
        split_ifs with hle
        · refine ⟨List.forall_mem_cons.2 ⟨List.cons_ne_nil _ _, hne'⟩,
            by simp [List.append_assoc], List.forall_mem_cons.2 ⟨?_, hsort'⟩⟩
          rw [List.reverse_cons, List.pairwise_append]
          refine ⟨hprev, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.1 hb]
          rw [List.reverse_cons] at hprev ha
          rcases List.mem_append.1 ha with hac | hap
          · exact ((List.pairwise_append.1 hprev).2.2 a hac prev
              (List.mem_singleton_self _)).trans hle
          · exact List.mem_singleton.1 hap ▸ hle
        · exact ⟨List.forall_mem_cons.2 ⟨List.cons_ne_nil _ _, hne⟩,
            by simp [List.append_assoc], List.forall_mem_cons.2 ⟨by simp, hsort⟩⟩
    obtain ⟨h1, h2, h3⟩ := ih (splitPassesStep acc st) hstep.1 hstep.2.2
    exact ⟨h1, by rw [h2, hstep.2.1, List.append_assoc, List.singleton_append], h3⟩

/-- Flattening `splitPasses steps` recovers `steps` verbatim. -/
theorem flatten_splitPasses (steps : List WidthBPStep) :
    (splitPasses steps).flatten = steps := by
  have h := (foldl_splitPassesStep_invariants [] steps (fun _ h => nomatch h)
    (fun _ h => nomatch h)).2.1
  simpa only [splitPasses, List.reverse_nil, List.map_nil, List.flatten_nil, List.nil_append]
    using h

/-- Every pass produced by `splitPasses` is non-decreasing in the fixed natural variable order. -/
theorem pairwise_of_mem_splitPasses (steps : List WidthBPStep) :
    ∀ pass ∈ splitPasses steps, pass.Pairwise fun a b => a.var ≤ b.var := by
  intro pass hpass
  simp only [splitPasses, List.mem_map, List.mem_reverse] at hpass
  obtain ⟨cur, hcur, rfl⟩ := hpass
  exact (foldl_splitPassesStep_invariants [] steps (fun _ h => nomatch h)
    (fun _ h => nomatch h)).2.2 cur hcur

private def countDescents : List WidthBPStep → ℕ
  | [] | [_] => 0
  | a :: b :: rest => (if a.var ≤ b.var then 0 else 1) + countDescents (b :: rest)

private theorem countDescents_eq_zero_of_pairwise :
    ∀ {l : List WidthBPStep}, (l.Pairwise fun a b => a.var ≤ b.var) → countDescents l = 0
  | [], _ | [_], _ => rfl
  | a :: b :: rest, hl => by
    obtain ⟨hab, hrest⟩ := List.pairwise_cons.1 hl
    simp only [countDescents, hab b (List.mem_cons_self ..), ↓reduceIte, Nat.zero_add]
    exact countDescents_eq_zero_of_pairwise hrest

private theorem countDescents_append_le :
    ∀ (a b : List WidthBPStep), countDescents (a ++ b) ≤ countDescents a + 1 + countDescents b
  | [], _ => by
    simp only [List.nil_append, countDescents]
    omega
  | [_], [] => by
    simp only [List.append_nil, countDescents]
    omega
  | [_], _ :: _ => by
    simp only [List.singleton_append, countDescents]
    split_ifs <;> omega
  | _ :: y :: a', b => by
    have ih := countDescents_append_le (y :: a') b
    simp only [List.cons_append, countDescents] at ih ⊢
    omega

private theorem countDescents_append_singleton :
    ∀ (l : List WidthBPStep) (a st : WidthBPStep),
      countDescents (l ++ [a, st]) =
        countDescents (l ++ [a]) + if a.var ≤ st.var then 0 else 1
  | [], _, _ => by simp only [List.nil_append, countDescents, Nat.add_zero, Nat.zero_add]
  | [_], _, _ => by simp only [List.singleton_append, countDescents, Nat.add_zero]
  | _ :: y :: l', a, st => by
    have ih := countDescents_append_singleton (y :: l') a st
    simp only [List.cons_append, countDescents] at ih ⊢
    rw [ih, Nat.add_assoc]

private theorem length_splitPasses_eq {steps : List WidthBPStep} (hne : steps ≠ []) :
    (splitPasses steps).length = countDescents steps + 1 := by
  have hgen (l : List WidthBPStep) : ∀ last : WidthBPStep,
      ∃ cur rest, (l ++ [last]).foldl splitPassesStep [] = (last :: cur) :: rest ∧
        ((l ++ [last]).foldl splitPassesStep []).length = countDescents (l ++ [last]) + 1 := by
    induction l using List.reverseRecOn with
    | nil => exact fun _ => ⟨[], [], rfl, rfl⟩
    | append_singleton pref a ih =>
      intro last
      obtain ⟨cur, rest, hfold, hlen⟩ := ih a
      rw [hfold] at hlen
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hfold, splitPassesStep,
        show pref ++ [a] ++ [last] = pref ++ [a, last] by simp, countDescents_append_singleton]
      split_ifs with hle
      · exact ⟨a :: cur, rest, rfl, by simpa only [List.length_cons] using hlen⟩
      · exact ⟨[], (a :: cur) :: rest, rfl,
          by simpa only [List.length_cons] using congrArg (· + 1) hlen⟩
  rw [← List.dropLast_append_getLast hne]
  obtain ⟨_, _, _, hlen⟩ := hgen steps.dropLast (steps.getLast hne)
  simpa only [splitPasses, List.length_map, List.length_reverse] using hlen

/-- Exact characterization of `WidthBPInstance.IsKPassOrdered`: `P` is `k`-pass ordered in the
fixed natural variable order iff `P.steps` partitions into at most `k` contiguous
non-decreasing-variable passes. -/
theorem WidthBPInstance.isKPassOrdered_iff_exists_partition (P : WidthBPInstance) (k : ℕ) :
    P.IsKPassOrdered k ↔
      ∃ passes : List (List WidthBPStep),
        passes.length ≤ k ∧ passes.flatten = P.steps ∧
        ∀ pass ∈ passes, pass.Pairwise fun a b => a.var ≤ b.var := by
  refine ⟨fun hk => ⟨splitPasses P.steps, hk, flatten_splitPasses P.steps,
    pairwise_of_mem_splitPasses P.steps⟩, fun ⟨passes, hlen, hflat, hsort⟩ => ?_⟩
  by_cases hemp : P.steps = []
  · simp [WidthBPInstance.IsKPassOrdered, hemp]
  · rw [WidthBPInstance.IsKPassOrdered, length_splitPasses_eq hemp, ← hflat]
    have hdesc (ps : List (List WidthBPStep)) : ps.flatten ≠ [] →
        (∀ p ∈ ps, p.Pairwise fun a b => a.var ≤ b.var) →
        countDescents ps.flatten + 1 ≤ ps.length := by
      induction ps with
      | nil => exact fun h _ => absurd rfl h
      | cons p rest ih =>
        intro _ hps
        have hp0 := countDescents_eq_zero_of_pairwise (hps p (List.mem_cons_self ..))
        by_cases hrf : rest.flatten = []
        · simp only [List.flatten_cons, hrf, List.append_nil, hp0, List.length_cons]
          omega
        · have hih := ih hrf fun q hq => hps q (List.mem_cons_of_mem _ hq)
          have hle := countDescents_append_le p rest.flatten
          simp only [List.flatten_cons, List.length_cons]
          omega
    exact (hdesc passes (hflat ▸ hemp) hsort).trans hlen

/-! #### Boundary witnesses for `splitPasses` and `IsKPassOrdered` -/

-- Empty step list is 0-pass ordered.
private example :
    ({ numInputs := 2, width := 2, startState := 0, acceptStates := [0],
       steps := [] } : WidthBPInstance).IsKPassOrdered 0 := by
  simp [WidthBPInstance.IsKPassOrdered]

-- Consecutive repeated queries to the same variable stay within a single pass.
private example :
    ({ numInputs := 2, width := 2, startState := 0, acceptStates := [1],
       steps := [⟨0, [0, 1], [1, 0]⟩, ⟨0, [1, 0], [0, 1]⟩, ⟨1, [0, 1], [1, 0]⟩] } :
      WidthBPInstance).IsKPassOrdered 1 := by
  dsimp only [WidthBPInstance.IsKPassOrdered]
  decide

-- A strict descent `var = 1` followed by `var = 0` requires 2 passes and fails 1-pass order.
private example :
    let P : WidthBPInstance :=
      { numInputs := 2, width := 2, startState := 0, acceptStates := [1],
        steps := [⟨1, [0, 1], [1, 0]⟩, ⟨0, [1, 0], [0, 1]⟩] }
    P.IsKPassOrdered 2 ∧ ¬ P.IsKPassOrdered 1 := by
  dsimp only [WidthBPInstance.IsKPassOrdered]
  decide

/-! ### Pass splitting helpers -/

private theorem pairwise_getD_splitPasses (steps : List WidthBPStep) (p : ℕ) :
    ((splitPasses steps).getD p []).Pairwise fun a b => a.var ≤ b.var := by
  by_cases hp : p < (splitPasses steps).length
  · rw [List.getD_eq_getElem _ _ hp]
    exact pairwise_of_mem_splitPasses steps _ (List.getElem_mem hp)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact List.Pairwise.nil

private theorem flatten_range_splitPasses {steps : List WidthBPStep} {k : ℕ}
    (hk : (splitPasses steps).length ≤ k) :
    ((List.range k).map fun p => (splitPasses steps).getD p []).flatten = steps := by
  set passes := splitPasses steps
  rw [show List.range k = List.range passes.length ++ (List.range (k - passes.length)).map
      (passes.length + ·) by rw [← List.range_add, Nat.add_sub_cancel' hk],
    List.map_append, List.flatten_append, List.map_getD_range, flatten_splitPasses,
    List.flatten_eq_nil_iff.2 fun l hl => ?_, List.append_nil]
  simp only [List.mem_map] at hl
  rcases hl with ⟨_, ⟨_, _, rfl⟩, rfl⟩
  exact List.getD_eq_default _ _ (by omega)

private theorem pairwise_split_lt_ge (m : ℕ) {l : List WidthBPStep}
    (hl : l.Pairwise fun a b => a.var ≤ b.var) :
    l = l.filter (fun st => decide (st.var < m)) ++ l.filter (fun st => decide (m ≤ st.var)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha_le, hl'⟩ := List.pairwise_cons.1 hl
    simp only [List.filter_cons]
    by_cases hlt : a.var < m
    · simpa [hlt, show ¬ m ≤ a.var by omega] using ih hl'
    · rw [List.filter_eq_nil_iff.2 fun b hb => by
            simpa using Nat.not_lt.2 ((Nat.not_lt.1 hlt).trans (ha_le b hb)),
        List.filter_eq_self.2 fun b hb => by simpa using (Nat.not_lt.1 hlt).trans (ha_le b hb)]
      simp [hlt, show m ≤ a.var by omega]

private theorem sorted_pass_split (n : ℕ) {pass : List WidthBPStep}
    (hsort : pass.Pairwise fun a b => a.var ≤ b.var) :
    pass = (List.range n).flatMap (fun i => pass.filter fun st => st.var == i) ++
      pass.filter fun st => decide (n ≤ st.var) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    conv_lhs => rw [ih]
    congr 1
    have h1 := pairwise_split_lt_ge (n + 1) (l := pass.filter fun st => decide (n ≤ st.var))
      (hsort.sublist List.filter_sublist)
    simp only [List.filter_filter] at h1
    refine h1.trans (congrArg₂ (· ++ ·) (List.filter_congr fun st _ => ?_)
      (List.filter_congr fun st _ => ?_))
    · rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq]
      omega
    · rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      omega

/-! ### Base-`w` tuple encoding and `k`-pass pull-DP exact `#SAT` -/

private theorem foldl_congr_mem {α β : Type*} {f g : β → α → β} {l : List α} {init : β}
    (h : ∀ b, ∀ a ∈ l, f b a = g b a) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, h init a (List.mem_cons_self ..)]
    exact ih fun b x hx => h b x (List.mem_cons_of_mem _ hx)

private theorem sum_range_ite_card_fiber {α : Type*} [Fintype α] {N : ℕ} {code : α → ℕ}
    (hcode : ∀ x, code x < N) (pred : ℕ → Prop) [DecidablePred pred] :
    ∑ u ∈ Finset.range N, (if pred u then #{x : α | code x = u} else 0) =
      #{x : α | pred (code x)} := by
  rw [← Finset.sum_filter, Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, mem_range, true_and, hcode x]

private def passPrefix (passes : List (List WidthBPStep)) (i p : ℕ) : List WidthBPStep :=
  (List.range i).flatMap fun j => (passes.getD p []).filter fun st => st.var == j

private def passBucketStep (w₀ : ℕ) (pass : List WidthBPStep) (i : ℕ) (bit : Bool) (u : ℕ) : ℕ :=
  (pass.filter fun st => st.var == i).foldl (fun s st => st.nextState w₀ bit s) u

private def passTailStep (w₀ n : ℕ) (pass : List WidthBPStep) (u : ℕ) : ℕ :=
  (pass.filter fun st => decide (n ≤ st.var)).foldl (fun s st => st.nextState w₀ false s) u

private def advanceCode (k w : ℕ) (P : WidthBPInstance) (passes : List (List WidthBPStep))
    (i : ℕ) (bit : Bool) (u : ℕ) : ℕ :=
  Nat.ofDigits w (List.ofFn fun p : Fin k =>
    passBucketStep P.width (passes.getD p.val []) i bit (Cslib.Radix.digit w u p.val))

private def tailCode (k w : ℕ) (P : WidthBPInstance) (passes : List (List WidthBPStep))
    (u : ℕ) : ℕ :=
  Nat.ofDigits w (List.ofFn fun p : Fin k =>
    passTailStep P.width P.numInputs (passes.getD p.val []) (Cslib.Radix.digit w u p.val))

private def kPassStartF (w : ℕ) (P : WidthBPInstance) (bnd : ℕ) : ℕ → ℕ
  | 0 => P.startState % P.width
  | p + 1 => Cslib.Radix.digit w bnd p

private def kPassInitCode (k w : ℕ) (P : WidthBPInstance) (bnd : ℕ) : ℕ :=
  Nat.ofDigits w (List.ofFn fun p : Fin k => kPassStartF w P bnd p.val)

private def kPassInitDP (k w : ℕ) (P : WidthBPInstance) (bnd : ℕ) : List ℕ :=
  (List.range (w ^ k)).map fun v => if v == kPassInitCode k w P bnd then 1 else 0

private def kPassDPStep (k w : ℕ) (par : WidthBPInstance × List (List WidthBPStep))
    (st : ℕ × List ℕ) : ℕ × List ℕ :=
  (st.1 + 1, (List.range (w ^ k)).map fun v =>
    ((List.range (w ^ k)).map fun u =>
      (if advanceCode k w par.1 par.2 st.1 false u == v then st.2.getD u 0 else 0) +
      (if advanceCode k w par.1 par.2 st.1 true u == v then st.2.getD u 0 else 0)).sum)

private def kPassFinalize (k w : ℕ) (P : WidthBPInstance) (passes : List (List WidthBPStep))
    (bnd : ℕ) (dp : List ℕ) : ℕ :=
  ((List.range (w ^ k)).map fun u =>
    let u' := tailCode k w P passes u
    let okBnd := (List.range (k - 1)).all fun p =>
      Cslib.Radix.digit w u' p == Cslib.Radix.digit w bnd p
    let okAcc := P.acceptStates.any (· == Cslib.Radix.digit w u' (k - 1))
    if okBnd && okAcc then dp.getD u 0 else 0).sum

private def kPassCountForBnd (k w : ℕ) (P : WidthBPInstance) (passes : List (List WidthBPStep))
    (bnd : ℕ) : ℕ :=
  if (List.range (k - 1)).all (fun p => decide (Cslib.Radix.digit w bnd p < P.width)) then
    kPassFinalize k w P passes bnd
      (((kPassDPStep k w (P, passes))^[P.numInputs] (0, kPassInitDP k w P bnd)).2)
  else 0

private def kPassSatCount (k w : ℕ) (P : WidthBPInstance) : ℕ :=
  if P.width == 0 then 0
  else if k == 0 then
    if P.acceptStates.any (· == P.startState % P.width) then 2 ^ P.numInputs else 0
  else
    let passes := splitPasses P.steps
    ((List.range (w ^ (k - 1))).map fun bnd => kPassCountForBnd k w P passes bnd).sum

private theorem digit_ofDigits_ofFn {w m : ℕ} {f : Fin m → ℕ} (hf : ∀ q, f q < w) (p : Fin m) :
    Cslib.Radix.digit w (Nat.ofDigits w (List.ofFn f)) p.val = f p :=
  (Cslib.Radix.digit_eq_div_pow_mod ..).trans (Nat.ofDigits_ofFn_div_mod f hf p)

private theorem evalSteps_passPrefix_snoc {w₀ i : ℕ} (passes : List (List WidthBPStep))
    (x : BitString i) (bit : Bool) (p s₀ : ℕ) :
    WidthBPInstance.evalSteps w₀ (passPrefix passes (i + 1) p) (Fin.snoc x bit) s₀ =
      passBucketStep w₀ (passes.getD p []) i bit
        (WidthBPInstance.evalSteps w₀ (passPrefix passes i p) x s₀) := by
  rw [passPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
    WidthBPInstance.evalSteps, List.foldl_append]
  have hpref := foldl_congr_mem (l := passPrefix passes i p) (init := s₀)
    (f := fun s st => st.nextState w₀ (WidthBPInstance.evalVar (Fin.snoc x bit) st.var) s)
    (g := fun s st => st.nextState w₀ (WidthBPInstance.evalVar x st.var) s) fun s st hmem => by
      obtain ⟨j, hj, hst⟩ := List.mem_flatMap.1 hmem
      have hlt1 : st.var < i := (beq_iff_eq.1 (List.mem_filter.1 hst).2) ▸ List.mem_range.1 hj
      simp only [WidthBPInstance.evalVar, hlt1, Nat.lt_succ_of_lt hlt1, ↓reduceDIte]
      rw [show (⟨st.var, Nat.lt_succ_of_lt hlt1⟩ : Fin (i + 1)) = Fin.castSucc ⟨st.var, hlt1⟩
        from rfl, Fin.snoc_castSucc]
  rw [← passPrefix, hpref, passBucketStep]
  exact foldl_congr_mem fun s st hmem => by
    have hvar : st.var = i := beq_iff_eq.1 (List.mem_filter.1 hmem).2
    simp only [WidthBPInstance.evalVar, hvar, Nat.lt_succ_self, ↓reduceDIte]
    rw [show (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)) = Fin.last i from rfl, Fin.snoc_last]

private theorem kPassDPStep_spec {k w : ℕ} (P : WidthBPInstance)
    (hwle : P.width ≤ w) (passes : List (List WidthBPStep))
    (startF : ℕ → ℕ) (hstart : ∀ p < k, startF p < P.width) (i : ℕ) :
    let initCode := Nat.ofDigits w (List.ofFn fun p : Fin k => startF p.val)
    let dp0 := (List.range (w ^ k)).map fun v => if v == initCode then 1 else 0
    ((kPassDPStep k w (P, passes))^[i] (0, dp0)).1 = i ∧
    ((kPassDPStep k w (P, passes))^[i] (0, dp0)).2.length = w ^ k ∧
    ∀ v < w ^ k,
      ((kPassDPStep k w (P, passes))^[i] (0, dp0)).2.getD v 0 =
        #{x : BitString i |
          Nat.ofDigits w (List.ofFn fun p : Fin k =>
            WidthBPInstance.evalSteps P.width (passPrefix passes i p.val) x (startF p.val)) =
              v} := by
  intro initCode dp0
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, dp0, List.length_map, List.length_range, true_and]
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hv),
      List.getElem_map, List.getElem_range]
    simp only [passPrefix, List.range_zero, List.flatMap_nil, WidthBPInstance.evalSteps,
      List.foldl_nil]
    by_cases hv0 : v = initCode <;> simp [hv0, initCode, Ne.symm]
  | succ i ih =>
    obtain ⟨hidx, _, hdp⟩ := ih
    rw [Function.iterate_succ_apply']
    set st := (kPassDPStep k w (P, passes))^[i] (0, dp0)
    simp only [kPassDPStep, hidx, List.length_map, List.length_range, true_and]
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hv),
      List.getElem_map, List.getElem_range]
    let codeI (x : BitString i) : ℕ := Nat.ofDigits w (List.ofFn fun p : Fin k =>
      WidthBPInstance.evalSteps P.width (passPrefix passes i p.val) x (startF p.val))
    have hdig_lt (x : BitString i) (p : Fin k) :
        WidthBPInstance.evalSteps P.width (passPrefix passes i p.val) x (startF p.val) < w :=
      (WidthBPStep.foldl_nextState_lt _ _ (hstart p.val p.isLt)).trans_le hwle
    have hsnoc (x : BitString i) (bit : Bool) :
        Nat.ofDigits w (List.ofFn fun p : Fin k =>
          WidthBPInstance.evalSteps P.width (passPrefix passes (i + 1) p.val)
            (Fin.snoc x bit) (startF p.val)) = advanceCode k w P passes i bit (codeI x) :=
      congrArg (Nat.ofDigits w) (List.ofFn_inj.2 (funext fun p => by
        rw [evalSteps_passPrefix_snoc, digit_ofDigits_ofFn (hdig_lt x) p]))
    have hbit (bit : Bool) :
        ∑ u ∈ Finset.range (w ^ k),
          (if (advanceCode k w P passes i bit u == v) = true then st.2.getD u 0 else 0) =
        ∑ x : BitString i, if advanceCode k w P passes i bit (codeI x) = v then 1 else 0 := by
      rw [sum_congr rfl fun u hu => by rw [hdp u (mem_range.1 hu)],
        sum_range_ite_card_fiber fun x => Nat.ofDigits_ofFn_lt _ (hdig_lt x), Finset.card_filter]
      simp only [beq_iff_eq, codeI]
    rw [List.sum_map_range_eq_sum_range, sum_add_distrib, hbit false, hbit true, add_comm,
      ← Fintype.sum_bool (f := fun b =>
        ∑ x : BitString i, if advanceCode k w P passes i b (codeI x) = v then 1 else 0),
      Finset.card_filter, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      { toFun := fun p : Bool × BitString i => Fin.snoc p.2 p.1
        invFun := fun x' : BitString (i + 1) => (x' (Fin.last i), Fin.init x')
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := Fin.snoc_init_self } _ _ fun ⟨_, _⟩ => by simp [hsnoc]

private theorem evalSteps_pass_eq_tail {P : WidthBPInstance} (p : ℕ) (x : BitString P.numInputs)
    (s : ℕ) :
    WidthBPInstance.evalSteps P.width ((splitPasses P.steps).getD p []) x s =
      passTailStep P.width P.numInputs ((splitPasses P.steps).getD p [])
        (WidthBPInstance.evalSteps P.width
          (passPrefix (splitPasses P.steps) P.numInputs p) x s) := by
  conv_lhs => rw [sorted_pass_split P.numInputs (pairwise_getD_splitPasses P.steps p)]
  rw [WidthBPInstance.evalSteps, List.foldl_append]
  exact foldl_congr_mem fun _ st hmem => by
    have hge : P.numInputs ≤ st.var := of_decide_eq_true (List.mem_filter.1 hmem).2
    simp only [WidthBPInstance.evalVar, show ¬ st.var < P.numInputs by omega, ↓reduceDIte]

private theorem steps_eq_nil_of_isKPassOrdered_zero {P : WidthBPInstance}
    (hk : P.IsKPassOrdered 0) : P.steps = [] := by
  rw [← flatten_splitPasses P.steps, List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hk),
    List.flatten_nil]

private def passesPrefixEval (P : WidthBPInstance) (x : BitString P.numInputs) (r : ℕ) : ℕ :=
  WidthBPInstance.evalSteps P.width
    (((List.range r).map fun q => (splitPasses P.steps).getD q []).flatten) x
    (P.startState % P.width)

private theorem passesPrefixEval_succ (P : WidthBPInstance) (x : BitString P.numInputs) (r : ℕ) :
    passesPrefixEval P x (r + 1) =
      WidthBPInstance.evalSteps P.width ((splitPasses P.steps).getD r []) x
        (passesPrefixEval P x r) := by
  simp only [passesPrefixEval, List.range_succ, List.map_append, List.map_singleton,
    List.flatten_append, List.flatten_singleton, WidthBPInstance.evalSteps, List.foldl_append]

private theorem passesPrefixEval_eq_of_boundary {m : ℕ} (P : WidthBPInstance)
    (x : BitString P.numInputs) (g : ℕ → ℕ) (hg0 : g 0 = P.startState % P.width)
    (hstep : ∀ p < m,
      WidthBPInstance.evalSteps P.width ((splitPasses P.steps).getD p []) x (g p) = g (p + 1)) :
    ∀ p ≤ m, passesPrefixEval P x p = g p := by
  intro p hp
  induction p with
  | zero => simpa [passesPrefixEval, WidthBPInstance.evalSteps] using hg0.symm
  | succ p ih => rw [passesPrefixEval_succ, ih (by omega), hstep p (by omega)]

private theorem eval_eq_of_isKPassOrdered {k : ℕ} {P : WidthBPInstance} (hw0 : P.width ≠ 0)
    (hk : P.IsKPassOrdered k) (x : BitString P.numInputs) :
    P.eval x = P.acceptStates.any (· == passesPrefixEval P x k) := by
  rw [WidthBPInstance.eval, ite_eq_right hw0, passesPrefixEval, flatten_range_splitPasses hk]

private theorem kPassCountForBnd_eq {k w : ℕ} {P : WidthBPInstance}
    (hw0 : P.width ≠ 0) (hwle : P.width ≤ w) (hk0 : k ≠ 0) (hk : P.IsKPassOrdered k)
    {bnd : ℕ} (hbnd : bnd < w ^ (k - 1)) :
    let bndCodeOf (x : BitString P.numInputs) : ℕ :=
      Nat.ofDigits w (List.ofFn fun p : Fin (k - 1) => passesPrefixEval P x (p.val + 1))
    kPassCountForBnd k w P (splitPasses P.steps) bnd =
      #{x ∈ univ.filter (fun x : BitString P.numInputs => P.eval x = true) |
        bndCodeOf x = bnd} := by
  intro bndCodeOf
  have hw1 : 1 ≤ P.width := Nat.pos_of_ne_zero hw0
  set passes := splitPasses P.steps
  have hbnd_lt (x : BitString P.numInputs) (p : ℕ) : passesPrefixEval P x p < P.width :=
    WidthBPStep.foldl_nextState_lt _ _ (Nat.mod_lt _ hw1)
  have hdig_bnd (x : BitString P.numInputs) (p : Fin (k - 1)) :=
    digit_ofDigits_ofFn (fun q : Fin (k - 1) => (hbnd_lt x (q.val + 1)).trans_le hwle) p
  rw [Finset.filter_filter, kPassCountForBnd]
  by_cases hvalid :
      (List.range (k - 1)).all fun p => decide (Cslib.Radix.digit w bnd p < P.width)
  · rw [ite_eq_left hvalid]
    have hstart : ∀ p < k, kPassStartF w P bnd p < P.width
      | 0, _ => Nat.mod_lt _ hw1
      | p + 1, hp => of_decide_eq_true (List.all_eq_true.1 hvalid p (List.mem_range.2 (by omega)))
    let prefCode (x : BitString P.numInputs) : ℕ := Nat.ofDigits w (List.ofFn fun p : Fin k =>
      WidthBPInstance.evalSteps P.width (passPrefix passes P.numInputs p.val) x
        (kPassStartF w P bnd p.val))
    have hlt_all (x : BitString P.numInputs) (q : Fin k) :
        WidthBPInstance.evalSteps P.width (passPrefix passes P.numInputs q.val) x
          (kPassStartF w P bnd q.val) < P.width :=
      WidthBPStep.foldl_nextState_lt _ _ (hstart q.val q.isLt)
    have htail_eq (x : BitString P.numInputs) (p : Fin k) :
        Cslib.Radix.digit w (tailCode k w P passes (prefCode x)) p.val =
          WidthBPInstance.evalSteps P.width (passes.getD p.val []) x
            (kPassStartF w P bnd p.val) := by
      have hdec (q : Fin k) := digit_ofDigits_ofFn (fun r => (hlt_all x r).trans_le hwle) q
      rw [tailCode, digit_ofDigits_ofFn (fun q => show passTailStep .. < w from
          (WidthBPStep.foldl_nextState_lt _ _ (hdec q ▸ hlt_all x q)).trans_le hwle) p,
        hdec p, ← evalSteps_pass_eq_tail]
    have hdp : ∀ u < w ^ k,
        ((kPassDPStep k w (P, passes))^[P.numInputs] (0, kPassInitDP k w P bnd)).2.getD u 0 =
          #{x : BitString P.numInputs | prefCode x = u} :=
      (kPassDPStep_spec P hwle passes (kPassStartF w P bnd) hstart P.numInputs).2.2
    dsimp only [kPassFinalize]
    rw [List.sum_map_range_eq_sum_range,
      sum_congr rfl fun u hu => by rw [hdp u (mem_range.1 hu)],
      sum_range_ite_card_fiber (code := prefCode)
        (fun x => Nat.ofDigits_ofFn_lt _ fun p => (hlt_all x p).trans_le hwle)]
    refine congrArg Finset.card (Finset.ext fun x => ?_)
    simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have heq := passesPrefixEval_eq_of_boundary (m := k - 1) P x (kPassStartF w P bnd) rfl
        fun p hp => htail_eq x ⟨p, by omega⟩ ▸
          beq_iff_eq.1 (List.all_eq_true.1 h1 p (List.mem_range.2 hp))
      refine ⟨?_, ?_⟩
      · rw [eval_eq_of_isKPassOrdered hw0 hk, show k = (k - 1) + 1 by omega, passesPrefixEval_succ,
          heq (k - 1) le_rfl, ← htail_eq x ⟨k - 1, by omega⟩]
        exact h2
      · refine (congrArg (Nat.ofDigits w) (List.ofFn_inj.2 (funext fun p =>
          heq (p.val + 1) p.isLt))).trans ?_
        simp only [Nat.ofDigits_ofFn_eq_sum, kPassStartF]
        rw [Fin.sum_univ_eq_sum_range (fun p => Cslib.Radix.digit w bnd p * w ^ p)]
        simpa only [Nat.mul_comm, Nat.mod_eq_of_lt hbnd] using
          Cslib.Radix.sum_digit_mul_pow w bnd (k - 1)
    · subst h2
      have hstart_bnd : ∀ p < k, kPassStartF w P (bndCodeOf x) p = passesPrefixEval P x p
        | 0, _ => rfl
        | p + 1, hp => hdig_bnd x ⟨p, by omega⟩
      have htail_pref (p : Fin k) :
          Cslib.Radix.digit w (tailCode k w P passes (prefCode x)) p.val =
            passesPrefixEval P x (p.val + 1) := by
        rw [htail_eq x p, hstart_bnd p.val p.isLt, ← passesPrefixEval_succ]
      refine ⟨List.all_eq_true.2 fun p hp =>
          beq_iff_eq.2 ((htail_pref ⟨p, (List.mem_range.1 hp).trans_le (Nat.sub_le k 1)⟩).trans
            (hdig_bnd x ⟨p, List.mem_range.1 hp⟩).symm),
        ?_⟩
      rw [htail_pref ⟨k - 1, by omega⟩, show k - 1 + 1 = k by omega,
        ← eval_eq_of_isKPassOrdered hw0 hk]
      exact h1
  · rw [ite_eq_right hvalid]
    refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ h => hvalid ?_)).symm
    exact List.all_eq_true.2 fun p hp =>
      decide_eq_true (h.2 ▸ hdig_bnd x ⟨p, List.mem_range.1 hp⟩ ▸ hbnd_lt x (p + 1))

private theorem kPassSatCount_eq_satCount {k w : ℕ} {P : WidthBPInstance}
    (hwle : P.width ≤ w) (hk : P.IsKPassOrdered k) :
    kPassSatCount k w P = P.satCount := by
  unfold kPassSatCount
  by_cases hw0 : P.width = 0
  · simp [hw0, WidthBPInstance.satCount, WidthBPInstance.eval]
  · have hw1 : 1 ≤ P.width := Nat.pos_of_ne_zero hw0
    rw [ite_eq_right (by simpa only [beq_iff_eq] using hw0)]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ↓reduceIte, WidthBPInstance.satCount, WidthBPInstance.eval,
        hw0, steps_eq_nil_of_isKPassOrdered_zero hk, WidthBPInstance.evalSteps, List.foldl_nil]
      by_cases hacc : P.acceptStates.any (· == P.startState % P.width) <;> simp [hacc]
    · rw [ite_eq_right (by simpa only [beq_iff_eq] using hk0), List.sum_map_range_eq_sum_range,
        sum_congr rfl fun bnd hb => kPassCountForBnd_eq hw0 hwle hk0 hk (mem_range.1 hb),
        ← Finset.card_eq_sum_card_fiberwise
          (f := fun x : BitString P.numInputs =>
            Nat.ofDigits w (List.ofFn fun p : Fin (k - 1) => passesPrefixEval P x (p.val + 1)))
          fun _ _ => mem_range.2 (Nat.ofDigits_ofFn_lt _ fun _ =>
            (WidthBPStep.foldl_nextState_lt _ _ (Nat.mod_lt _ hw1)).trans_le hwle)]
      rfl

/-! #### Polynomial-time computability of `kPassSatCount` -/

private theorem computableInPolyTime_splitPassesStep :
    ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep => splitPassesStep p.1 p.2)
      (encProd (encList (encList encWidthBPStep)) encWidthBPStep)
      (encList (encList encWidthBPStep)) := by
  let encL2 := encList (encList encWidthBPStep)
  have hle : ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep =>
        decide (((p.1.headD []).headD default).var ≤ p.2.var))
      (encProd encL2 encWidthBPStep) encBool :=
    ComputableInPolyTime.binary_le' (by polytime) (by polytime)
  have hfn : ComputableInPolyTime
      (fun p : List (List WidthBPStep) × WidthBPStep =>
        if p.1.isEmpty then [[p.2]]
        else if (p.1.headD []).isEmpty then [[p.2]]
        else if ((p.1.headD []).headD default).var ≤ p.2.var then
          (p.2 :: p.1.headD []) :: p.1.tail
        else [p.2] :: p.1) (encProd encL2 encWidthBPStep) encL2 := by polytime
  exact hfn.of_enc_eq fun ⟨acc, st⟩ => congrArg encL2 <| by
    rcases acc with _ | ⟨_ | ⟨prev, cur'⟩, rest⟩
    · rfl
    · rfl
    · simp only [splitPassesStep, List.isEmpty_cons, List.headD_cons, List.tail_cons,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hcmp : prev.var ≤ st.var <;> simp only [hcmp, ↓reduceIte]

private theorem computableInPolyTime_splitPasses :
    ComputableInPolyTime splitPasses (encList encWidthBPStep)
      (encList (encList encWidthBPStep)) := by
  have hfold : ComputableInPolyTime
      (fun l : List WidthBPStep => l.foldl splitPassesStep [])
      (encList encWidthBPStep) (encList (encList encWidthBPStep)) := by
    have hrev := computableInPolyTime_splitPassesStep
    refine ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encWidthBPStep)
      (encL := encList encWidthBPStep) (encB := encList (encList encWidthBPStep)) (encP := encBool)
      (par := fun _ => false) (list := id) (init := fun _ => [])
      (step := fun _ acc st => splitPassesStep acc st)
      (by polytime) (by polytime) (by polytime) (by polytime)
      (growth := fun l => 4 * (encList encWidthBPStep l).length + 8) (by growth_poly)
      fun l acc st hst => ?_
    have hst_len : (encWidthBPStep st).length ≤ (encList encWidthBPStep l).length :=
      length_le_encList_of_mem encWidthBPStep hst
    rcases acc with _ | ⟨_ | _, _⟩
    · enc_len [splitPassesStep]
    · enc_len [splitPassesStep]
    · simp only [splitPassesStep]
      split_ifs <;> enc_len
  polytime [splitPasses]

private theorem computableInPolyTime_nextState :
    ComputableInPolyTime
      (fun q : ((ℕ × Bool) × ℕ) × WidthBPStep => q.2.nextState q.1.1.1 q.1.1.2 q.1.2)
      (encProd (encProd (encProd encUnary encBool) encNat) encWidthBPStep) encNat := by
  have hget : ComputableInPolyTime
      (fun q : ((ℕ × Bool) × ℕ) × WidthBPStep =>
        (if q.1.1.2 then q.2.mapTrue else q.2.mapFalse).getD q.1.2 0)
      (encProd (encProd (encProd encUnary encBool) encNat) encWidthBPStep) encNat :=
    ComputableInPolyTime.listGetD_binary 0 (by polytime) (by polytime)
  unfold WidthBPStep.nextState
  polytime

private theorem length_encNat_foldl_nextState_le {w : ℕ} {bit : Bool} {steps l : List WidthBPStep}
    (hl : ∀ st ∈ l, st ∈ steps) {u₀ : ℕ} {j : ℕ} :
    (encNat ((l.take j).foldl (fun s st => st.nextState w bit s) u₀)).length ≤
      (encList encWidthBPStep steps).length + (encNat u₀).length := by
  by_cases hemp : l.take j = []
  · simp [hemp]
  · set pref := l.take j
    rw [← List.dropLast_append_getLast hemp, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := pref.getLast hemp
    have hmem_len := length_le_encList_of_mem encWidthBPStep
      (hl st (List.mem_of_mem_take (List.getLast_mem hemp)))
    set s := pref.dropLast.foldl (fun u x => x.nextState w bit u) u₀
    set tbl := if bit then st.mapTrue else st.mapFalse
    have htbl_le : (encList encNat tbl).length ≤ (encWidthBPStep st).length := by
      cases bit <;>
        [exact encWidthBPStep_mapFalse_length_le st; exact encWidthBPStep_mapTrue_length_le st]
    have hget_le : (encNat (st.nextState w bit s)).length ≤ (encWidthBPStep st).length := by
      change (encNat (tbl.getD s 0 % w)).length ≤ (encWidthBPStep st).length
      rw [length_encNat_eq_size]
      refine (Nat.size_le_size (Nat.mod_le _ _)).trans ?_
      by_cases hs : s < tbl.length
      · rw [← length_encNat_eq_size, List.getD_eq_getElem _ _ hs]
        exact (length_le_encList_of_mem encNat (List.getElem_mem hs)).trans htbl_le
      · rw [List.getD_eq_default _ _ (Nat.not_lt.1 hs), Nat.size_zero]
        exact Nat.zero_le _
    omega

private theorem computableInPolyTime_foldl_nextState_filter {α : Type} {encA : α ↪ List Bool}
    (wOf : α → ℕ) (stepsOf subOf : α → List WidthBPStep) (bit : Bool) (u_const : ℕ)
    (hw : ComputableInPolyTime wOf encA encUnary)
    (hsub : ComputableInPolyTime subOf encA (encList encWidthBPStep))
    (hmem : ∀ q, ∀ st ∈ subOf q, st ∈ stepsOf q)
    (hsteps_len : ∀ q, (encList encWidthBPStep (stepsOf q)).length ≤ (encA q).length) :
    ComputableInPolyTime
      (fun q => (subOf q).foldl (fun s st => st.nextState (wOf q) bit s) u_const)
      encA encNat :=
  ComputableInPolyTime.foldlWith (encA := encWidthBPStep) (encB := encNat)
    (encL := encList encWidthBPStep) (encP := encProd encUnary encBool)
    (par := fun q => (wOf q, bit)) (list := subOf) (init := fun _ => u_const)
    (step := fun p s st => st.nextState p.1 p.2 s)
    (by polytime) hsub (by polytime) computableInPolyTime_nextState
    (B := fun q => (encA q).length + (encNat u_const).length) (by growth_poly) fun q _ _ =>
      (length_encNat_foldl_nextState_le (hmem q)).trans (Nat.add_le_add_right (hsteps_len q) _)

private theorem computableInPolyTime_passBucketStep (u_const : ℕ) (bit : Bool) :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × List WidthBPStep) × ℕ =>
        passBucketStep q.1.1.width q.1.2 q.2 bit u_const)
      (encProd (encProd encWidthBPInstance (encList encWidthBPStep)) encUnary) encNat :=
  computableInPolyTime_foldl_nextState_filter
    (encA := encProd (encProd encWidthBPInstance (encList encWidthBPStep)) encUnary)
    (fun q => q.1.1.width) (fun q => q.1.2)
    (fun q => q.1.2.filter fun st => st.var == q.2) bit u_const
    (by polytime) (by polytime) (fun _ _ h => (List.mem_filter.1 h).1) fun _ => by enc_len

private theorem computableInPolyTime_passTailStep (u_const : ℕ) :
    ComputableInPolyTime
      (fun q : WidthBPInstance × List WidthBPStep =>
        passTailStep q.1.width q.1.numInputs q.2 u_const)
      (encProd encWidthBPInstance (encList encWidthBPStep)) encNat :=
  computableInPolyTime_foldl_nextState_filter
    (encA := encProd encWidthBPInstance (encList encWidthBPStep))
    (fun q => q.1.width) (fun q => q.2)
    (fun q => q.2.filter fun st => decide (q.1.numInputs ≤ st.var)) false u_const
    (by polytime)
    (ComputableInPolyTime.filterWithInput (by polytime)
      (ComputableInPolyTime.binary_le' (by polytime) (by polytime)))
    (fun _ _ h => (List.mem_filter.1 h).1) fun _ => by enc_len

private theorem computableInPolyTime_ofDigits_ofFn (w : ℕ) {α : Type} {encA : α ↪ List Bool} :
    ∀ (m : ℕ) (f : α → Fin m → ℕ),
      (∀ p : Fin m, ComputableInPolyTime (fun x => f x p) encA encNat) →
      ComputableInPolyTime (fun x => Nat.ofDigits w (List.ofFn (f x))) encA encNat
  | 0, _, _ => by
    simp only [List.ofFn_zero, Nat.ofDigits_nil]
    polytime
  | m + 1, f, hf => by
    have h0 := hf 0
    have hrest := computableInPolyTime_ofDigits_ofFn w m (fun x p => f x p.succ) fun p => hf p.succ
    rw [show (fun x => Nat.ofDigits w (List.ofFn (f x))) =
      fun x => f x 0 + w * Nat.ofDigits w (List.ofFn fun p => f x p.succ) from
      funext fun x => Nat.ofDigits_ofFn_succ w (f x)]
    polytime

private theorem computableInPolyTime_advanceCode (k w : ℕ) (bit : Bool) (u : ℕ) :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × ℕ =>
        advanceCode k w q.1.1 q.1.2 q.2 bit u)
      (encProd (encProd encWidthBPInstance (encList (encList encWidthBPStep))) encUnary)
      encNat :=
  computableInPolyTime_ofDigits_ofFn w k _ fun p => by
    have hstep := computableInPolyTime_passBucketStep (Cslib.Radix.digit w u p.val) bit
    polytime

private theorem computableInPolyTime_tailCode (k w u : ℕ) :
    ComputableInPolyTime
      (fun q : WidthBPInstance × List (List WidthBPStep) => tailCode k w q.1 q.2 u)
      (encProd encWidthBPInstance (encList (encList encWidthBPStep))) encNat :=
  computableInPolyTime_ofDigits_ofFn w k _ fun p => by
    have hstep := computableInPolyTime_passTailStep (Cslib.Radix.digit w u p.val)
    polytime

private theorem computableInPolyTime_kPassDPStep (k w : ℕ) :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × (ℕ × List ℕ) =>
        kPassDPStep k w q.1 q.2)
      (encProd (encProd encWidthBPInstance (encList (encList encWidthBPStep)))
        (encProd encUnary (encList encNat)))
      (encProd encUnary (encList encNat)) := by
  let encQ := encProd (encProd encWidthBPInstance (encList (encList encWidthBPStep)))
    (encProd encUnary (encList encNat))
  have h2 : ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × (ℕ × List ℕ) =>
        (kPassDPStep k w q.1 q.2).2) encQ (encList encNat) :=
    ComputableInPolyTime.mapConst (List.range (w ^ k)) fun v _ =>
      ComputableInPolyTime.binary_sum.comp
        (ComputableInPolyTime.mapConst (List.range (w ^ k)) fun u _ => by
          have hadvF := computableInPolyTime_advanceCode k w false u
          have hadvT := computableInPolyTime_advanceCode k w true u
          polytime)
  unfold kPassDPStep at h2 ⊢
  polytime

private theorem kPassDPStep_sum_le (k w : ℕ) (par : WidthBPInstance × List (List WidthBPStep))
    {st : ℕ × List ℕ} (hlen : st.2.length = w ^ k) :
    (kPassDPStep k w par st).2.length = w ^ k ∧
    (kPassDPStep k w par st).2.sum ≤ 2 * st.2.sum := by
  simp only [kPassDPStep, List.length_map, List.length_range, true_and]
  have hite (a c : ℕ) : ∑ v ∈ Finset.range (w ^ k), (if a == v then c else 0) ≤ c := by
    simp only [beq_iff_eq, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs <;> omega
  rw [List.sum_map_range_eq_sum_range]
  simp_rw [List.sum_map_range_eq_sum_range]
  rw [Finset.sum_comm]
  refine (sum_le_sum (g := fun u => 2 * st.2.getD u 0) fun u _ => ?_).trans_eq
    (by rw [← mul_sum, ← List.sum_map_range_eq_sum_range, ← hlen, List.map_getD_range])
  rw [sum_add_distrib]
  have hF := hite (advanceCode k w par.1 par.2 st.1 false u) (st.2.getD u 0)
  have hT := hite (advanceCode k w par.1 par.2 st.1 true u) (st.2.getD u 0)
  omega

private theorem computableInPolyTime_kPassFinalize (k w bnd : ℕ) :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × List ℕ =>
        kPassFinalize k w q.1.1 q.1.2 bnd q.2)
      (encProd (encProd encWidthBPInstance (encList (encList encWidthBPStep))) (encList encNat))
      encNat := by
  let encP := encProd encWidthBPInstance (encList (encList encWidthBPStep))
  let encQ := encProd encP (encList encNat)
  unfold kPassFinalize
  refine ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapConst (List.range (w ^ k)) fun u _ => ?_)
  have hu' := (computableInPolyTime_tailCode k w u).comp
    (ComputableInPolyTime.fst encP (encList encNat))
  have hdig (p : ℕ) : ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × List ℕ =>
        Cslib.Radix.digit w (tailCode k w q.1.1 q.1.2 u) p) encQ encNat := by
    simp_rw [Cslib.Radix.digit_eq_div_pow_mod]
    polytime
  have hokBnd := ComputableInPolyTime.allConst (List.range (k - 1)) fun p _ =>
    ComputableInPolyTime.beq (hdig p) (by polytime)
  have hokAcc : ComputableInPolyTime
      (fun q : (WidthBPInstance × List (List WidthBPStep)) × List ℕ =>
        q.1.1.acceptStates.any
          (· == Cslib.Radix.digit w (tailCode k w q.1.1 q.1.2 u) (k - 1)))
      encQ encBool :=
    ComputableInPolyTime.anyWithInput (by polytime)
      (ComputableInPolyTime.beq (by polytime) ((hdig (k - 1)).comp (ComputableInPolyTime.fst _ _)))
  polytime

private theorem computableInPolyTime_kPassCountForBnd (k w bnd : ℕ) :
    ComputableInPolyTime
      (fun P : WidthBPInstance => kPassCountForBnd k w P (splitPasses P.steps) bnd)
      encWidthBPInstance encNat := by
  have hs := computableInPolyTime_splitPasses
  have hvalid := ComputableInPolyTime.allConst (List.range (k - 1)) fun p _ =>
    (by polytime : ComputableInPolyTime
      (fun P : WidthBPInstance => decide (Cslib.Radix.digit w bnd p < P.width))
      encWidthBPInstance encBool)
  have hinitCode : ComputableInPolyTime (fun P : WidthBPInstance => kPassInitCode k w P bnd)
      encWidthBPInstance encNat :=
    computableInPolyTime_ofDigits_ofFn w k _ fun p => by
      rcases p with ⟨_ | p, _⟩ <;> dsimp only [kPassStartF] <;> polytime
  have hdp0 : ComputableInPolyTime (fun P : WidthBPInstance => kPassInitDP k w P bnd)
      encWidthBPInstance (encList encNat) :=
    ComputableInPolyTime.mapConst (List.range (w ^ k)) fun _ _ =>
      (ComputableInPolyTime.beq (by polytime) hinitCode).ite (by polytime) (by polytime)
  have hiter : ComputableInPolyTime
      (fun P : WidthBPInstance =>
        (kPassDPStep k w (P, splitPasses P.steps))^[P.numInputs] (0, kPassInitDP k w P bnd))
      encWidthBPInstance (encProd encUnary (encList encNat)) := by
    have h_n : ComputableInPolyTime (fun P : WidthBPInstance => P.numInputs)
        encWidthBPInstance encUnary := by polytime
    refine ComputableInPolyTime.iterateWith (by polytime) h_n (by polytime)
      (computableInPolyTime_kPassDPStep k w)
      (bound := fun P => 2 * P.numInputs + 1 + w ^ k * (2 * (P.numInputs + 1) + 1))
      (by growth_poly [h_n]) fun P i hi => ?_
    have hinv (j : ℕ) :
        let st := (kPassDPStep k w (P, splitPasses P.steps))^[j] (0, kPassInitDP k w P bnd)
        st.1 = j ∧ st.2.length = w ^ k ∧ st.2.sum ≤ 2 ^ j := by
      induction j with
      | zero =>
        simp only [Function.iterate_zero, id_eq, kPassInitDP, List.length_map, List.length_range,
          pow_zero, true_and, List.sum_map_range_eq_sum_range, beq_iff_eq, Finset.sum_ite_eq',
          Finset.mem_range]
        split_ifs <;> omega
      | succ j ihj =>
        rw [Function.iterate_succ_apply']
        obtain ⟨hl, hs'⟩ := kPassDPStep_sum_le k w (P, splitPasses P.steps) ihj.2.1
        exact ⟨by simp only [kPassDPStep, ihj.1], hl,
          hs'.trans ((Nat.mul_le_mul_left 2 ihj.2.2).trans_eq (pow_succ' 2 j).symm)⟩
    obtain ⟨h1, h2, hsum⟩ := hinv i
    have hlist_bd := h2 ▸ length_encList_le encNat (b := P.numInputs + 1)
      ((kPassDPStep k w (P, splitPasses P.steps))^[i] (0, kPassInitDP k w P bnd)).2 fun a ha => by
        rw [length_encNat_eq_size]
        have := Nat.size_le.2 (((List.le_sum_of_mem ha).trans hsum).trans_lt
          (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self i)))
        omega
    enc_len [h1]
  have hfin := computableInPolyTime_kPassFinalize k w bnd
  unfold kPassCountForBnd
  polytime

private theorem computableInPolyTime_kPassSatCount (k w : ℕ) :
    ComputableInPolyTime (kPassSatCount k w) encWidthBPInstance encNat := by
  unfold kPassSatCount
  by_cases hk : k = 0
  · subst hk
    simp only [beq_self_eq_true, ↓reduceIte]
    have hacc0 : ComputableInPolyTime
        (fun P : WidthBPInstance => P.acceptStates.any (· == P.startState % P.width))
        encWidthBPInstance encBool :=
      ComputableInPolyTime.anyWithInput (by polytime)
        (ComputableInPolyTime.beq (by polytime) (by polytime))
    exact (ComputableInPolyTime.beq (by polytime) (by polytime)).ite (by polytime)
      (hacc0.ite (by polytime) (by polytime))
  · simp only [beq_eq_false_iff_ne.2 hk, Bool.false_eq_true, ↓reduceIte]
    have hbrK := ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapConst (List.range (w ^ (k - 1))) fun bnd _ =>
        computableInPolyTime_kPassCountForBnd k w bnd)
    polytime

/-- **Native `MultiTapeTM` polynomial-time exact `#SAT` for fixed-order `k`-pass width-`w`
branching programs**: for every fixed pass count `k` and width bound `w`, one polynomial-time
multi-tape Turing machine computes `P.satCount` on every `WidthBPInstance` with `P.width ≤ w` that
is `k`-pass ordered in the fixed natural variable order `0 ≤ 1 ≤ …` (allowing consecutive repeated
queries to the same variable). -/
theorem exists_kPassOBDD_polyTime_sharpSatCounter (k w : ℕ) :
    ∃ cnt : WidthBPInstance → ℕ,
      ComputableInPolyTime cnt encWidthBPInstance encNat ∧
      ∀ P, P.width ≤ w → P.IsKPassOrdered k → cnt P = P.satCount :=
  ⟨kPassSatCount k w, computableInPolyTime_kPassSatCount k w,
    fun _ hw hk => kPassSatCount_eq_satCount hw hk⟩

/-! ### Monochromatic rectangle cover and `dotProduct` width lower bound -/

private theorem evalVar_cast_append {N m : ℕ} (hN : N = m + m) (x y : BitString m) (v : ℕ) :
    WidthBPInstance.evalVar (hN ▸ Fin.append x y) v =
      if v < m then WidthBPInstance.evalVar x v else WidthBPInstance.evalVar y (v - m) := by
  subst hN
  by_cases hlt : v < m
  · simp only [hlt, Nat.lt_add_right m hlt, ↓reduceIte, WidthBPInstance.evalVar, ↓reduceDIte]
    exact Fin.append_left x y ⟨v, hlt⟩
  · by_cases h1 : v < m + m
    · simp only [hlt, ↓reduceIte, WidthBPInstance.evalVar, h1, show v - m < m by omega, ↓reduceDIte]
      rw [show (⟨v, h1⟩ : Fin (m + m)) = Fin.natAdd m ⟨v - m, by omega⟩ from
          Fin.ext (Nat.add_sub_of_le (Nat.not_lt.1 hlt)).symm, Fin.append_right]
    · simp only [hlt, ↓reduceIte, WidthBPInstance.evalVar, h1,
        show ¬ v - m < m by omega, ↓reduceDIte]

/-- **Monochromatic rectangle cover for fixed-order `k`-pass width-`w` branching programs**: any
`P : WidthBPInstance` on `m + m` inputs that is `k`-pass ordered in the fixed natural variable order
`0 ≤ 1 ≤ …` admits a cover of `BitString m × BitString m` by at most `1` monochromatic rectangle
when `k = 0` and at most `2 * (max 1 P.width) ^ (2 * k - 1)` monochromatic rectangles when `k ≥ 1`
(sending only the 1-bit acceptance outcome on the final pass `k - 1`). -/
theorem WidthBPInstance.exists_monochromatic_rectangle_cover_of_isKPassOrdered {m k : ℕ}
    (P : WidthBPInstance) (hn : P.numInputs = m + m) (hk : P.IsKPassOrdered k) :
    ∃ (ι : Type) (_ : Fintype ι) (A B : ι → Finset (BitString m)) (c : ι → Bool),
      Fintype.card ι ≤ (if k = 0 then 1 else 2 * (max 1 P.width) ^ (2 * k - 1)) ∧
      (∀ x y : BitString m, ∃ i, x ∈ A i ∧ y ∈ B i) ∧
      (∀ i, ∀ x ∈ A i, ∀ y ∈ B i, P.eval (hn ▸ Fin.append x y) = c i) := by
  classical
  by_cases h0 : P.width = 0 ∨ k = 0
  · refine ⟨Unit, inferInstance, fun _ => univ, fun _ => univ,
      fun _ => if P.width = 0 then false else P.acceptStates.any (· == P.startState % P.width), ?_,
      fun _ _ => ⟨(), mem_univ _, mem_univ _⟩, fun _ _ _ _ _ => ?_⟩
    · simp only [Fintype.card_unit]
      split_ifs
      · exact le_rfl
      · have := Nat.one_le_pow (2 * k - 1) (max 1 P.width) (by omega)
        omega
    · rcases h0 with hw0 | rfl
      · simp [WidthBPInstance.eval, hw0]
      · by_cases hw0 : P.width = 0 <;>
          simp [WidthBPInstance.eval, hw0, steps_eq_nil_of_isKPassOrdered_zero hk,
            WidthBPInstance.evalSteps]
  obtain ⟨hw0, hk0⟩ := not_or.1 h0
  have hw1 : 1 ≤ P.width := Nat.pos_of_ne_zero hw0
  set w := P.width
  set passes := splitPasses P.steps
  let leftEval (p : ℕ) (x : BitString m) (s : Fin w) : Fin w :=
    ⟨WidthBPInstance.evalSteps w ((passes.getD p []).filter fun st => decide (st.var < m)) x s.val,
      WidthBPStep.foldl_nextState_lt _ _ s.isLt⟩
  let rightEval (p : ℕ) (y : BitString m) (s : Fin w) : Fin w :=
    ⟨((passes.getD p []).filter fun st => decide (m ≤ st.var)).foldl
        (fun u st => st.nextState w (WidthBPInstance.evalVar y (st.var - m)) u) s.val,
      WidthBPStep.foldl_nextState_lt _ _ s.isLt⟩
  have hpass_xy (p : ℕ) (x y : BitString m) (s : Fin w) :
      WidthBPInstance.evalSteps w (passes.getD p []) (hn ▸ Fin.append x y) s.val =
        (rightEval p y (leftEval p x s)).val := by
    conv_lhs => rw [pairwise_split_lt_ge m (pairwise_getD_splitPasses P.steps p)]
    rw [WidthBPInstance.evalSteps, List.foldl_append,
      foldl_congr_mem (l := (passes.getD p []).filter fun st => decide (st.var < m))
        (g := fun u st => st.nextState w (WidthBPInstance.evalVar x st.var) u) fun _ st h => by
          rw [evalVar_cast_append hn, ite_eq_left (of_decide_eq_true (List.mem_filter.1 h).2)]]
    exact foldl_congr_mem fun _ st h => by
      rw [evalVar_cast_append hn,
        ite_eq_right (Nat.not_lt.2 (of_decide_eq_true (List.mem_filter.1 h).2))]
  let s₀ : Fin w := ⟨P.startState % w, Nat.mod_lt _ hw1⟩
  let prevState (τ : Fin (k - 1) → Fin w × Fin w) : ℕ → Fin w
    | 0 => s₀
    | r + 1 => if h : r < k - 1 then (τ ⟨r, h⟩).2 else s₀
  let ι := (Fin (k - 1) → Fin w × Fin w) × Fin w × Bool
  refine ⟨ι, inferInstance,
    fun t => univ.filter fun x =>
      (∀ p : Fin (k - 1), leftEval p.val x (prevState t.1 p.val) = (t.1 p).1) ∧
      leftEval (k - 1) x (prevState t.1 (k - 1)) = t.2.1,
    fun t => univ.filter fun y =>
      (∀ p : Fin (k - 1), rightEval p.val y (t.1 p).1 = (t.1 p).2) ∧
      P.acceptStates.any (· == (rightEval (k - 1) y t.2.1).val) = t.2.2,
    fun t => t.2.2, ?_, ?_, ?_⟩
  · rw [ite_eq_right hk0, max_eq_right hw1]
    simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← sq, ← pow_mul, ← mul_assoc, ← pow_succ, mul_comm _ 2,
      show 2 * (k - 1) + 1 = 2 * k - 1 by omega]
  · intro x y
    let run (r : ℕ) : Fin w :=
      ⟨passesPrefixEval P (hn ▸ Fin.append x y) r,
        WidthBPStep.foldl_nextState_lt _ _ (Nat.mod_lt _ hw1)⟩
    let τ : Fin (k - 1) → Fin w × Fin w := fun p =>
      (leftEval p.val x (run p.val), rightEval p.val y (leftEval p.val x (run p.val)))
    have hprev : ∀ r < k, prevState τ r = run r
      | 0, _ => Fin.ext rfl
      | r + 1, hr => by
        simp only [prevState, show r < k - 1 by omega, ↓reduceDIte, τ]
        exact (Fin.ext ((passesPrefixEval_succ P _ r).trans (hpass_xy r x y (run r)))).symm
    exact ⟨(τ, leftEval (k - 1) x (run (k - 1)),
        P.acceptStates.any (· == (rightEval (k - 1) y (leftEval (k - 1) x (run (k - 1)))).val)),
      mem_filter.2 ⟨mem_univ x, fun p => by rw [hprev p.val (by omega)],
        by rw [hprev (k - 1) (by omega)]⟩,
      mem_filter.2 ⟨mem_univ y, fun _ => rfl, rfl⟩⟩
  · rintro ⟨τ, sLast, out⟩ x hx y hy
    obtain ⟨hx_pre, hx_last⟩ := (mem_filter.1 hx).2
    obtain ⟨hy_pre, hy_last⟩ := (mem_filter.1 hy).2
    have hstate := passesPrefixEval_eq_of_boundary (m := k - 1) P (hn ▸ Fin.append x y)
      (fun r => (prevState τ r).val) rfl fun p hp => by
        rw [hpass_xy p x y (prevState τ p), hx_pre ⟨p, hp⟩, hy_pre ⟨p, hp⟩]
        simp only [prevState, hp, ↓reduceDIte]
    dsimp only
    rw [eval_eq_of_isKPassOrdered hw0 hk, show k = (k - 1) + 1 by omega, passesPrefixEval_succ,
      hstate (k - 1) le_rfl, hpass_xy (k - 1) x y _, hx_last, hy_last]

/-- **Exponential width lower bound for fixed-order `k`-pass branching programs computing
`dotProduct`**: any `WidthBPInstance` on `m + m` inputs that is `k`-pass ordered in the
fixed natural variable order `0 ≤ 1 ≤ …` and computes `(x, y) ↦ x ⬝ᵥ y` satisfies
`2 ^ m ≤ 2 * (max 1 P.width) ^ (2 * k - 1)` (giving `P.width ≥ 2 ^ (m - 1)` for `k = 1`,
`m ≥ 1`). -/
theorem two_pow_le_width_pow_of_kPassOrdered_dotProduct {m k : ℕ}
    (P : WidthBPInstance) (hn : P.numInputs = m + m) (hk : P.IsKPassOrdered k)
    (hP : ∀ x y : BitString m, P.eval (hn ▸ Fin.append x y) = x ⬝ᵥ y) :
    2 ^ m ≤ 2 * (max 1 P.width) ^ (2 * k - 1) := by
  classical
  obtain ⟨ι, _, A, B, c, hcard, hcover, hmono⟩ :=
    P.exists_monochromatic_rectangle_cover_of_isKPassOrdered hn hk
  have htot : 2 ^ m * 2 ^ m ≤ Fintype.card ι * 2 ^ m :=
    calc 2 ^ m * 2 ^ m
        = #(univ : Finset (BitString m × BitString m)) := by simp
      _ ≤ #(univ.biUnion fun i : ι => A i ×ˢ B i) := card_le_card fun ⟨x, y⟩ _ =>
          let ⟨i, hx, hy⟩ := hcover x y
          mem_biUnion.2 ⟨i, mem_univ i, mem_product.2 ⟨hx, hy⟩⟩
      _ ≤ ∑ i : ι, #(A i ×ˢ B i) := card_biUnion_le
      _ ≤ ∑ _i : ι, 2 ^ m := sum_le_sum fun i _ => by
          simpa only [card_product, Fintype.card_fin] using
            card_mul_le_two_pow_of_dotProduct_eq (A i) (B i) (c i)
              fun x hx y hy => (hP x y).symm.trans (hmono i x hx y hy)
      _ = Fintype.card ι * 2 ^ m := by simp
  refine (Nat.le_of_mul_le_mul_right htot (by positivity)).trans (hcard.trans ?_)
  split_ifs
  · have := Nat.one_le_pow (2 * k - 1) (max 1 P.width) (by omega)
    omega
  · exact le_rfl

end Cslib.BranchingPrograms
