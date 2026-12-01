/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Probabilistic.Sampling
public import Mathlib.GroupTheory.Perm.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Exact Fisher–Yates Uniform Permutation Batch Sampler

This module implements a strict probabilistic polynomial-time (`Cslib.Probability.IsPPTOn`)
`4 * n + 4`-step Fisher–Yates rejection batch `fyBatch n i perm` and proves:

1. **Exact uniformity target** (`fisherYatesTarget_zero`): running Fisher–Yates from `(0, 1)`
   yields `PMF.uniformOfFintype (Equiv.Perm (Fin n))`.
2. **Support preservation** (`fyBatch_support`): every supported output of `fyBatch n i
   (permOfEquiv π)` is a valid permutation state `(i', permOfEquiv π')` with `i' ≤ n`.
3. **Exact harmonicity** (`fyBatch_harmonic`): `fisherYatesTarget n` is harmonic under `fyBatch n`,
   so repeating `fyBatch` in a Las Vegas loop preserves exact uniformity without bias.
4. **Constant-probability completion** (`fyBatch_retry_le_half`): from any partial state `i ≤ n`,
   a single `4 * n + 4`-step batch fails to complete (`i' < n`) with probability at most `1 / 2`
   (proved via the potential function $\Phi(i) = 2^{n - i} \cdot \mathbf{1}_{i < n}$).
5. **Strict PPT certificate** (`isPPTOn_fyBatch`): `fyBatch` is realized in strict probabilistic
   polynomial time on native multi-tape fair-coin Turing machines.

## Main definitions

* `Cslib.Probability.permOfEquiv`: list representation `List.ofFn (fun u => (π u).val)` of
  `π : Equiv.Perm (Fin n)`.
* `Cslib.Probability.listSwap`: computable index swap on `List ℕ`.
* `Cslib.Probability.encPermList`: list of unary-encoded natural numbers.
* `Cslib.Probability.fisherYatesTarget`: exact Fisher–Yates continuation distribution.
* `Cslib.Probability.fyBatch`: `4 * n + 4`-step strict-PPT Fisher–Yates batch.

## Main results

* `Cslib.Probability.fisherYatesTarget_zero`: exact uniformity on `Equiv.Perm (Fin n)`.
* `Cslib.Probability.fyBatch_support`: preservation of valid permutation states
  `(i, permOfEquiv π)`.
* `Cslib.Probability.fyBatch_harmonic`: harmonicity of `fisherYatesTarget` under `fyBatch`.
* `Cslib.Probability.fyBatch_retry_le_half`: probability of `i' < n` is at most `2⁻¹`.
* `Cslib.Probability.isPPTOn_fyBatch`: `IsPPTOn` certificate for `fyBatch`.
-/

public section

namespace Cslib.Probability

open Cslib Turing.MultiTapeTM
open scoped ENNReal

/-! ### 1. List representation of permutations and computable swaps -/

/-- List representation of `π : Equiv.Perm (Fin n)` as `[π(0), π(1), ..., π(n - 1)]`. -/
@[expose] def permOfEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun u : Fin n => (π u).val

/-- `permOfEquiv` has length `n`. -/
@[simp] theorem length_permOfEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permOfEquiv π).length = n := by
  simp [permOfEquiv]

/-- `permOfEquiv 1 = List.range n`. -/
theorem permOfEquiv_one (n : ℕ) : permOfEquiv (1 : Equiv.Perm (Fin n)) = List.range n := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp [permOfEquiv]

/-- `permOfEquiv` is injective on `Equiv.Perm (Fin n)`. -/
theorem permOfEquiv_injective (n : ℕ) : Function.Injective (@permOfEquiv n) := by
  intro π₁ π₂ h
  ext u
  have hget : (permOfEquiv π₁)[u.val]'(by simp [u.isLt]) =
    (permOfEquiv π₂)[u.val]'(by simp [u.isLt]) := by
    simp [h]
  simpa [permOfEquiv] using hget

/-- Swap positions `i` and `j` of a list `l : List ℕ`. -/
@[expose] def listSwap (l : List ℕ) (i j : ℕ) : List ℕ :=
  (List.range l.length).map fun k =>
    if decide (k = i) then (l[j]?).getD 0
    else if decide (k = j) then (l[i]?).getD 0
    else (l[k]?).getD 0

/-- `listSwap` preserves list length. -/
@[simp] theorem length_listSwap (l : List ℕ) (i j : ℕ) : (listSwap l i j).length = l.length := by
  simp [listSwap]

/-- `listSwap` on `permOfEquiv π` corresponds to right multiplication by `Equiv.swap i j`. -/
theorem listSwap_permOfEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    listSwap (permOfEquiv π) i.val j.val = permOfEquiv (π * Equiv.swap i j) := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [length_listSwap, length_permOfEquiv] at hk1
    simp only [listSwap, List.getElem_map, List.getElem_range, permOfEquiv, List.getElem_ofFn,
      List.getElem?_ofFn, i.isLt, j.isLt, hk1, ↓reduceDIte, Option.getD_some, Equiv.Perm.mul_apply]
    by_cases hki : k = i.val
    · subst hki
      simp [Equiv.swap_apply_left]
    · by_cases hkj : k = j.val
      · subst hkj
        simp [hki, Equiv.swap_apply_right]
      · have hui : (⟨k, hk1⟩ : Fin n) ≠ i := fun h => hki (congrArg Fin.val h)
        have huj : (⟨k, hk1⟩ : Fin n) ≠ j := fun h => hkj (congrArg Fin.val h)
        simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hui huj]

/-! ### 2. Exact Fisher–Yates continuation target and uniformity -/

/-- Exact Fisher–Yates continuation distribution from position `i` and current permutation `π`. -/
noncomputable def fisherYatesTarget (n : ℕ) :
    ℕ → Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n))
  | i, π =>
    if hi : i < n then
      have : Nonempty (Fin (n - i)) := ⟨⟨0, by omega⟩⟩
      (PMF.uniformOfFintype (Fin (n - i))).bind fun j =>
        fisherYatesTarget n (i + 1) (π * Equiv.swap ⟨i, hi⟩ ⟨i + j.val, by omega⟩)
    else
      PMF.pure π
termination_by i _ => n - i

/-- Evaluation of `fisherYatesTarget` at `i < n`. -/
theorem fisherYatesTarget_of_lt {n i : ℕ} (hi : i < n) (π : Equiv.Perm (Fin n))
    [Nonempty (Fin (n - i))] :
    fisherYatesTarget n i π =
      (PMF.uniformOfFintype (Fin (n - i))).bind fun j =>
        fisherYatesTarget n (i + 1) (π * Equiv.swap ⟨i, hi⟩ ⟨i + j.val, by omega⟩) := by
  rw [fisherYatesTarget]
  simp [hi]

/-- Evaluation of `fisherYatesTarget` at `n ≤ i`. -/
theorem fisherYatesTarget_of_ge {n i : ℕ} (hi : n ≤ i) (π : Equiv.Perm (Fin n)) :
    fisherYatesTarget n i π = PMF.pure π := by
  rw [fisherYatesTarget]
  simp [Nat.not_lt.mpr hi]

/-- Explicit coset formula: `fisherYatesTarget n i π` puts mass `((n - i)!)⁻¹` on every
permutation `τ` agreeing with `π` on `{u : Fin n | u.1 < i}`, and `0` elsewhere. -/
private theorem fisherYatesTarget_apply {n i : ℕ} (hi : i ≤ n) (π τ : Equiv.Perm (Fin n)) :
    fisherYatesTarget n i π τ =
      if ∀ u : Fin n, u.val < i → τ u = π u then ((Nat.factorial (n - i) : ℝ≥0∞))⁻¹ else 0 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = n - i := ⟨n - i, rfl⟩
  induction d generalizing i π with
  | zero =>
    have hin : i = n := by omega
    subst hin
    rw [fisherYatesTarget_of_ge le_rfl, PMF.pure_apply, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, inv_one]
    by_cases h : τ = π
    · subst h; simp
    · have hnot : ¬ ∀ u : Fin i, τ u = π u := fun hall => h (Equiv.ext hall)
      simp [h, hnot]
  | succ d ih =>
    have hilt : i < n := by omega
    have : Nonempty (Fin (n - i)) := ⟨⟨0, by omega⟩⟩
    rw [fisherYatesTarget_of_lt hilt, PMF.bind_apply, tsum_fintype]
    have hstep (j : Fin (n - i)) :
        fisherYatesTarget n (i + 1)
            (π * Equiv.swap (⟨i, hilt⟩ : Fin n) (⟨i + j.val, by omega⟩ : Fin n)) τ =
          if ∀ u : Fin n, u.val < i + 1 →
              τ u = (π * Equiv.swap (⟨i, hilt⟩ : Fin n) (⟨i + j.val, by omega⟩ : Fin n)) u then
            ((Nat.factorial (n - (i + 1)) : ℝ≥0∞))⁻¹
          else 0 :=
      ih (by omega) _ (by omega)
    simp_rw [hstep, PMF.uniformOfFintype_apply, Fintype.card_fin]
    by_cases hagree : ∀ u : Fin n, u.val < i → τ u = π u
    · rw [ite_eq_left hagree]
      -- Find the unique `j₀ : Fin (n - i)` sending `i` to `τ i`.
      let w : Fin n := π.symm (τ ⟨i, hilt⟩)
      have hw_ge : i ≤ w.val := by
        by_contra hlt
        push Not at hlt
        have h1 : τ w = π w := hagree w hlt
        have h2 : π w = τ ⟨i, hilt⟩ := π.apply_symm_apply _
        have h3 : w = ⟨i, hilt⟩ := τ.injective (h1.trans h2)
        have := congrArg Fin.val h3
        dsimp at this
        omega
      let j₀ : Fin (n - i) := ⟨w.val - i, by omega⟩
      have hj₀_val : (⟨i + j₀.val, by omega⟩ : Fin n) = w := Fin.ext (by dsimp [j₀]; omega)
      have hsingle : ∀ j : Fin (n - i), j ≠ j₀ →
          (((n - i : ℕ) : ℝ≥0∞)⁻¹ *
            if ∀ u : Fin n, u.val < i + 1 →
                τ u = (π * Equiv.swap (⟨i, hilt⟩ : Fin n) (⟨i + j.val, by omega⟩ : Fin n)) u then
              ((Nat.factorial (n - (i + 1)) : ℝ≥0∞))⁻¹
            else 0) = 0 := by
        intro j hj
        have hnot : ¬ ∀ u : Fin n, u.val < i + 1 →
            τ u = (π * Equiv.swap (⟨i, hilt⟩ : Fin n) (⟨i + j.val, by omega⟩ : Fin n)) u := by
          intro hall
          have hci := hall ⟨i, hilt⟩ (Nat.lt_succ_self i)
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hci
          have heq : (⟨i + j.val, by omega⟩ : Fin n) = w := by
            apply π.injective
            rw [← hci]
            exact (π.apply_symm_apply _).symm
          apply hj
          apply Fin.ext
          have := congrArg Fin.val heq
          dsimp [j₀] at this ⊢
          omega
        rw [ite_eq_right hnot, mul_zero]
      rw [Finset.sum_eq_single j₀ (fun j _ hj => hsingle j hj)
        (fun h => absurd (Finset.mem_univ _) h)]
      have hcond₀ : ∀ u : Fin n, u.val < i + 1 →
          τ u = (π * Equiv.swap (⟨i, hilt⟩ : Fin n) (⟨i + j₀.val, by omega⟩ : Fin n)) u := by
        intro u hu
        by_cases hui : u.val < i
        · have hu1 : u ≠ ⟨i, hilt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hu2 : u ≠ ⟨i + j₀.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hu1 hu2, hagree u hui]
        · have hueq : u = ⟨i, hilt⟩ := Fin.ext (by dsimp; omega)
          subst hueq
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hj₀_val, w,
            Equiv.apply_symm_apply]
      rw [ite_eq_left hcond₀]
      have hfac : Nat.factorial (n - i) = (n - i) * Nat.factorial (n - (i + 1)) := by
        have hsub : n - i = (n - (i + 1)) + 1 := by omega
        conv_lhs => rw [hsub, Nat.factorial_succ]
        rw [← hsub]
      rw [hfac, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by exact_mod_cast (show n - i ≠ 0 by omega)))
        (Or.inl (ENNReal.natCast_ne_top _))]
    · rw [ite_eq_right hagree]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬ ∀ u : Fin n, u.val < i + 1 →
          τ u = (π * Equiv.swap (⟨i, hilt⟩ : Fin n) (⟨i + j.val, by omega⟩ : Fin n)) u := by
        intro hall
        apply hagree
        intro u hui
        have hu1 : u ≠ ⟨i, hilt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hu2 : u ≠ ⟨i + j.val, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have h1 := hall u (Nat.lt_succ_of_lt hui)
        simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hu1 hu2] using h1
      rw [ite_eq_right hnot, mul_zero]

/-- **Exact uniformity of Fisher–Yates**: `fisherYatesTarget n 0 1` is the uniform distribution on
`Equiv.Perm (Fin n)`. -/
theorem fisherYatesTarget_zero (n : ℕ) :
    fisherYatesTarget n 0 1 = PMF.uniformOfFintype (Equiv.Perm (Fin n)) := by
  ext τ
  rw [fisherYatesTarget_apply (Nat.zero_le n), PMF.uniformOfFintype_apply,
    Fintype.card_perm, Fintype.card_fin, Nat.sub_zero]
  simp

/-! ### 3. The `4 * n + 4`-step strict-PPT Fisher–Yates batch -/

/-- State of the deterministic `4 * n + 4`-step Fisher–Yates batch fold: current position `step`,
current permutation list `perm`, and remaining random coins `coins`. -/
private structure FYBatchState where
  /-- Current Fisher–Yates index `0 ≤ step ≤ n`. -/
  step : ℕ
  /-- Current permutation list of length `n`. -/
  perm : List ℕ
  /-- Remaining unused random coin bits. -/
  coins : List Bool
  deriving DecidableEq

/-- List of unary-encoded natural numbers (representing a permutation of `Fin n`). -/
abbrev encPermList : List ℕ ↪ List Bool := encList encUnary

private theorem length_encPermList_cons (a : ℕ) (t : List ℕ) :
    (encPermList (a :: t)).length = 2 * a + 1 + (encPermList t).length := by
  change (encList encUnary (a :: t)).length = _
  rw [encList_cons, List.length_append, length_frame, encUnary_apply, List.length_replicate]

/-- Framing of `FYBatchState`. -/
private enc_structure encFYBatchState : FYBatchState where
  step : encUnary, perm : encPermList, coins : encBits

/-- One deterministic sub-step consuming `w` random bits from `st.coins` to attempt position
`st.step` of Fisher–Yates on length `n`. -/
private def fyBatchStep (n w : ℕ) (st : FYBatchState) : FYBatchState :=
  let chunk := st.coins.take w
  let rest := st.coins.drop w
  if decide (st.step < n) then
    let rem := n - st.step
    let wi := Nat.log 2 rem + 1
    let j := Cslib.BitString.boundedBinaryValue rem (chunk.take wi)
    if decide (j < rem) then
      ⟨st.step + 1, listSwap st.perm st.step (st.step + j), rest⟩
    else
      ⟨st.step, st.perm, rest⟩
  else
    ⟨st.step, st.perm, rest⟩

/-- Run `k` sub-steps of `fyBatchStep n (Nat.log 2 n + 1)` on supplied random coins. -/
private def fyBatchRun (n k i : ℕ) (perm : List ℕ) (coins : List Bool) : ℕ × List ℕ :=
  let res := (fyBatchStep n (Nat.log 2 n + 1))^[k] ⟨i, perm, coins⟩
  (res.step, res.perm)

/-- The `4 * n + 4`-step probabilistic Fisher–Yates batch sampler. -/
noncomputable def fyBatch (n i : ℕ) (perm : List ℕ) : ProbComp (ℕ × List ℕ) :=
  (fun coins => fyBatchRun n (4 * n + 4) i perm coins) <$>
    Cslib.BitString.sampleList ((4 * n + 4) * (Nat.log 2 n + 1))

/-- Single-step exact Fisher–Yates rejection kernel. -/
private noncomputable def fyOneStep (n : ℕ) (st : ℕ × List ℕ) : PMF (ℕ × List ℕ) :=
  if st.1 < n then
    (ProbComp.eval (ProbComp.sampleBoundedIndex (n - st.1))).map fun j =>
      if j < n - st.1 then (st.1 + 1, listSwap st.2 st.1 (st.1 + j)) else st
  else
    PMF.pure st

/-- `k`-fold Markov iterate of `fyOneStep n`. -/
private noncomputable def fyIter (n : ℕ) : ℕ → ℕ × List ℕ → PMF (ℕ × List ℕ)
  | 0, st => PMF.pure st
  | k + 1, st => (fyOneStep n st).bind (fyIter n k)

private theorem eval_fyBatchRun_eq_fyIter (n k i : ℕ) (perm : List ℕ) :
    (Cslib.BitString.uniformList (k * (Nat.log 2 n + 1))).map (fyBatchRun n k i perm) =
      fyIter n k (i, perm) := by
  set w := Nat.log 2 n + 1 with hw
  induction k generalizing i perm with
  | zero =>
    rw [fyIter]
    have hconst : fyBatchRun n 0 i perm = fun _ => (i, perm) := by funext _; rfl
    rw [hconst]
    ext x
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hx : x = (i, perm)
    · subst hx
      simp only [↓reduceIte, PMF.tsum_coe]
    · simp [hx]
  | succ k ih =>
    have hmul : (k + 1) * w = w + k * w := by ring
    rw [hmul, Cslib.BitString.uniformList_add, PMF.map_bind]
    simp_rw [PMF.map_comp]
    have hstep_eq (chunk rest : List Bool) (hchunk : chunk.length = w) :
        fyBatchRun n (k + 1) i perm (chunk ++ rest) =
          let next := fyBatchStep n w ⟨i, perm, chunk ++ rest⟩
          fyBatchRun n k next.step next.perm rest := by
      dsimp only [fyBatchRun]
      rw [Function.iterate_succ_apply]
      have hdrop : (chunk ++ rest).drop w = rest := by simp [hchunk]
      dsimp only [fyBatchStep]
      rw [← hw]
      split_ifs <;> simp [hdrop]
    have htake_eq (chunk rest : List Bool) (hchunk : chunk.length = w) :
        (chunk ++ rest).take w = chunk := by
      simp [hchunk]
    have hbind_eq :
        (Cslib.BitString.uniformList w).bind (fun chunk =>
          (Cslib.BitString.uniformList (k * w)).map (fyBatchRun n (k + 1) i perm ∘ (chunk ++ ·))) =
        (Cslib.BitString.uniformList w).bind fun chunk =>
          let next :=
            if i < n then
              let rem := n - i
              let wi := Nat.log 2 rem + 1
              let j := Cslib.BitString.boundedBinaryValue rem (chunk.take wi)
              if j < rem then (i + 1, listSwap perm i (i + j)) else (i, perm)
            else (i, perm)
          fyIter n k next := by
      refine PMF.bind_congr_on_support _ _ _ fun chunk hchunk => ?_
      have hlen : chunk.length = w := Cslib.BitString.mem_support_uniformList_iff.mp hchunk
      have hfun : (fyBatchRun n (k + 1) i perm ∘ (chunk ++ ·)) =
          fun rest =>
            let next :=
              if i < n then
                let rem := n - i
                let wi := Nat.log 2 rem + 1
                let j := Cslib.BitString.boundedBinaryValue rem (chunk.take wi)
                if j < rem then (i + 1, listSwap perm i (i + j)) else (i, perm)
              else (i, perm)
            fyBatchRun n k next.1 next.2 rest := by
        funext rest
        dsimp only [Function.comp_def]
        rw [hstep_eq chunk rest hlen]
        dsimp only [fyBatchStep]
        rw [htake_eq chunk rest hlen]
        by_cases hi : i < n
        · simp only [hi, decide_true, ↓reduceIte, decide_eq_true_eq]
          split_ifs <;> rfl
        · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hfun]
      exact ih _ _
    rw [hbind_eq, fyIter, fyOneStep]
    by_cases hi : i < n
    · simp only [hi, ↓reduceIte]
      set rem := n - i
      set wi := Nat.log 2 rem + 1
      have hwi_le : wi ≤ w := Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le n i)) 1
      rw [PMF.bind_map]
      have hlaw : ProbComp.eval (ProbComp.sampleBoundedIndex rem) =
          (Cslib.BitString.uniformList w).map
            (fun chunk => Cslib.BitString.boundedBinaryValue rem (chunk.take wi)) := by
        rw [ProbComp.sampleBoundedIndex, ProbComp.eval_map, Cslib.BitString.eval_sampleList,
          ← Cslib.BitString.uniformList_take hwi_le, PMF.map_comp]
        rfl
      rw [hlaw, PMF.bind_map]
      rfl
    · simp only [hi, ↓reduceIte, PMF.pure_bind, PMF.bind_const]

/-- Exact law of `fyBatch` equals `4 * n + 4` iterations of `fyOneStep n`. -/
private theorem eval_fyBatch_eq_fyIter (n i : ℕ) (perm : List ℕ) :
    ProbComp.eval (fyBatch n i perm) = fyIter n (4 * n + 4) (i, perm) := by
  rw [fyBatch, ProbComp.eval_map, Cslib.BitString.eval_sampleList]
  exact eval_fyBatchRun_eq_fyIter n (4 * n + 4) i perm

/-! ### 4. Support invariant, harmonicity, and retry-probability bound `≤ 1 / 2` -/

/-- Lift `fisherYatesTarget` to states `(i, permOfEquiv π)`. -/
private theorem fyOneStep_support {n i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n)) :
    ∀ st' ∈ (fyOneStep n (i, permOfEquiv π)).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') := by
  intro st' hst'
  rw [fyOneStep] at hst'
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte, PMF.mem_support_map_iff] at hst'
    obtain ⟨j, _, rfl⟩ := hst'
    by_cases hj : j < n - i
    · simp only [hj, ↓reduceIte]
      refine ⟨i + 1, π * Equiv.swap ⟨i, hlt⟩ ⟨i + j, by omega⟩, by omega, ?_⟩
      rw [← listSwap_permOfEquiv]
    · simp only [hj, ↓reduceIte]
      exact ⟨i, π, hi, rfl⟩
  · simp only [hlt, ↓reduceIte, PMF.mem_support_pure_iff] at hst'
    subst hst'
    exact ⟨i, π, hi, rfl⟩

/-- `fyIter` preserves valid permutation states `(i, permOfEquiv π)` with `i ≤ n`. -/
private theorem fyIter_support {n k i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n)) :
    ∀ st' ∈ (fyIter n k (i, permOfEquiv π)).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') := by
  induction k generalizing i π with
  | zero =>
    intro st' hst'
    rw [fyIter, PMF.mem_support_pure_iff] at hst'
    exact ⟨i, π, hi, hst'⟩
  | succ k ih =>
    intro st' hst'
    rw [fyIter, PMF.mem_support_bind_iff] at hst'
    obtain ⟨mid, hmid, hst'⟩ := hst'
    obtain ⟨i₁, π₁, hi₁, rfl⟩ := fyOneStep_support hi π mid hmid
    exact ih hi₁ π₁ st' hst'

/-- **`fyBatch` support invariant**: applying `fyBatch n` to a valid state `(i, permOfEquiv π)`
with `i ≤ n` only produces valid states `(i', permOfEquiv π')` with `i' ≤ n`. -/
theorem fyBatch_support {n i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n)) :
    ∀ st' ∈ (ProbComp.eval (fyBatch n i (permOfEquiv π))).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') := by
  rw [eval_fyBatch_eq_fyIter]
  exact fyIter_support hi π

/-- Split a `tsum` weighted by `ProbComp.sampleBoundedIndex m` into the `m` accepted indices
and the rejection sentinel `m`, using `BoundedUniform` support and mass lemmas. -/
private theorem tsum_sampleBoundedIndex_mul (m : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' j, ProbComp.eval (ProbComp.sampleBoundedIndex m) j * f j =
      (dyadicSize m : ℝ≥0∞)⁻¹ * (∑ j ∈ Finset.range m, f j) +
        (ProbComp.intervalFailure m : ℝ≥0∞) * f m := by
  rw [tsum_eq_sum (s := Finset.range (m + 1)) fun j hj => by
    have hgt : m < j := by simp only [Finset.mem_range] at hj; omega
    have hz : ProbComp.eval (ProbComp.sampleBoundedIndex m) j = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
        (not_le_of_gt hgt) (ProbComp.le_bound_of_mem_support_sampleBoundedIndex hm)
    rw [hz, zero_mul]]
  rw [Finset.sum_range_succ, ProbComp.eval_sampleBoundedIndex_sentinel, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ProbComp.eval_sampleBoundedIndex_lt m j (Finset.mem_range.mp hj)]

private theorem div_dyadicSize_add_intervalFailure (m : ℕ) :
    (m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞) + (ProbComp.intervalFailure m : ℝ≥0∞) = 1 := by
  have hpos : (dyadicSize m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (dyadicSize_pos m).ne'
  have htop : (dyadicSize m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hfail : (ProbComp.intervalFailure m : ℝ≥0∞) =
      ((dyadicSize m - m : ℕ) : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞) := by
    have hD_nn : (dyadicSize m : NNReal) ≠ 0 := by exact_mod_cast (dyadicSize_pos m).ne'
    simp [ProbComp.intervalFailure, ENNReal.coe_div hD_nn]
  rw [hfail, ← ENNReal.add_div, ← Nat.cast_add, Nat.add_sub_of_le (lt_dyadicSize m).le,
    ENNReal.div_self hpos htop]

/-- Exact harmonicity of `fisherYatesTarget` under one step `fyOneStep n`. -/
private theorem fyOneStep_harmonic {n i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n))
    (target : ℕ × List ℕ → PMF (Equiv.Perm (Fin n)))
    (htarget : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)), j ≤ n →
      target (j, permOfEquiv σ) = fisherYatesTarget n j σ) :
    (fyOneStep n (i, permOfEquiv π)).bind target = fisherYatesTarget n i π := by
  rw [fyOneStep]
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte, PMF.bind_map]
    set m := n - i
    have hm_pos : 0 < m := by omega
    ext τ
    rw [PMF.bind_apply]
    simp only [Function.comp_def]
    rw [tsum_sampleBoundedIndex_mul]
    simp only [lt_irrefl, ↓reduceIte, htarget i π hi]
    have hsum_lt :
        (dyadicSize m : ℝ≥0∞)⁻¹ *
          (∑ j ∈ Finset.range m,
            target (if j < m then (i + 1, listSwap (permOfEquiv π) i (i + j))
              else (i, permOfEquiv π)) τ) =
        ((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞)) * fisherYatesTarget n i π τ := by
      have h1 :
          ∑ j ∈ Finset.range m,
            target (if j < m then (i + 1, listSwap (permOfEquiv π) i (i + j))
              else (i, permOfEquiv π)) τ =
          ∑ j : Fin m,
            fisherYatesTarget n (i + 1) (π * Equiv.swap ⟨i, hlt⟩ ⟨i + j.val, by omega⟩) τ := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [j.isLt, ↓reduceIte]
        have hsw := listSwap_permOfEquiv π ⟨i, hlt⟩ ⟨i + j.val, by omega⟩
        rw [hsw, htarget (i + 1) _ (by omega)]
      have : Nonempty (Fin (n - i)) := ⟨⟨0, by omega⟩⟩
      rw [h1, fisherYatesTarget_of_lt hlt, PMF.bind_apply, tsum_fintype]
      simp_rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
      have hm_inv : (m : ℝ≥0∞) * ((n - i : ℕ) : ℝ≥0∞)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (by exact_mod_cast hm_pos.ne') (ENNReal.natCast_ne_top m)
      rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul, mul_assoc (dyadicSize m : ℝ≥0∞)⁻¹,
        ← mul_assoc (m : ℝ≥0∞), hm_inv, one_mul]
    rw [hsum_lt, ← add_mul, div_dyadicSize_add_intervalFailure, one_mul]
  · simp only [hlt, ↓reduceIte, PMF.pure_bind]
    exact htarget i π hi

/-- **Harmonicity of `fisherYatesTarget` under `fyBatch`**: applying `fyBatch n` to a valid state
`(i, permOfEquiv π)` preserves the exact continuation law `fisherYatesTarget n i π`. -/
theorem fyBatch_harmonic {n i : ℕ} (hi : i ≤ n) (π : Equiv.Perm (Fin n))
    (target : ℕ × List ℕ → PMF (Equiv.Perm (Fin n)))
    (htarget : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)), j ≤ n →
      target (j, permOfEquiv σ) = fisherYatesTarget n j σ) :
    (ProbComp.eval (fyBatch n i (permOfEquiv π))).bind target = fisherYatesTarget n i π := by
  rw [eval_fyBatch_eq_fyIter]
  have hgen : ∀ (k j : ℕ) (σ : Equiv.Perm (Fin n)), j ≤ n →
      (fyIter n k (j, permOfEquiv σ)).bind target = fisherYatesTarget n j σ := by
    intro k
    induction k with
    | zero =>
      intro j σ hj
      rw [fyIter, PMF.pure_bind]
      exact htarget j σ hj
    | succ k ih =>
      intro j σ hj
      rw [fyIter, PMF.bind_bind]
      have hcongr :
          (fyOneStep n (j, permOfEquiv σ)).bind (fun mid => (fyIter n k mid).bind target) =
          (fyOneStep n (j, permOfEquiv σ)).bind target := by
        refine PMF.bind_congr_on_support _ _ _ fun mid hmid => ?_
        obtain ⟨j', σ', hj', rfl⟩ := fyOneStep_support hj σ mid hmid
        rw [ih j' σ' hj', htarget j' σ' hj']
      rw [hcongr]
      exact fyOneStep_harmonic hj σ target htarget
  exact hgen (4 * n + 4) i π hi

/-- Potential function $\Phi(i) = 2^{n - i}$ for $i < n$, and $0$ for $i \ge n$. -/
private noncomputable def fyPot (n i : ℕ) : ℝ≥0∞ :=
  if i < n then (2 : ℝ≥0∞) ^ (n - i) else 0

/-- One step `fyOneStep n` contracts the expected potential by at least `3 / 4`. -/
private theorem fyOneStep_pot_le (n : ℕ) (st : ℕ × List ℕ) :
    ∑' st', fyOneStep n st st' * fyPot n st'.1 ≤ (3 / 4 : ℝ≥0∞) * fyPot n st.1 := by
  rw [fyOneStep]
  by_cases hlt : st.1 < n
  · simp only [hlt, ↓reduceIte]
    set m := n - st.1
    have hm_pos : 0 < m := by omega
    have htsum_map : ∑' st', ((ProbComp.eval (ProbComp.sampleBoundedIndex m)).map
          (fun j => if j < m then (st.1 + 1, listSwap st.2 st.1 (st.1 + j)) else st)) st' *
            fyPot n st'.1 =
        ∑' j, ProbComp.eval (ProbComp.sampleBoundedIndex m) j *
          fyPot n (if j < m then (st.1 + 1, listSwap st.2 st.1 (st.1 + j)) else st).1 := by
      simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      refine tsum_congr fun j => ?_
      rw [tsum_eq_single (if j < m then (st.1 + 1, listSwap st.2 st.1 (st.1 + j)) else st)
        (fun st' hst' => by simp [hst'])]
      simp
    rw [htsum_map, tsum_sampleBoundedIndex_mul]
    simp only [lt_irrefl, ↓reduceIte]
    have hnext_le : fyPot n (st.1 + 1) ≤ (2 : ℝ≥0∞)⁻¹ * fyPot n st.1 := by
      dsimp only [fyPot]
      simp only [hlt, ↓reduceIte]
      by_cases hlt1 : st.1 + 1 < n
      · simp only [hlt1, ↓reduceIte]
        have hsub : n - st.1 = (n - (st.1 + 1)) + 1 := by omega
        rw [hsub, pow_succ', ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          one_mul]
      · simp [hlt1]
    have hsum_eq :
        (dyadicSize m : ℝ≥0∞)⁻¹ *
          (∑ j ∈ Finset.range m,
            fyPot n (if j < m then (st.1 + 1, listSwap st.2 st.1 (st.1 + j)) else st).1) =
        ((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞)) * fyPot n (st.1 + 1) := by
      have h1 : ∀ j ∈ Finset.range m,
          fyPot n (if j < m then (st.1 + 1, listSwap st.2 st.1 (st.1 + j)) else st).1 =
            fyPot n (st.1 + 1) := fun j hj => by simp [Finset.mem_range.mp hj]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, ENNReal.div_eq_inv_mul]
    have hhalf_add : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    have hfail_le : (ProbComp.intervalFailure m : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ := by
      simpa [one_div] using ENNReal.coe_le_coe.mpr (ProbComp.intervalFailure_le_half hm_pos)
    have hcoeff :
        ((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ +
          (ProbComp.intervalFailure m : ℝ≥0∞) ≤ 3 / 4 := by
      calc ((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ +
              (ProbComp.intervalFailure m : ℝ≥0∞)
          = ((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞) + (ProbComp.intervalFailure m : ℝ≥0∞)) *
              (2 : ℝ≥0∞)⁻¹ + (ProbComp.intervalFailure m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by
            rw [add_mul, add_assoc, ← mul_add, hhalf_add, mul_one]
        _ = (2 : ℝ≥0∞)⁻¹ + (ProbComp.intervalFailure m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by
            rw [div_dyadicSize_add_intervalFailure, one_mul]
        _ ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ :=
            add_le_add_right (mul_le_mul_of_nonneg_right hfail_le zero_le) _
        _ = 3 / 4 := by
            rw [show (3 / 4 : ℝ≥0∞) = (2 + 1) * (4 : ℝ≥0∞)⁻¹ by
              rw [ENNReal.div_eq_inv_mul, mul_comm]; norm_num,
              add_mul, one_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [hsum_eq]
    calc _ ≤ ((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞)) * ((2 : ℝ≥0∞)⁻¹ * fyPot n st.1) +
              (ProbComp.intervalFailure m : ℝ≥0∞) * fyPot n st.1 :=
            add_le_add (mul_le_mul_of_nonneg_left hnext_le zero_le) le_rfl
      _ = (((m : ℝ≥0∞) / (dyadicSize m : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ +
            (ProbComp.intervalFailure m : ℝ≥0∞)) * fyPot n st.1 := by ring
      _ ≤ (3 / 4 : ℝ≥0∞) * fyPot n st.1 := mul_le_mul_of_nonneg_right hcoeff zero_le
  · simp only [hlt, ↓reduceIte]
    rw [tsum_eq_single st (fun st' h => by simp [PMF.pure_apply, h])]
    simp [fyPot, hlt]

/-- **Retry probability bound**: after one `4 * n + 4`-step batch `fyBatch n i perm`, the
probability that `step' < n` is at most `2⁻¹` for every `n, i : ℕ` and `perm`. -/
theorem fyBatch_retry_le_half (n i : ℕ) (perm : List ℕ) :
    (ProbComp.eval (fyBatch n i perm)).toOuterMeasure {p : ℕ × List ℕ | p.1 < n} ≤ 2⁻¹ := by
  rw [eval_fyBatch_eq_fyIter]
  have hpot (k : ℕ) : ∀ st : ℕ × List ℕ,
      ∑' st', fyIter n k st st' * fyPot n st'.1 ≤ (3 / 4 : ℝ≥0∞) ^ k * fyPot n st.1 := by
    induction k with
    | zero =>
      intro st
      simp [fyIter]
    | succ k ih =>
      intro st
      rw [fyIter]
      have hbind : ∑' st', ((fyOneStep n st).bind (fyIter n k)) st' * fyPot n st'.1 =
          ∑' mid, fyOneStep n st mid * ∑' st', fyIter n k mid st' * fyPot n st'.1 := by
        simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]
        refine tsum_congr fun mid => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun st' => by ring
      rw [hbind]
      calc _ ≤ ∑' mid, fyOneStep n st mid * ((3 / 4 : ℝ≥0∞) ^ k * fyPot n mid.1) :=
              tsum_le_tsum fun mid => mul_le_mul_of_nonneg_left (ih mid) zero_le
        _ = (3 / 4 : ℝ≥0∞) ^ k * ∑' mid, fyOneStep n st mid * fyPot n mid.1 := by
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun mid => by ring
        _ ≤ (3 / 4 : ℝ≥0∞) ^ k * ((3 / 4 : ℝ≥0∞) * fyPot n st.1) :=
              mul_le_mul_of_nonneg_left (fyOneStep_pot_le n st) zero_le
        _ = (3 / 4 : ℝ≥0∞) ^ (k + 1) * fyPot n st.1 := by rw [pow_succ, mul_assoc]
  have hpot_init : fyPot n i ≤ (2 : ℝ≥0∞) ^ n := by
    dsimp only [fyPot]
    split_ifs
    · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Nat.sub_le n i)
    · exact zero_le
  have hmarkov :
      (fyIter n (4 * n + 4) (i, perm)).toOuterMeasure {p : ℕ × List ℕ | p.1 < n} ≤
        ∑' st', fyIter n (4 * n + 4) (i, perm) st' * fyPot n st'.1 := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun st' => ?_
    by_cases h : st'.1 < n
    · rw [Set.indicator_of_mem (h : st' ∈ {p : ℕ × List ℕ | p.1 < n})]
      have hge1 : (1 : ℝ≥0∞) ≤ fyPot n st'.1 := by
        simp only [fyPot, h, ↓reduceIte]
        exact one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      simpa using mul_le_mul_of_nonneg_left hge1 zero_le
    · rw [Set.indicator_of_notMem (h : st' ∉ {p : ℕ × List ℕ | p.1 < n})]
      exact zero_le
  have h34 : (3 / 4 : ℝ≥0∞) ^ 4 = (81 : ℝ≥0∞) / 256 := by
    rw [ENNReal.div_eq_inv_mul, mul_pow, ← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul]
    norm_num
  have hpow4 : (3 / 4 : ℝ≥0∞) ^ 4 * 2 ≤ 1 := by
    rw [h34, show (81 : ℝ≥0∞) / 256 * 2 = (162 : ℝ≥0∞) / 256 by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc, mul_comm (81 : ℝ≥0∞) 2]
      norm_num]
    exact ENNReal.div_le_of_le_mul (by norm_num)
  have hpow4_half : (3 / 4 : ℝ≥0∞) ^ 4 ≤ 2⁻¹ := by
    rw [h34, ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    rw [show (2 : ℝ≥0∞)⁻¹ * 256 = 128 by
      rw [show (256 : ℝ≥0∞) = 2 * 128 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]]
    norm_num
  calc _ ≤ (3 / 4 : ℝ≥0∞) ^ (4 * n + 4) * fyPot n i := hmarkov.trans (hpot (4 * n + 4) (i, perm))
    _ ≤ (3 / 4 : ℝ≥0∞) ^ (4 * n + 4) * (2 : ℝ≥0∞) ^ n :=
          mul_le_mul_of_nonneg_left hpot_init zero_le
    _ = ((3 / 4 : ℝ≥0∞) ^ 4 * 2) ^ n * (3 / 4 : ℝ≥0∞) ^ 4 := by
          rw [pow_add, pow_mul, mul_pow]; ring
    _ ≤ 1 ^ n * (2 : ℝ≥0∞)⁻¹ := mul_le_mul' (pow_le_pow_left' hpow4 n) hpow4_half
    _ = 2⁻¹ := by simp

/-! ### 5. Native multi-tape strict PPT certificate for `fyBatch` -/

private theorem computableInPolyTime_listSwap :
    ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ => listSwap p.1 p.2.1 p.2.2)
      (encPair encPermList (encPair encUnary encUnary)) encPermList := by
  let eIn := encPair encPermList (encPair encUnary encUnary)
  let eK := encPair eIn encUnary
  have hl : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ => p.1) eIn encPermList :=
    ComputableInPolyTime.fst encPermList (encPair encUnary encUnary)
  have hij : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ => p.2) eIn (encPair encUnary encUnary) :=
    ComputableInPolyTime.snd encPermList (encPair encUnary encUnary)
  have hi : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ => p.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hij
  have hj : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ => p.2.2) eIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hij
  have hlen : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ => p.1.length) eIn encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hl
  have hrange : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ => List.range p.1.length)
      eIn encPermList :=
    ComputableInPolyTime.range.comp hlen
  have hp : ComputableInPolyTime (fun q : (List ℕ × ℕ × ℕ) × ℕ => q.1) eK eIn :=
    ComputableInPolyTime.fst eIn encUnary
  have hk : ComputableInPolyTime (fun q : (List ℕ × ℕ × ℕ) × ℕ => q.2) eK encUnary :=
    ComputableInPolyTime.snd eIn encUnary
  have hl' := hl.comp hp
  have hi' := hi.comp hp
  have hj' := hj.comp hp
  have hgetj : ComputableInPolyTime (fun q : (List ℕ × ℕ × ℕ) × ℕ => (q.1.1[q.1.2.2]?).getD 0)
      eK encUnary :=
    ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.getElem? hl' hj') (.const 0)
  have hgeti : ComputableInPolyTime (fun q : (List ℕ × ℕ × ℕ) × ℕ => (q.1.1[q.1.2.1]?).getD 0)
      eK encUnary :=
    ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.getElem? hl' hi') (.const 0)
  have hgetk : ComputableInPolyTime (fun q : (List ℕ × ℕ × ℕ) × ℕ => (q.1.1[q.2]?).getD 0)
      eK encUnary :=
    ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.getElem? hl' hk) (.const 0)
  have hinner : ComputableInPolyTime
      (fun q : (List ℕ × ℕ × ℕ) × ℕ =>
        if decide (q.2 = q.1.2.1) then (q.1.1[q.1.2.2]?).getD 0
        else if decide (q.2 = q.1.2.2) then (q.1.1[q.1.2.1]?).getD 0
        else (q.1.1[q.2]?).getD 0) eK encUnary :=
    ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hk hi') hgetj
      (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hk hj') hgeti hgetk)
  exact ComputableInPolyTime.mapWithInput hrange hinner

private theorem computableInPolyTime_fyBatchStep :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × FYBatchState => fyBatchStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encFYBatchState) encFYBatchState := by
  let ePar := encPair encUnary encUnary
  let eIn := encPair ePar encFYBatchState
  have hpar : ComputableInPolyTime (fun p : (ℕ × ℕ) × FYBatchState => p.1) eIn ePar :=
    ComputableInPolyTime.fst ePar encFYBatchState
  have hst : ComputableInPolyTime (fun p : (ℕ × ℕ) × FYBatchState => p.2) eIn encFYBatchState :=
    ComputableInPolyTime.snd ePar encFYBatchState
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × FYBatchState => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hpar
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ) × FYBatchState => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hpar
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × FYBatchState => p.2.step) eIn encUnary :=
    (by fun_prop : ComputableInPolyTime FYBatchState.step encFYBatchState encUnary).comp hst
  have hperm : ComputableInPolyTime (fun p : (ℕ × ℕ) × FYBatchState => p.2.perm) eIn encPermList :=
    (by fun_prop : ComputableInPolyTime FYBatchState.perm encFYBatchState encPermList).comp hst
  have hcoins : ComputableInPolyTime (fun p : (ℕ × ℕ) × FYBatchState => p.2.coins) eIn encBits :=
    (by fun_prop : ComputableInPolyTime FYBatchState.coins encFYBatchState encBits).comp hst
  have hchunk := ComputableInPolyTime.bitsTakeWithInput hcoins hw
  have hrest := ComputableInPolyTime.bitsDropWithInput hcoins hw
  have hrem := ComputableInPolyTime.unary_sub' hn hstep
  have hwi : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × FYBatchState => Nat.log 2 (p.1.1 - p.2.step) + 1) eIn encUnary :=
    ComputableInPolyTime.unary_succ.comp
      (ComputableInPolyTime.binary_log_two.comp (ComputableInPolyTime.unary_to_binary.comp hrem))
  have hj : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × FYBatchState =>
        Cslib.BitString.boundedBinaryValue (p.1.1 - p.2.step)
          ((p.2.coins.take p.1.2).take (Nat.log 2 (p.1.1 - p.2.step) + 1))) eIn encUnary :=
    ComputableInPolyTime.bitsBoundedBinaryValueWithInput hrem
      (ComputableInPolyTime.bitsTakeWithInput hchunk hwi)
  have hswapped : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × FYBatchState =>
        listSwap p.2.perm p.2.step
          (p.2.step + Cslib.BitString.boundedBinaryValue (p.1.1 - p.2.step)
            ((p.2.coins.take p.1.2).take (Nat.log 2 (p.1.1 - p.2.step) + 1))))
      eIn encPermList :=
    computableInPolyTime_listSwap.comp
      (hperm.prod (hstep.prod (ComputableInPolyTime.unary_add' hstep hj)))
  have hmk : ComputableInPolyTime
      (fun q : ℕ × List ℕ × List Bool => FYBatchState.mk q.1 q.2.1 q.2.2)
      (encPair encUnary (encPair encPermList encBits)) encFYBatchState := by
    fun_prop
  have hbranchAcc := hmk.comp
    ((ComputableInPolyTime.unary_succ.comp hstep).prod (hswapped.prod hrest))
  have hbranchKeep := hmk.comp (hstep.prod (hperm.prod hrest))
  have hinner := ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_lt.comp (hj.prod hrem)) hbranchAcc hbranchKeep
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_lt.comp (hstep.prod hn)) hinner hbranchKeep

/-- Parametric polynomial-time certificate for `fyBatchRun` with unary iteration count `k`.
Keeping `k` as a unary input prevents `Function.iterate` from reducing a constant `+ 4` during
kernel definitional equality checks. -/
private theorem computableInPolyTime_fyBatchRun :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool =>
        fyBatchRun x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encPermList)) encBits)
      (encPair encUnary encPermList) := by
  let eNK := encPair encUnary encUnary
  let eIP := encPair encUnary encPermList
  let ePar := encPair eNK eIP
  let eAll := encPair ePar encBits
  have hpar : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool => x.1)
      eAll ePar := ComputableInPolyTime.fst ePar encBits
  have hnk : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool => x.1.1)
      eAll eNK := (ComputableInPolyTime.fst eNK eIP).comp hpar
  have hip : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool => x.1.2)
      eAll eIP := (ComputableInPolyTime.snd eNK eIP).comp hpar
  have hn : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool => x.1.1.1)
      eAll encUnary := (ComputableInPolyTime.fst encUnary encUnary).comp hnk
  have hk : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool => x.1.1.2)
      eAll encUnary := (ComputableInPolyTime.snd encUnary encUnary).comp hnk
  have hi : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool => x.1.2.1)
      eAll encUnary := (ComputableInPolyTime.fst encUnary encPermList).comp hip
  have hp : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool => x.1.2.2)
      eAll encPermList := (ComputableInPolyTime.snd encUnary encPermList).comp hip
  have hc : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool => x.2)
      eAll encBits := ComputableInPolyTime.snd ePar encBits
  have hw : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool => Nat.log 2 x.1.1.1 + 1) eAll encUnary :=
    ComputableInPolyTime.unary_succ.comp
      (ComputableInPolyTime.binary_log_two.comp (ComputableInPolyTime.unary_to_binary.comp hn))
  have hinit : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool => FYBatchState.mk x.1.2.1 x.1.2.2 x.2)
      eAll encFYBatchState := by
    have hmk : ComputableInPolyTime
        (fun q : ℕ × List ℕ × List Bool => FYBatchState.mk q.1 q.2.1 q.2.2)
        (encPair encUnary (encPair encPermList encBits)) encFYBatchState := by fun_prop
    exact hmk.comp (hi.prod (hp.prod hc))
  have hmax_inv : ∀ (l : List ℕ) (i j : ℕ) (M : ℕ),
      (∀ z ∈ l, z ≤ M) → ∀ z ∈ listSwap l i j, z ≤ M := by
    intro l i j M hM z hz
    simp only [listSwap, List.mem_map, List.mem_range] at hz
    obtain ⟨m, _, rfl⟩ := hz
    have hget (idx : ℕ) : (l[idx]?).getD 0 ≤ M := by
      cases hq : l[idx]? with
      | none => simp
      | some v => exact hM v (List.mem_of_getElem? hq)
    split_ifs <;> exact hget _
  have henc_perm_le (l : List ℕ) (M : ℕ) (hM : ∀ z ∈ l, z ≤ M) :
      (encPermList l).length ≤ l.length * (2 * M + 1) := by
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : a ≤ M := hM a List.mem_cons_self
      have ht : (encPermList t).length ≤ t.length * (2 * M + 1) :=
        ih fun z hz => hM z (List.mem_cons_of_mem _ hz)
      rw [length_encPermList_cons, List.length_cons, Nat.add_mul, one_mul]
      omega
  have hmax_init (l : List ℕ) : ∀ z ∈ l, z ≤ (encPermList l).length := by
    induction l with
    | nil => intro z hz; simp at hz
    | cons a t ih =>
      intro z hz
      rw [length_encPermList_cons]
      rcases List.mem_cons.mp hz with rfl | hzt
      · omega
      · have := ih z hzt; omega
  have hlen_init (l : List ℕ) : l.length ≤ (encPermList l).length := by
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [length_encPermList_cons, List.length_cons]
      omega
  let inv (x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool) (t : ℕ) (st : FYBatchState) : Prop :=
    st.step ≤ x.1.2.1 + t ∧
    st.perm.length = x.1.2.2.length ∧
    (∀ z ∈ st.perm, z ≤ (encPermList x.1.2.2).length) ∧
    st.coins.length ≤ x.2.length
  let sizeBound (x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool) : ℕ :=
    2 * ((eAll x).length * (2 * (eAll x).length + 1)) + 10 * (eAll x).length + 10
  have hiter : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool =>
        (fyBatchStep x.1.1.1 (Nat.log 2 x.1.1.1 + 1))^[x.1.1.2] ⟨x.1.2.1, x.1.2.2, x.2⟩)
      eAll encFYBatchState := by
    refine (ComputableInPolyTime.iterateWith_spec
      (step := fun p : ℕ × ℕ => fyBatchStep p.1 p.2)
      (hn.prod hw) hk hinit
      computableInPolyTime_fyBatchStep inv
      (fun x => ⟨le_rfl, rfl, hmax_init x.1.2.2, le_rfl⟩)
      (fun x t st _ ⟨hs, hl, hm, hc_len⟩ => ?_)
      (size := sizeBound)
      (PolyBounded.of_forall_le 14 2 fun x => by dsimp only [sizeBound]; nlinarith)
      (fun x t st ht ⟨hs, hl, hm, hc_len⟩ => ?_)).1
    · dsimp only [fyBatchStep]
      have hdrop_le : (st.coins.drop (Nat.log 2 x.1.1.1 + 1)).length ≤ x.2.length :=
        List.length_drop.le.trans ((Nat.sub_le _ _).trans hc_len)
      split_ifs
      · exact ⟨by dsimp; omega, by simpa using hl, hmax_inv _ _ _ _ hm, hdrop_le⟩
      · exact ⟨by dsimp; omega, hl, hm, hdrop_le⟩
      · exact ⟨by dsimp; omega, hl, hm, hdrop_le⟩
    · have hlen_all : (eAll x).length =
          2 * (2 * (2 * x.1.1.1 + 1 + x.1.1.2) + 1 +
            (2 * x.1.2.1 + 1 + (encPermList x.1.2.2).length)) + 1 + x.2.length := by
        simp only [eAll, ePar, eNK, eIP, length_encPair, encUnary_apply, List.length_replicate,
          encBits_apply]
      have hx_k : x.1.1.2 ≤ (eAll x).length := by omega
      have hx_i : x.1.2.1 ≤ (eAll x).length := by omega
      have hx_p : (encPermList x.1.2.2).length ≤ (eAll x).length := by omega
      have hx_c : x.2.length ≤ (eAll x).length := by omega
      have hst_perm : (encPermList st.perm).length ≤
          (eAll x).length * (2 * (eAll x).length + 1) := by
        calc (encPermList st.perm).length
            ≤ st.perm.length * (2 * (encPermList x.1.2.2).length + 1) :=
              henc_perm_le st.perm _ hm
          _ = x.1.2.2.length * (2 * (encPermList x.1.2.2).length + 1) := by rw [hl]
          _ ≤ (encPermList x.1.2.2).length * (2 * (encPermList x.1.2.2).length + 1) :=
              Nat.mul_le_mul_right _ (hlen_init x.1.2.2)
          _ ≤ (eAll x).length * (2 * (eAll x).length + 1) :=
              Nat.mul_le_mul hx_p (by omega)
      have hst_step : st.step ≤ 2 * (eAll x).length := by omega
      have hst_coins : st.coins.length ≤ (eAll x).length := hc_len.trans hx_c
      have hst_len : (encFYBatchState st).length =
          2 * st.step + 1 + (2 * (encPermList st.perm).length + 1 + st.coins.length) := by
        simp only [encFYBatchState_apply, length_encPair, encUnary_apply, List.length_replicate,
          encBits_apply]
      rw [hst_len]
      dsimp only [sizeBound]
      omega
  have hproj : ComputableInPolyTime (fun st : FYBatchState => (st.step, st.perm))
      encFYBatchState (encPair encUnary encPermList) :=
    (by fun_prop : ComputableInPolyTime FYBatchState.step encFYBatchState encUnary).prod
      (by fun_prop : ComputableInPolyTime FYBatchState.perm encFYBatchState encPermList)
  exact hproj.comp hiter

/-- **Strict PPT certificate for `fyBatch`**: sampling the `4 * n + 4`-step Fisher–Yates batch on
inputs `(n, i, perm)` is `IsPPTOn`. -/
theorem isPPTOn_fyBatch :
    IsPPTOn (encPair encUnary (encPair encUnary encPermList)) (encPair encUnary encPermList)
      (fun q : ℕ × ℕ × List ℕ => fyBatch q.1 q.2.1 q.2.2) := by
  let eIn := encPair encUnary (encPair encUnary encPermList)
  let eSeed := encPair eIn encBits
  have hn : ComputableInPolyTime (fun q : ℕ × ℕ × List ℕ => q.1) eIn encUnary :=
    ComputableInPolyTime.fst encUnary (encPair encUnary encPermList)
  have hcount : ComputableInPolyTime
      (fun q : ℕ × ℕ × List ℕ => (4 * q.1 + 4) * (Nat.log 2 q.1 + 1)) eIn encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 4) hn) (.const 4))
      (ComputableInPolyTime.unary_succ.comp
        (ComputableInPolyTime.binary_log_two.comp (ComputableInPolyTime.unary_to_binary.comp hn)))
  have hnS : ComputableInPolyTime (fun x : (ℕ × ℕ × List ℕ) × List Bool => x.1.1) eSeed encUnary :=
    hn.comp (ComputableInPolyTime.fst eIn encBits)
  have hkS : ComputableInPolyTime
      (fun x : (ℕ × ℕ × List ℕ) × List Bool => 4 * x.1.1 + 4) eSeed encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 4) hnS) (.const 4)
  have hipS : ComputableInPolyTime (fun x : (ℕ × ℕ × List ℕ) × List Bool => x.1.2)
      eSeed (encPair encUnary encPermList) :=
    (ComputableInPolyTime.snd encUnary (encPair encUnary encPermList)).comp
      (ComputableInPolyTime.fst eIn encBits)
  have hcS : ComputableInPolyTime (fun x : (ℕ × ℕ × List ℕ) × List Bool => x.2) eSeed encBits :=
    ComputableInPolyTime.snd eIn encBits
  have hdet_raw := computableInPolyTime_fyBatchRun.comp (((hnS.prod hkS).prod hipS).prod hcS)
  have hdet_eq :
      ((fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool =>
          fyBatchRun x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2) ∘
        (fun x : (ℕ × ℕ × List ℕ) × List Bool => (((x.1.1, 4 * x.1.1 + 4), x.1.2), x.2))) =
      fun x : (ℕ × ℕ × List ℕ) × List Bool =>
        fyBatchRun x.1.1 (4 * x.1.1 + 4) x.1.2.1 x.1.2.2 x.2 := by
    funext x
    have h (k : ℕ) :
        ((fun y : ((ℕ × ℕ) × (ℕ × List ℕ)) × List Bool =>
            fyBatchRun y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2 y.2) ∘
          (fun z : (ℕ × ℕ × List ℕ) × List Bool => (((z.1.1, k), z.1.2), z.2))) x =
        fyBatchRun x.1.1 k x.1.2.1 x.1.2.2 x.2 := rfl
    exact h (4 * x.1.1 + 4)
  have hdet : ComputableInPolyTime
      (fun x : (ℕ × ℕ × List ℕ) × List Bool =>
        fyBatchRun x.1.1 (4 * x.1.1 + 4) x.1.2.1 x.1.2.2 x.2)
      eSeed (encPair encUnary encPermList) := hdet_eq ▸ hdet_raw
  have hseed := IsPPTOn.of_seeded hcount hdet
  have hfy_eq :
      (fun q : ℕ × ℕ × List ℕ =>
        (fun w =>
          (fun x : (ℕ × ℕ × List ℕ) × List Bool =>
            fyBatchRun x.1.1 (4 * x.1.1 + 4) x.1.2.1 x.1.2.2 x.2) (q, w)) <$>
          Cslib.BitString.sampleList ((4 * q.1 + 4) * (Nat.log 2 q.1 + 1))) =
      fun q : ℕ × ℕ × List ℕ => fyBatch q.1 q.2.1 q.2.2 := by
    funext q
    dsimp only [fyBatch]
  exact hfy_eq ▸ hseed

end Cslib.Probability
