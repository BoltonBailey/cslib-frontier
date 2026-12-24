/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.AnyOrder
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ExecDesignPrime
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.LogHittingSetGenerator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# Certified polynomial-time generator for multilinear any-order ROABP hitting sets

This module gives a computable, native multi-tape deterministic polynomial-time generator
`genAnyOrderHittingSet n w` producing the rational hitting set `anyOrderHittingSet F n w` of
`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/AnyOrder.lean` for `n`-variate
multilinear polynomials of split rank at most `w` across every variable split, and in particular
for multilinear any-order read-once oblivious algebraic branching programs (ROABPs) of width `w`,
over any field of characteristic zero ([Shpilka2026], Theorem 1.1).

## Relation to the literature

This delivers an intermediate polynomial-time hitting-set generator step toward #891, certifying
deterministic polynomial-time rational enumeration of the multilinear hitting set
`anyOrderHittingSet F n w` ([Shpilka2026], Theorem 1.1, in characteristic zero; see
`isHittingSet_anyOrderHittingSet` and `isHittingSet_anyOrderHittingSet_roabp`). It covers the
multilinear setting in characteristic zero only; bounded individual degree `δ > 1`
(`boundedDegreeHittingSet`), positive characteristic, and `CslibFrontierResults` registration are
outside this module's scope.

## Construction and encoding

Input parameters `(n, w)` are encoded in **unary** (`encProd encUnary encUnary`), matching the
polynomial size of the emitted list (`length_genAnyOrderHittingSet_le`,
`length_genAnyOrderHittingSet_le_poly`). Note that `genConcentratingShifts` and
`genAnyOrderHittingSet` may emit duplicate points, so their list lengths are upper bounds on the
corresponding `Finset` cardinalities; `genPerfectHashFamily` is duplicate-free and sorted
lexicographically.

1. **Prime selection (`execHashPrime`):** computes `Cslib.hashPrime s` via bounded trial division
   by reusing `execDesignPrime` at `s ^ 2 + 1` (`execHashPrime_eq`,
   `computableInPolyTime_execHashPrime`).
2. **Perfect hash family enumeration (`genPerfectHashFamily`):** recursively enumerates
   `Cslib.perfectHashFamily n r` as length-`n` lists of natural numbers below `r`, matching
   `Cslib.perfectHashFamily_eq_empty`, `Cslib.perfectHashFamily_one`, and
   `Cslib.mem_perfectHashFamily_of_two_le`, deduplicated (`List.dedup`) and sorted
   lexicographically (`List.insertionSort`) so that index `e` matches the `Lex (Fin n → Fin r)`
   order embedding in `seedPoint`. With `R = Nat.log 2 w + 1`, every `s ≤ R` satisfies
   `2 ^ (25 * s) ≤ (2 * (w + 1)) ^ 25`, which is polynomial in unary `w`, so bottom-up
   course-of-values tabulation over `s < R` and the `R + 1` prime domains `execHashPrime t`
   (`t ≤ R`) certifies `genPerfectHashFamily n r` in polynomial time for all `r ≤ R`
   (`computableInPolyTime_genPerfectHashFamily`, outputting `encNatPointList`).
3. **Concentrating shifts (`genConcentratingShifts`):** evaluates the Lagrange-interpolated
   `seedPoint` of `ConcentratingShiftSet.lean` in `ℚ` on the grid
   `s ≤ n * |P|`, `τ ≤ n * 2 ^ (⌊lg w⌋ + 1)` for `P = Cslib.perfectHashFamily n (⌊lg w⌋ + 1)`,
   matching `concentratingShifts F P` verbatim over every `[Field F] [CharZero F]`
   (`toFinset_map_genConcentratingShifts`) in polynomial time
   (`computableInPolyTime_genConcentratingShifts`, via
   `Turing.MultiTapeTM.ComputableInPolyTime.rat_prod` and
   `Turing.MultiTapeTM.ComputableInPolyTime.rat_sum`).
4. **Any-order ROABP hitting set (`genAnyOrderHittingSet`):** combines `genConcentratingShifts`
   with `genPerfectHashFamily n r`, bitmasks `mask < 2 ^ r` encoding `J : Finset (Fin r)`,
   `genLogHittingSet n (2 ^ r * w) n` (reused from `LogHittingSetGenerator.lean`), and `t ≤ n`
   for `r ≤ ⌊lg w⌋`. Casting via `ratPointToVec` reproduces `anyOrderHittingSet F n w` verbatim
   (`toFinset_map_genAnyOrderHittingSet`), transferring `isHittingSet_anyOrderHittingSet` and
   `isHittingSet_anyOrderHittingSet_roabp`, with a native multi-tape polynomial-time certificate
   from unary `(n, w)` to binary `encRatPointList` (`computableInPolyTime_genAnyOrderHittingSet`).

## Main definitions

* `Cslib.Circuits.Arithmetic.execHashPrime`: bounded-search computation of `Cslib.hashPrime`.
* `Cslib.Circuits.Arithmetic.genPerfectHashFamily`: duplicate-free, lexicographically sorted
  enumeration of `Cslib.perfectHashFamily n r`.
* `Cslib.Circuits.Arithmetic.genConcentratingShifts`: computable rational generator for
  `concentratingShifts F (Cslib.perfectHashFamily n (Nat.log 2 w + 1))`.
* `Cslib.Circuits.Arithmetic.genAnyOrderHittingSet`: computable rational generator for
  `anyOrderHittingSet F n w`.

## Main results

* `Cslib.Circuits.Arithmetic.execHashPrime_eq`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_execHashPrime`: agreement with `Cslib.hashPrime`
  and unary polynomial-time certificate.
* `Cslib.Circuits.Arithmetic.mem_genPerfectHashFamily`,
  `Cslib.Circuits.Arithmetic.nodup_genPerfectHashFamily`,
  `Cslib.Circuits.Arithmetic.length_genPerfectHashFamily`,
  `Cslib.Circuits.Arithmetic.length_genPerfectHashFamily_le`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_genPerfectHashFamily`: exact bridge to
  `Cslib.perfectHashFamily`, size bound, and polynomial-time certificate for
  `r ≤ Nat.log 2 w + 1`.
* `Cslib.Circuits.Arithmetic.mem_concentratingShifts_iff_exists_mem_genConcentratingShifts`,
  `Cslib.Circuits.Arithmetic.toFinset_map_genConcentratingShifts`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_genConcentratingShifts`: exact bridge to
  `concentratingShifts` over any `[Field F] [CharZero F]` and polynomial-time certificate.
* `Cslib.Circuits.Arithmetic.length_eq_of_mem_genAnyOrderHittingSet`,
  `Cslib.Circuits.Arithmetic.length_genAnyOrderHittingSet_le`,
  `Cslib.Circuits.Arithmetic.length_genAnyOrderHittingSet_le_poly`: exact point length and
  polynomial list-length bounds.
* `Cslib.Circuits.Arithmetic.mem_anyOrderHittingSet_iff_exists_mem_genAnyOrderHittingSet`,
  `Cslib.Circuits.Arithmetic.toFinset_map_genAnyOrderHittingSet`: exact equality with
  `anyOrderHittingSet F n w` over any `[Field F] [CharZero F]`.
* `Cslib.Circuits.Arithmetic.isHittingSet_genAnyOrderHittingSet`,
  `Cslib.Circuits.Arithmetic.isHittingSet_genAnyOrderHittingSet_roabp`,
  `Cslib.Circuits.Arithmetic.exists_mem_genAnyOrderHittingSet_eval_ne_zero`: hitting-set
  correctness for small-split-rank multilinear polynomials and multilinear any-order ROABPs.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_genAnyOrderHittingSet`: native multi-tape
  deterministic polynomial-time generation from unary `(n, w)` to binary `encRatPointList`.

## References

* [A. Shpilka, *Polynomial-size hitting sets for multilinear any-order read-once algebraic
  branching programs and for set-multilinear depth-3 circuits with constant-size variable
  sets*][Shpilka2026], ECCC TR26-314 (November 9 version), Theorem 1.1 (unrefereed preprint)
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM
open Cslib.ForMathlib.List (courseOfValues courseOfValuesVal getD_courseOfValues
  length_courseOfValues)

/-! ### Executable prime selection and perfect hash family -/

/-- Executable bounded-search computation of `Cslib.hashPrime s`, the least prime strictly greater
than `s ^ 2 + 1`, reusing `execDesignPrime`. -/
def execHashPrime (s : ℕ) : ℕ :=
  execDesignPrime (s ^ 2 + 1)

/-- `execHashPrime s` agrees with `Cslib.hashPrime s`. -/
theorem execHashPrime_eq (s : ℕ) : execHashPrime s = Cslib.hashPrime s := by
  rw [execHashPrime, execDesignPrime_eq]
  exact le_antisymm
    (designPrime_le_of_prime (Cslib.hashPrime_spec s).1 (Cslib.hashPrime_spec s).2.1)
    (Cslib.hashPrime_le_of_prime (designPrime_prime _) (lt_designPrime _))

/-- Evaluate the base-`p` linear hash map indexed by `idx` (using `D` digits) at `x`. -/
private def evalLinearHash (p D idx x : ℕ) : ℕ :=
  ((List.range D).map fun i => (idx / p ^ i % p) * (x / p ^ i % p)).sum % p

/-- Combine two recursive colourings `g₁`, `g₂` with a linear hash seed `idx` and threshold `θ`
over the domain `0, …, q - 1`. -/
private def combineHash (q s D idx θ : ℕ) (g₁ g₂ : List ℕ) : List ℕ :=
  (List.range q).map fun x =>
    let y := evalLinearHash (execHashPrime s) D idx x
    if y < θ then g₁.getD y 0 else s / 2 + g₂.getD y 0

/-- One recursive step of `genPerfectHashFamily q s` from precomputed lists `g₁s` and `g₂s` for
`(execHashPrime s, s / 2)` and `(execHashPrime s, s - s / 2)`, deduplicated and sorted in
lexicographic order. -/
private def phfStep (q s : ℕ) (g₁s g₂s : List (List ℕ)) : List (List ℕ) :=
  if q = 0 then []
  else if s = 0 then []
  else if s = 1 then [List.replicate q 0]
  else
    let p := execHashPrime s
    let D := Nat.log p q + 1
    let raw :=
      (List.range (p ^ D)).flatMap fun idx =>
        (List.range p).flatMap fun θ =>
          g₁s.flatMap fun g₁ =>
            g₂s.map fun g₂ => combineHash q s D idx θ g₁ g₂
    raw.dedup.insertionSort (· ≤ ·)

/-- Computable, duplicate-free, lexicographically sorted enumeration of
`Cslib.perfectHashFamily n r`, representing each colouring `f : Fin n → Fin r` as
`List.ofFn (fun i => (f i : ℕ))`. -/
def genPerfectHashFamily (n r : ℕ) : List (List ℕ) :=
  if _h : r < 2 then
    phfStep n r [] []
  else
    let p := execHashPrime r
    phfStep n r (genPerfectHashFamily p (r / 2)) (genPerfectHashFamily p (r - r / 2))
termination_by r

private theorem evalLinearHash_eq_sum (p D idx x : ℕ) :
    evalLinearHash p D idx x =
      (∑ i : Fin D, (idx / p ^ (i : ℕ) % p) * (x / p ^ (i : ℕ) % p)) % p := by
  rw [evalLinearHash, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Fin.sum_univ_eq_sum_range (fun i => (idx / p ^ i % p) * (x / p ^ i % p))]

private theorem mem_linearHash_iff_exists_idx {p q : ℕ} [Fact p.Prime] {u : ℕ → ℕ} :
    u ∈ Cslib.linearHash p q ↔
      ∃ idx < p ^ (Nat.log p q + 1), u = evalLinearHash p (Nat.log p q + 1) idx := by
  rw [Cslib.mem_linearHash]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨(finFunctionFinEquiv a).val, (finFunctionFinEquiv a).isLt, funext fun x => ?_⟩
    rw [evalLinearHash_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv a) i
    rw [Equiv.symm_apply_apply] at h
    rw [← h]
  · rintro ⟨idx, hidx, rfl⟩
    refine ⟨finFunctionFinEquiv.symm ⟨idx, hidx⟩, funext fun x => ?_⟩
    exact (evalLinearHash_eq_sum _ _ _ _).trans
      (congrArg (· % p) (Finset.sum_congr rfl fun i _ =>
        congrArg (· * _) (finFunctionFinEquiv_symm_apply_val ⟨idx, hidx⟩ i).symm))

private theorem combineHash_ofFn {n r idx θ : ℕ}
    (g₁ : Fin (Cslib.hashPrime r) → Fin (r / 2))
    (g₂ : Fin (Cslib.hashPrime r) → Fin (r - r / 2)) :
    let p := Cslib.hashPrime r
    let D := Nat.log p n + 1
    let u := evalLinearHash p D idx
    have hu : ∀ x, u x < p := fun _ => Nat.mod_lt _ (Cslib.hashPrime_spec r).1.pos
    combineHash n r D idx θ (List.ofFn fun i => (g₁ i : ℕ)) (List.ofFn fun i => (g₂ i : ℕ)) =
      List.ofFn fun i : Fin n =>
        if u i < θ then (g₁ ⟨u i, hu i⟩ : ℕ) else r / 2 + (g₂ ⟨u i, hu i⟩ : ℕ) := by
  intro p D u hu
  apply List.ext_getElem (by simp [combineHash])
  intro x hx₁ hx₂
  have hux : evalLinearHash (Cslib.hashPrime r) D idx x < Cslib.hashPrime r := hu x
  simp only [combineHash, List.getElem_map, List.getElem_range, execHashPrime_eq,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, List.getElem_ofFn, hux, ↓reduceDIte,
    Option.getD_some]
  rfl

private theorem mem_phfStep_of_two_le {n r : ℕ} (hn : n ≠ 0) (hr : 2 ≤ r)
    {g₁s g₂s : List (List ℕ)} {l : List ℕ} :
    l ∈ phfStep n r g₁s g₂s ↔
      ∃ idx < Cslib.hashPrime r ^ (Nat.log (Cslib.hashPrime r) n + 1),
        ∃ θ < Cslib.hashPrime r,
        ∃ g₁ ∈ g₁s, ∃ g₂ ∈ g₂s,
        combineHash n r (Nat.log (Cslib.hashPrime r) n + 1) idx θ g₁ g₂ = l := by
  have hr0 : r ≠ 0 := by omega
  have hr1 : r ≠ 1 := by omega
  simp only [phfStep, hn, hr0, hr1, ↓reduceIte, execHashPrime_eq,
    (List.perm_insertionSort (· ≤ ·) _).mem_iff, List.mem_dedup, List.mem_flatMap, List.mem_map,
    List.mem_range]

/-- Exact membership characterization of `genPerfectHashFamily n r`: its elements are precisely the
lists `List.ofFn (fun i => (f i : ℕ))` for `f ∈ Cslib.perfectHashFamily n r`. -/
theorem mem_genPerfectHashFamily {n r : ℕ} {l : List ℕ} :
    l ∈ genPerfectHashFamily n r ↔
      ∃ f ∈ Cslib.perfectHashFamily n r, l = List.ofFn fun i => (f i : ℕ) := by
  induction r using Nat.strong_induction_on generalizing n l with
  | ind r ih =>
    by_cases hn : n = 0
    · subst hn
      rw [genPerfectHashFamily, Cslib.perfectHashFamily_eq_empty (.inl rfl)]
      split_ifs <;> simp [phfStep]
    by_cases hr : r < 2
    · rw [genPerfectHashFamily, dite_eq_left hr]
      rcases r with _ | _ | r
      · simp [phfStep, hn, Cslib.perfectHashFamily_eq_empty (.inr rfl)]
      · simp [phfStep, hn, Cslib.perfectHashFamily_one hn, List.ofFn_const]
      · omega
    have hr2 : 2 ≤ r := by omega
    rw [genPerfectHashFamily, dite_eq_right hr, mem_phfStep_of_two_le hn hr2, execHashPrime_eq]
    have ih₁ := fun {l'} => ih (r / 2) (by omega) (n := Cslib.hashPrime r) (l := l')
    have ih₂ := fun {l'} => ih (r - r / 2) (by omega) (n := Cslib.hashPrime r) (l := l')
    constructor
    · rintro ⟨idx, hidx, θ, hθ, l₁, hl₁, l₂, hl₂, rfl⟩
      obtain ⟨g₁, hg₁, rfl⟩ := ih₁.mp hl₁
      obtain ⟨g₂, hg₂, rfl⟩ := ih₂.mp hl₂
      set u := evalLinearHash (Cslib.hashPrime r) (Nat.log (Cslib.hashPrime r) n + 1) idx
      have hu : u ∈ Cslib.linearHash (Cslib.hashPrime r) n :=
        mem_linearHash_iff_exists_idx.mpr ⟨idx, hidx, rfl⟩
      let f : Fin n → Fin r := fun i =>
        if u i < θ then ⟨(g₁ ⟨u i, Cslib.linearHash_lt hu i⟩ : ℕ), by omega⟩
        else ⟨r / 2 + (g₂ ⟨u i, Cslib.linearHash_lt hu i⟩ : ℕ), by omega⟩
      refine ⟨f, (Cslib.mem_perfectHashFamily_of_two_le hn hr2).mpr
        ⟨u, hu, θ, hθ, g₁, hg₁, g₂, hg₂, fun i => ?_⟩, ?_⟩
      · dsimp only [f]
        split_ifs <;> rfl
      rw [combineHash_ofFn]
      congr 1
      funext i
      dsimp only [f, u]
      split_ifs <;> rfl
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨u, hu, θ, hθ, g₁, hg₁, g₂, hg₂, hfeq⟩ :=
        (Cslib.mem_perfectHashFamily_of_two_le hn hr2).mp hf
      obtain ⟨idx, hidx, rfl⟩ := mem_linearHash_iff_exists_idx.mp hu
      refine ⟨idx, hidx, θ, hθ, _, ih₁.mpr ⟨g₁, hg₁, rfl⟩, _, ih₂.mpr ⟨g₂, hg₂, rfl⟩, ?_⟩
      rw [combineHash_ofFn]
      exact congrArg List.ofFn (funext fun i => (hfeq i).symm)

private theorem pairwise_lt_phfStep (q s : ℕ) (g₁s g₂s : List (List ℕ)) :
    (phfStep q s g₁s g₂s).Pairwise (· < ·) := by
  unfold phfStep
  split_ifs
  · exact List.Pairwise.nil
  · exact List.Pairwise.nil
  · exact List.pairwise_singleton _ _
  · have hsort : ∀ xs : List (List ℕ),
        (xs.dedup.insertionSort (· ≤ ·)).Pairwise (· < ·) := fun xs =>
      ((List.pairwise_insertionSort (· ≤ ·) xs.dedup).and
        ((List.perm_insertionSort (· ≤ ·) xs.dedup).nodup_iff.mpr (List.nodup_dedup xs))).imp
        fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
    exact hsort _

private theorem pairwise_lt_genPerfectHashFamily (n r : ℕ) :
    (genPerfectHashFamily n r).Pairwise (· < ·) := by
  rw [genPerfectHashFamily]
  split_ifs <;> exact pairwise_lt_phfStep ..

/-- `genPerfectHashFamily n r` has no duplicate entries. -/
theorem nodup_genPerfectHashFamily (n r : ℕ) : (genPerfectHashFamily n r).Nodup :=
  (pairwise_lt_genPerfectHashFamily n r).imp ne_of_lt

/-- Every colouring emitted by `genPerfectHashFamily n r` has length `n`. -/
theorem length_eq_of_mem_genPerfectHashFamily {n r : ℕ} {l : List ℕ}
    (hl : l ∈ genPerfectHashFamily n r) : l.length = n := by
  obtain ⟨_, -, rfl⟩ := mem_genPerfectHashFamily.mp hl
  exact List.length_ofFn

private theorem lt_of_mem_genPerfectHashFamily {n r c : ℕ} {l : List ℕ}
    (hl : l ∈ genPerfectHashFamily n r) (hc : c ∈ l) : c < r := by
  obtain ⟨f, -, rfl⟩ := mem_genPerfectHashFamily.mp hl
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  exact (f i).isLt

private theorem getD_getD_genPerfectHashFamily_le (n r e j : ℕ) :
    ((genPerfectHashFamily n r).getD e []).getD j 0 ≤ r := by
  by_cases he : e < (genPerfectHashFamily n r).length
  · rw [List.getD_eq_getElem _ _ he]
    set l := (genPerfectHashFamily n r)[e]
    by_cases hj : j < l.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact (lt_of_mem_genPerfectHashFamily (List.getElem_mem he) (List.getElem_mem hj)).le
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
      exact Nat.zero_le _
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt he)]
    simp

/-- `genPerfectHashFamily n r` has exact length `(Cslib.perfectHashFamily n r).card`. -/
theorem length_genPerfectHashFamily (n r : ℕ) :
    (genPerfectHashFamily n r).length = (Cslib.perfectHashFamily n r).card := by
  have hset : (genPerfectHashFamily n r).toFinset =
      (Cslib.perfectHashFamily n r).image fun f => List.ofFn fun i => (f i : ℕ) := by
    ext l
    simp only [List.mem_toFinset, Finset.mem_image, mem_genPerfectHashFamily, eq_comm]
  have hinj : Function.Injective (fun f : Fin n → Fin r => List.ofFn fun i => (f i : ℕ)) := by
    intro f g hfg
    funext i
    exact Fin.ext (congrFun (List.ofFn_injective hfg) i)
  rw [← List.toFinset_card_of_nodup (nodup_genPerfectHashFamily n r), hset,
    Finset.card_image_of_injective _ hinj]

/-- `genPerfectHashFamily n r` has at most `n * 2 ^ (25 * r)` entries. -/
theorem length_genPerfectHashFamily_le (n r : ℕ) :
    (genPerfectHashFamily n r).length ≤ n * 2 ^ (25 * r) :=
  (length_genPerfectHashFamily n r).trans_le (Cslib.card_perfectHashFamily_le n r)

private theorem toLex_lt_of_ofFn_lt {n k : ℕ} {f g : Fin n → Fin k}
    (h : List.ofFn (fun i => (f i : ℕ)) < List.ofFn (fun i => (g i : ℕ))) :
    toLex f < toLex g := by
  induction n with
  | zero =>
    simp [List.ofFn_zero] at h
  | succ n ih =>
    change List.Lex (· < ·) _ _ at h
    rw [List.ofFn_succ, List.ofFn_succ, List.cons_lex_cons_iff] at h
    rcases h with h0 | ⟨h0, htail⟩
    · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h0⟩
    · obtain ⟨i, hi, hlt⟩ := ih (f := fun j => f j.succ) (g := fun j => g j.succ) htail
      refine ⟨i.succ, fun j hj => ?_, hlt⟩
      cases j using Fin.cases with
      | zero => exact Fin.ext h0
      | succ j' => exact hi j' (Fin.succ_lt_succ_iff.mp hj)

private theorem getD_genPerfectHashFamily_eq_orderEmbOfFin (n k : ℕ)
    (e : Fin (Cslib.perfectHashFamily n k).card) (j : Fin n) :
    ((genPerfectHashFamily n k).getD e.val []).getD j.val 0 =
      (ofLex (((Cslib.perfectHashFamily n k).map toLex.toEmbedding).orderEmbOfFin
        (Finset.card_map _) e) j : ℕ) := by
  let P := Cslib.perfectHashFamily n k
  let L := genPerfectHashFamily n k
  have hlen : L.length = P.card := length_genPerfectHashFamily n k
  have ha (a : Fin P.card) : a.val < L.length := a.isLt.trans_eq hlen.symm
  have hmem (a : Fin P.card) : ∃ f ∈ P, L[a.val]'(ha a) = List.ofFn fun i => (f i : ℕ) :=
    mem_genPerfectHashFamily.mp (List.getElem_mem (ha a))
  have hlt (a : Fin P.card) (i : Fin n) : (L[a.val]'(ha a)).getD i.val 0 < k := by
    obtain ⟨f, -, hf⟩ := hmem a
    rw [hf, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
    exact (f i).isLt
  let φ : Fin P.card → Lex (Fin n → Fin k) := fun a =>
    toLex fun i => ⟨(L[a.val]'(ha a)).getD i.val 0, hlt a i⟩
  have hφ_ofFn (a : Fin P.card) :
      List.ofFn (fun i => (ofLex (φ a) i : ℕ)) = L[a.val]'(ha a) := by
    obtain ⟨f, -, hf⟩ := hmem a
    apply List.ext_getElem (by rw [List.length_ofFn, hf, List.length_ofFn])
    intro i _ hi₂
    simp only [List.getElem_ofFn, φ, ofLex_toLex]
    exact List.getD_eq_getElem _ 0 hi₂
  have hφ_eq : φ = (P.map toLex.toEmbedding).orderEmbOfFin (Finset.card_map _) := by
    refine Finset.orderEmbOfFin_unique (Finset.card_map _) (fun a => ?_) (fun a b hab => ?_)
    · obtain ⟨f, hfP, hf⟩ := hmem a
      have hfa : ofLex (φ a) = f := funext fun i => Fin.ext <| by
        dsimp only [φ, ofLex_toLex]
        rw [hf, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
      exact Finset.mem_map.mpr ⟨f, hfP, congrArg toLex hfa.symm⟩
    · refine toLex_lt_of_ofFn_lt (f := ofLex (φ a)) (g := ofLex (φ b)) ?_
      rw [hφ_ofFn a, hφ_ofFn b]
      exact List.pairwise_iff_getElem.mp (pairwise_lt_genPerfectHashFamily n k)
        a.val b.val (ha a) (ha b) hab
  change (L.getD e.val []).getD j.val 0 =
    (ofLex ((P.map toLex.toEmbedding).orderEmbOfFin (Finset.card_map _) e) j : ℕ)
  rw [← hφ_eq, List.getD_eq_getElem L [] (ha e)]
  rfl

/-! ### Concentrating-shift generator and exact bridge -/

/-- Rational evaluation of the `e`-th Lagrange basis polynomial on nodes `0, …, M - 1` at `s`. -/
private def evalLagrangeBasis (M e s : ℕ) : ℚ :=
  ((List.range M).map fun e' =>
    if e' = e then 1 else ((s : ℚ) - (e' : ℚ)) / ((e : ℚ) - (e' : ℚ))).prod

/-- Rational evaluation of the `j`-th coordinate of `seedPoint` (degree `1`) at `(s, τ)` from a
sorted, duplicate-free list `P` of colourings. -/
private def evalSeedCoord (P : List (List ℕ)) (s τ j : ℕ) : ℚ :=
  ((List.range P.length).map fun e =>
    evalLagrangeBasis P.length e s * (τ : ℚ) ^ 2 ^ (P.getD e []).getD j 0).sum

/-- Computable rational generator emitting the `n`-coordinate points of
`concentratingShifts F (Cslib.perfectHashFamily n (Nat.log 2 w + 1))`. -/
def genConcentratingShifts (n w : ℕ) : List (List ℚ) :=
  let k := Nat.log 2 w + 1
  let P := genPerfectHashFamily n k
  (List.range (n * P.length + 1)).flatMap fun s =>
    (List.range (n * 2 ^ k + 1)).map fun τ =>
      (List.range n).map fun j => evalSeedCoord P s τ j

/-- Exact number of points emitted by `genConcentratingShifts n w` (counting duplicates). -/
theorem length_genConcentratingShifts (n w : ℕ) :
    (genConcentratingShifts n w).length =
      (n * (Cslib.perfectHashFamily n (Nat.log 2 w + 1)).card + 1) *
        (n * 2 ^ (Nat.log 2 w + 1) + 1) := by
  simp [genConcentratingShifts, List.length_flatMap, List.map_const', List.sum_replicate,
    length_genPerfectHashFamily]

/-- Upper bound on `(genConcentratingShifts n w).length` matching
`card_concentratingShifts_perfectHashFamily_le`. -/
theorem length_genConcentratingShifts_le (n w : ℕ) :
    (genConcentratingShifts n w).length ≤
      (n * (n * 2 ^ (25 * (Nat.log 2 w + 1))) + 1) * (n * 2 ^ (Nat.log 2 w + 1) + 1) := by
  rw [length_genConcentratingShifts]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Cslib.card_perfectHashFamily_le _ _)) _)

/-- Every point emitted by `genConcentratingShifts n w` has length `n`. -/
theorem length_eq_of_mem_genConcentratingShifts {n w : ℕ} {pt : List ℚ}
    (hpt : pt ∈ genConcentratingShifts n w) : pt.length = n := by
  simp only [genConcentratingShifts, List.mem_flatMap, List.mem_map, List.mem_range] at hpt
  rcases hpt with ⟨_, -, _, -, rfl⟩
  simp

private theorem evalLagrangeBasis_cast {F : Type*} [Field F] [CharZero F] {M : ℕ}
    (e : Fin M) (s : ℕ) :
    ((evalLagrangeBasis M e.val s : ℚ) : F) =
      ∏ e' ∈ Finset.univ.erase e,
        ((s : F) - ((e' : ℕ) : F)) / (((e : ℕ) : F) - ((e' : ℕ) : F)) := by
  rw [evalLagrangeBasis, Rat.cast_list_prod, List.map_map,
    ← List.prod_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.prod_univ_eq_prod_range, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  simp only [Function.comp_apply, ↓reduceIte, Rat.cast_one, one_mul]
  refine Finset.prod_congr rfl fun e' he' => ?_
  have hne : e'.val ≠ e.val := Fin.val_ne_of_ne (Finset.mem_erase.mp he').1
  rw [ite_eq_right hne]
  push_cast
  rfl

private theorem evalSeedCoord_cast {F : Type*} [Field F] [CharZero F] (n k s τ : ℕ) (j : Fin n) :
    ((evalSeedCoord (genPerfectHashFamily n k) s τ j.val : ℚ) : F) =
      ((seedPoint F 1 (Cslib.perfectHashFamily n k) j).eval
        (Polynomial.C (s : F))).eval (τ : F) := by
  rw [evalSeedCoord, length_genPerfectHashFamily, Rat.cast_list_sum, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range, eval_eval_C_seedPoint]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    evalLagrangeBasis_cast e s, getD_genPerfectHashFamily_eq_orderEmbOfFin n k e j]

private theorem ratPointToVec_seedPoint {F : Type*} [Field F] [CharZero F] (n k s τ : ℕ) :
    ratPointToVec F n ((List.range n).map fun j =>
        evalSeedCoord (genPerfectHashFamily n k) s τ j) =
      fun j => ((seedPoint F 1 (Cslib.perfectHashFamily n k) j).eval
        (Polynomial.C (s : F))).eval (τ : F) := by
  funext j
  simp only [ratPointToVec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range j.isLt, Option.map_some, Option.getD_some, evalSeedCoord_cast]

/-- Exact membership equivalence between
`concentratingShifts F (Cslib.perfectHashFamily n (Nat.log 2 w + 1))` and the points emitted by
`genConcentratingShifts n w` cast into any field `F` of characteristic zero. -/
theorem mem_concentratingShifts_iff_exists_mem_genConcentratingShifts {F : Type*} [Field F]
    [CharZero F] {n w : ℕ} {v : Fin n → F} :
    v ∈ concentratingShifts F (Cslib.perfectHashFamily n (Nat.log 2 w + 1)) ↔
      ∃ pt ∈ genConcentratingShifts n w, ratPointToVec F n pt = v := by
  rw [concentratingShifts_eq, mem_boundedDegreeShifts]
  simp only [genConcentratingShifts, length_genPerfectHashFamily, mul_one, List.mem_flatMap,
    List.mem_map, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨s, hs, τ, hτ, rfl⟩
    exact ⟨_, ⟨s, hs, τ, hτ, rfl⟩, ratPointToVec_seedPoint n (Nat.log 2 w + 1) s τ⟩
  · rintro ⟨_, ⟨s, hs, τ, hτ, rfl⟩, rfl⟩
    exact ⟨s, hs, τ, hτ, ratPointToVec_seedPoint n (Nat.log 2 w + 1) s τ⟩

/-- Over any field `F` of characteristic zero, casting `genConcentratingShifts n w` into
`Fin n → F` reproduces `concentratingShifts F (Cslib.perfectHashFamily n (Nat.log 2 w + 1))`
verbatim. -/
theorem toFinset_map_genConcentratingShifts (F : Type*) [Field F] [CharZero F] (n w : ℕ)
    [DecidableEq (Fin n → F)] :
    ((genConcentratingShifts n w).map (ratPointToVec F n)).toFinset =
      concentratingShifts F (Cslib.perfectHashFamily n (Nat.log 2 w + 1)) := by
  ext v
  simp only [List.mem_toFinset, List.mem_map,
    mem_concentratingShifts_iff_exists_mem_genConcentratingShifts]

/-! ### Multilinear any-order ROABP hitting-set generator and correctness -/

/-- Combine a shift `a`, colouring `h`, colour-subset bitmask `mask`, logarithmic hitting-set
point `b`, and scalar `t` into the point `v ↦ a v + (if mask.testBit (h v) then 0 else t * b v)`. -/
private def combineAnyOrderPoint (n : ℕ) (a : List ℚ) (h : List ℕ) (mask : ℕ)
    (b : List ℚ) (t : ℕ) : List ℚ :=
  (List.range n).map fun v =>
    a.getD v 0 + if mask.testBit (h.getD v 0) then 0 else (t : ℚ) * b.getD v 0

/-- Emit all combined points for one colour count `r` from precomputed lists `shifts`, `hs`, `bs`,
and mask-range bound `M = 2 ^ r`. -/
private def genAnyOrderLayer (n : ℕ) (shifts : List (List ℚ)) (hs : List (List ℕ)) (M : ℕ)
    (bs : List (List ℚ)) : List (List ℚ) :=
  shifts.flatMap fun a =>
    hs.flatMap fun h =>
      (List.range M).flatMap fun mask =>
        bs.flatMap fun b =>
          (List.range (n + 1)).map fun t =>
            combineAnyOrderPoint n a h mask b t

/-- Computable polynomial-time hitting-set generator emitting the `n`-coordinate rational points
of `anyOrderHittingSet F n w` for multilinear any-order ROABPs of width `w`. -/
def genAnyOrderHittingSet (n w : ℕ) : List (List ℚ) :=
  let shifts := genConcentratingShifts n w
  shifts ++
    (List.range (Nat.log 2 w + 1)).flatMap fun r =>
      genAnyOrderLayer n shifts (genPerfectHashFamily n r) (2 ^ r)
        (genLogHittingSet n (2 ^ r * w) n)

/-- Every point emitted by `genAnyOrderHittingSet n w` has length `n`. -/
theorem length_eq_of_mem_genAnyOrderHittingSet {n w : ℕ} {pt : List ℚ}
    (hpt : pt ∈ genAnyOrderHittingSet n w) : pt.length = n := by
  simp only [genAnyOrderHittingSet, List.mem_append, List.mem_flatMap, genAnyOrderLayer,
    List.mem_map] at hpt
  rcases hpt with hpt | ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl⟩
  · exact length_eq_of_mem_genConcentratingShifts hpt
  · simp [combineAnyOrderPoint]

private theorem length_genAnyOrderLayer (n : ℕ) (shifts : List (List ℚ)) (hs : List (List ℕ))
    (M : ℕ) (bs : List (List ℚ)) :
    (genAnyOrderLayer n shifts hs M bs).length =
      shifts.length * (hs.length * (M * (bs.length * (n + 1)))) := by
  simp [genAnyOrderLayer, List.length_flatMap, List.map_const', List.sum_replicate]

/-- Upper bound on `(genAnyOrderHittingSet n w).length` matching `card_anyOrderHittingSet_le`. -/
theorem length_genAnyOrderHittingSet_le (n w : ℕ) :
    (genAnyOrderHittingSet n w).length ≤
      (n * (n * 2 ^ (25 * (Nat.log 2 w + 1))) + 1) * (n * 2 ^ (Nat.log 2 w + 1) + 1) *
        (1 + ∑ r ∈ Finset.range (Nat.log 2 w + 1), n * 2 ^ (25 * r) *
          (2 ^ r * ((n * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (n + 1)))) := by
  simp only [genAnyOrderHittingSet, List.length_append, List.length_flatMap,
    length_genAnyOrderLayer, length_genLogHittingSet]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Finset.mul_sum]
  have hfactor : ∀ A S : ℕ, A + A * S = A * (1 + S) := fun A S => by ring
  rw [hfactor]
  refine Nat.mul_le_mul (length_genConcentratingShifts_le n w)
    (Nat.add_le_add_left (Finset.sum_le_sum fun r _ => ?_) 1)
  exact Nat.mul_le_mul_right _ (length_genPerfectHashFamily_le n r)

private theorem two_pow_le_of_le_log_succ {w c : ℕ} (hc : c ≤ Nat.log 2 w + 1) :
    2 ^ c ≤ 2 * (w + 1) := by
  calc 2 ^ c ≤ 2 ^ (Nat.log 2 w + 1) := Nat.pow_le_pow_right (by decide) hc
    _ = 2 * 2 ^ Nat.log 2 w := pow_succ' 2 _
    _ ≤ 2 * (w + 1) := Nat.mul_le_mul_left 2 (Nat.pow_log_le_add_one 2 w)

/-- Explicit closed-form polynomial bound on the number of points emitted by
`genAnyOrderHittingSet n w`. -/
theorem length_genAnyOrderHittingSet_le_poly (n w : ℕ) :
    (genAnyOrderHittingSet n w).length ≤ 2 ^ 26 * (n + 1) ^ 7 * (w + 1) ^ 57 := by
  set L := Nat.log 2 w
  have hW : 1 ≤ w + 1 := Nat.succ_pos w
  have hL : 2 ^ L ≤ w + 1 := Nat.pow_log_le_add_one 2 w
  have hL1 : 2 ^ (L + 1) ≤ 2 * (w + 1) := two_pow_le_of_le_log_succ le_rfl
  have hLle : L + 1 ≤ w + 1 := Nat.add_le_add_right (Nat.log_le_self 2 w) 1
  have h1 : n * (n * 2 ^ (25 * (L + 1))) + 1 ≤ 2 ^ 25 * (n + 1) ^ 2 * (w + 1) ^ 25 := by
    have hp : 2 ^ (25 * (L + 1)) ≤ 2 ^ 25 * (w + 1) ^ 25 := by
      rw [mul_comm 25, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left hL1 25
    have hpos : 1 ≤ 2 ^ 25 * (w + 1) ^ 25 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc n * (n * 2 ^ (25 * (L + 1))) + 1
        ≤ n * (n * (2 ^ 25 * (w + 1) ^ 25)) + 2 ^ 25 * (w + 1) ^ 25 := by gcongr
      _ = (n ^ 2 + 1) * (2 ^ 25 * (w + 1) ^ 25) := by ring
      _ ≤ (n + 1) ^ 2 * (2 ^ 25 * (w + 1) ^ 25) :=
          Nat.mul_le_mul_right _ (by nlinarith only [Nat.zero_le n])
      _ = 2 ^ 25 * (n + 1) ^ 2 * (w + 1) ^ 25 := by ring
  have h2 : n * 2 ^ (L + 1) + 1 ≤ 2 * (n + 1) * (w + 1) := by
    nlinarith [Nat.mul_le_mul_left n hL1]
  have hterm : ∀ r ∈ Finset.range (L + 1),
      n * 2 ^ (25 * r) * (2 ^ r * ((n * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (n + 1))) ≤
        n * (n + 1) ^ 3 * (w + 1) ^ 30 := by
    intro r hr
    have hr' : 2 ^ r ≤ w + 1 :=
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).trans hL
    have hr25 : 2 ^ (25 * r) ≤ (w + 1) ^ 25 := by
      rw [mul_comm 25, pow_mul]
      exact Nat.pow_le_pow_left hr' 25
    have hrw : 2 ^ r * w ≤ (w + 1) ^ 2 := by nlinarith
    have hW24 : (w + 1) ^ 2 ≤ (w + 1) ^ 4 := Nat.pow_le_pow_right hW (by decide)
    have hB : n * (2 ^ r * w) ^ 2 + 2 ^ r * w ≤ (n + 1) * (w + 1) ^ 4 := by
      calc n * (2 ^ r * w) ^ 2 + 2 ^ r * w
          ≤ n * ((w + 1) ^ 2) ^ 2 + (w + 1) ^ 2 := by gcongr
        _ = n * (w + 1) ^ 4 + (w + 1) ^ 2 := by ring
        _ ≤ n * (w + 1) ^ 4 + (w + 1) ^ 4 := by gcongr
        _ = (n + 1) * (w + 1) ^ 4 := by ring
    have hlog : n * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1 ≤ (n + 1) ^ 2 * (w + 1) ^ 4 := by
      have hpos : 1 ≤ (n + 1) * (w + 1) ^ 4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith [Nat.mul_le_mul_left n hB]
    calc n * 2 ^ (25 * r) * (2 ^ r * ((n * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (n + 1)))
        ≤ n * (w + 1) ^ 25 * ((w + 1) * ((n + 1) ^ 2 * (w + 1) ^ 4 * (n + 1))) := by gcongr
      _ = n * (n + 1) ^ 3 * (w + 1) ^ 30 := by ring
  have h3 : 1 + ∑ r ∈ Finset.range (L + 1), n * 2 ^ (25 * r) *
      (2 ^ r * ((n * (n * (2 ^ r * w) ^ 2 + 2 ^ r * w) + 1) * (n + 1))) ≤
        (n + 1) ^ 4 * (w + 1) ^ 31 := by
    have hpos : 1 ≤ (n + 1) ^ 3 * (w + 1) ^ 31 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 1 + ∑ r ∈ Finset.range (L + 1), _
        ≤ 1 + ∑ _r ∈ Finset.range (L + 1), n * (n + 1) ^ 3 * (w + 1) ^ 30 :=
          Nat.add_le_add_left (Finset.sum_le_sum hterm) 1
      _ = 1 + (L + 1) * (n * (n + 1) ^ 3 * (w + 1) ^ 30) := by simp
      _ ≤ (n + 1) ^ 3 * (w + 1) ^ 31 + (w + 1) * (n * (n + 1) ^ 3 * (w + 1) ^ 30) := by gcongr
      _ = (n + 1) ^ 4 * (w + 1) ^ 31 := by ring
  calc (genAnyOrderHittingSet n w).length
      ≤ _ := length_genAnyOrderHittingSet_le n w
    _ ≤ (2 ^ 25 * (n + 1) ^ 2 * (w + 1) ^ 25) * (2 * (n + 1) * (w + 1)) *
          ((n + 1) ^ 4 * (w + 1) ^ 31) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = 2 ^ 26 * (n + 1) ^ 7 * (w + 1) ^ 57 := by ring

private theorem ratPointToVec_combineAnyOrderPoint {F : Type*} [Field F] [CharZero F]
    {n r : ℕ} (a b : List ℚ) (h : Fin n → Fin r) (mask t : ℕ) (J : Finset (Fin r))
    (hJ : ∀ c : Fin r, mask.testBit c.val = true ↔ c ∈ J) :
    ratPointToVec F n (combineAnyOrderPoint n a (List.ofFn fun i => (h i : ℕ)) mask b t) =
      fun v => ratPointToVec F n a v +
        if h v ∈ J then 0 else (t : F) * ratPointToVec F n b v := by
  funext v
  simp only [ratPointToVec, combineAnyOrderPoint, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range v.isLt, Option.map_some, Option.getD_some, List.getElem?_ofFn, v.isLt,
    ↓reduceDIte, Rat.cast_add]
  congr 1
  by_cases hv : h v ∈ J
  · rw [ite_eq_left ((hJ (h v)).mpr hv), ite_eq_left hv, Rat.cast_zero]
  · rw [ite_eq_right (mt (hJ (h v)).mp hv), ite_eq_right hv, Rat.cast_mul, Rat.cast_natCast]

/-- Exact membership equivalence between `anyOrderHittingSet F n w` and the points emitted by
`genAnyOrderHittingSet n w` cast into any field `F` of characteristic zero. -/
theorem mem_anyOrderHittingSet_iff_exists_mem_genAnyOrderHittingSet {F : Type*} [Field F]
    [CharZero F] {n w : ℕ} {v : Fin n → F} :
    v ∈ anyOrderHittingSet F n w ↔
      ∃ pt ∈ genAnyOrderHittingSet n w, ratPointToVec F n pt = v := by
  rw [mem_anyOrderHittingSet]
  simp only [genAnyOrderHittingSet, genAnyOrderLayer, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_range]
  constructor
  · rintro (hv | ⟨r, hr, a, ha, h, hh, J, b, hb, t, ht, rfl⟩)
    · obtain ⟨pt, hpt, hvec⟩ :=
        mem_concentratingShifts_iff_exists_mem_genConcentratingShifts.mp hv
      exact ⟨pt, .inl hpt, hvec⟩
    · obtain ⟨pa, hpa, rfl⟩ :=
        mem_concentratingShifts_iff_exists_mem_genConcentratingShifts.mp ha
      obtain ⟨pb, hpb, rfl⟩ := mem_logHittingSet_iff_exists_mem_genLogHittingSet.mp hb
      let mask := Nat.ofBits fun c : Fin r => decide (c ∈ J)
      have hJ : ∀ c : Fin r, mask.testBit c.val = true ↔ c ∈ J := fun c => by
        simp [mask, Nat.testBit_ofBits_lt _ _ c.isLt]
      refine ⟨_, .inr ⟨r, Nat.lt_succ_of_le hr, pa, hpa, List.ofFn fun i => (h i : ℕ),
        mem_genPerfectHashFamily.mpr ⟨h, hh, rfl⟩, mask, Nat.ofBits_lt_two_pow _, pb, hpb,
        t, Nat.lt_succ_of_le ht, rfl⟩, ?_⟩
      exact ratPointToVec_combineAnyOrderPoint pa pb h mask t J hJ
  · rintro ⟨pt, hpt | ⟨r, hr, pa, hpa, lh, hlh, mask, -, pb, hpb, t, ht, rfl⟩, hvec⟩
    · exact .inl (mem_concentratingShifts_iff_exists_mem_genConcentratingShifts.mpr
        ⟨pt, hpt, hvec⟩)
    · obtain ⟨h, hh, rfl⟩ := mem_genPerfectHashFamily.mp hlh
      let J : Finset (Fin r) := Finset.univ.filter fun c => mask.testBit c.val = true
      refine .inr ⟨r, Nat.lt_succ_iff.mp hr, ratPointToVec F n pa,
        mem_concentratingShifts_iff_exists_mem_genConcentratingShifts.mpr ⟨pa, hpa, rfl⟩,
        h, hh, J, ratPointToVec F n pb,
        mem_logHittingSet_iff_exists_mem_genLogHittingSet.mpr ⟨pb, hpb, rfl⟩,
        t, Nat.lt_succ_iff.mp ht, ?_⟩
      rw [← hvec]
      exact ratPointToVec_combineAnyOrderPoint pa pb h mask t J (fun c => by simp [J])

/-- Over any field `F` of characteristic zero, casting `genAnyOrderHittingSet n w` into `Fin n → F`
reproduces `anyOrderHittingSet F n w` verbatim. -/
theorem toFinset_map_genAnyOrderHittingSet (F : Type*) [Field F] [CharZero F] (n w : ℕ)
    [DecidableEq (Fin n → F)] :
    ((genAnyOrderHittingSet n w).map (ratPointToVec F n)).toFinset = anyOrderHittingSet F n w := by
  ext v
  simp only [List.mem_toFinset, List.mem_map,
    mem_anyOrderHittingSet_iff_exists_mem_genAnyOrderHittingSet]

/-- **Hitting-set correctness for multilinear polynomials of small split rank:** over any field `F`
of characteristic zero, the points emitted by `genAnyOrderHittingSet n w` hit every nonzero
multilinear `n`-variate polynomial of split rank at most `w` across every variable split. -/
theorem isHittingSet_genAnyOrderHittingSet (F : Type*) [Field F] [CharZero F] (n w : ℕ)
    [DecidableEq (Fin n → F)] :
    IsHittingSet (((genAnyOrderHittingSet n w).map (ratPointToVec F n)).toFinset)
      {f | (∀ i, f.degreeOf i ≤ 1) ∧
        ∀ U : Finset (Fin n), MvPolynomial.SplitRankLE (U : Set (Fin n)) w f} := by
  rw [toFinset_map_genAnyOrderHittingSet]
  exact isHittingSet_anyOrderHittingSet

/-- **Hitting-set correctness for multilinear any-order ROABPs** ([Shpilka2026], Theorem 1.1, in
characteristic zero): over any field `F` of characteristic zero, the points emitted by
`genAnyOrderHittingSet n w` hit every nonzero multilinear `n`-variate polynomial computed by
width-`w` read-once oblivious algebraic branching programs in every variable order. -/
theorem isHittingSet_genAnyOrderHittingSet_roabp (F : Type*) [Field F] [CharZero F] (n w : ℕ)
    [DecidableEq (Fin n → F)] :
    IsHittingSet (((genAnyOrderHittingSet n w).map (ratPointToVec F n)).toFinset)
      {f | (∀ i, f.degreeOf i ≤ 1) ∧ IsAnyOrderROABP w f} := by
  rw [toFinset_map_genAnyOrderHittingSet]
  exact isHittingSet_anyOrderHittingSet_roabp

/-- Explicit witness form of `isHittingSet_genAnyOrderHittingSet_roabp`: every nonzero multilinear
polynomial in `n` variables computed by width-`w` any-order ROABPs over a characteristic-zero field
`F` evaluates nonzero on at least one length-`n` point emitted by `genAnyOrderHittingSet n w`. -/
theorem exists_mem_genAnyOrderHittingSet_eval_ne_zero {F : Type*} [Field F] [CharZero F]
    {n w : ℕ} {f : MvPolynomial (Fin n) F} (hmul : ∀ i, f.degreeOf i ≤ 1)
    (hroabp : IsAnyOrderROABP w f) (hf0 : f ≠ 0) :
    ∃ pt ∈ genAnyOrderHittingSet n w,
      pt.length = n ∧ MvPolynomial.eval (ratPointToVec F n pt) f ≠ 0 := by
  obtain ⟨v, hv, hne⟩ := isHittingSet_anyOrderHittingSet_roabp (F := F) f ⟨hmul, hroabp⟩ hf0
  obtain ⟨pt, hpt, rfl⟩ := mem_anyOrderHittingSet_iff_exists_mem_genAnyOrderHittingSet.mp hv
  exact ⟨pt, hpt, length_eq_of_mem_genAnyOrderHittingSet hpt, hne⟩

/-! ### Native multi-tape polynomial-time certificates -/

/-- `execHashPrime` is computable in deterministic polynomial time on unary naturals. -/
@[fun_prop]
theorem computableInPolyTime_execHashPrime :
    ComputableInPolyTime execHashPrime encUnary encUnary :=
  computableInPolyTime_execDesignPrime.comp (g := fun s : ℕ => s ^ 2 + 1) (by polytime)

/-- Power `2 ^ c` capped to `2 * (w + 1)` so it is computable in unary from unary `w` and binary
`c`, agreeing with `2 ^ c` whenever `c ≤ Nat.log 2 w + 1`. -/
private def cappedTwoPow (w c : ℕ) : ℕ :=
  min (2 * (w + 1)) (2 ^ min (Nat.log 2 w + 1) c)

private theorem cappedTwoPow_eq {w c : ℕ} (hc : c ≤ Nat.log 2 w + 1) :
    cappedTwoPow w c = 2 ^ c := by
  rw [cappedTwoPow, Nat.min_eq_right hc, Nat.min_eq_right (two_pow_le_of_le_log_succ hc)]

private theorem computableInPolyTime_cappedTwoPow {α : Type} {encIn : α ↪ List Bool}
    {w c : α → ℕ} (hw : ComputableInPolyTime w encIn encUnary)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => cappedTwoPow (w x) (c x)) encIn encUnary := by
  have hlog : ComputableInPolyTime (fun x => Nat.log 2 (w x) + 1) encIn encUnary := by polytime
  have hcap : ComputableInPolyTime (fun x => 2 * (w x + 1)) encIn encUnary := by polytime
  exact .binary_min_unary' hcap
    (ComputableInPolyTime.binary_two_pow.comp (.binary_min_unary' hlog hc))

private theorem hashLog_eq_findGreatest (s q : ℕ) :
    Nat.log (execHashPrime s) q = Nat.findGreatest (fun k => execHashPrime s ^ k ≤ q) q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hp : 1 < execHashPrime s := execHashPrime_eq s ▸ (Cslib.hashPrime_spec s).1.one_lt
  have hle : Nat.log (execHashPrime s) q ≤ q := Nat.log_le_self _ q
  have hpow : execHashPrime s ^ Nat.log (execHashPrime s) q ≤ q :=
    Nat.pow_log_le_self _ hq.ne'
  exact le_antisymm (Nat.le_findGreatest hle hpow)
    (Nat.le_log_of_pow_le hp
      (Nat.findGreatest_spec (P := fun k => execHashPrime s ^ k ≤ q) hle hpow))

private theorem computableInPolyTime_hashLog {α : Type} {encIn : α ↪ List Bool}
    {s q : α → ℕ} (hs : ComputableInPolyTime s encIn encUnary)
    (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun x => Nat.log (execHashPrime (s x)) (q x)) encIn encUnary := by
  have hpred : ComputableInPolyTime
      (fun z : α × ℕ => decide (execHashPrime (s z.1) ^ z.2 ≤ q z.1))
      (encProd encIn encUnary) encBool := by
    have hp : ComputableInPolyTime (fun z : α × ℕ => execHashPrime (s z.1))
        (encProd encIn encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (computableInPolyTime_execHashPrime.comp (by polytime))
    have hq' : ComputableInPolyTime (fun z : α × ℕ => q z.1)
        (encProd encIn encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    exact .binary_le' (.binary_pow' hp (by polytime)) hq'
  exact (ComputableInPolyTime.findGreatest hq hpred).of_enc_eq fun x =>
    congrArg encUnary (hashLog_eq_findGreatest (s x) (q x))

private theorem computableInPolyTime_hashSeedCount {α : Type} {encIn : α ↪ List Bool}
    {s q : α → ℕ} (hs : ComputableInPolyTime s encIn encUnary)
    (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime
      (fun x => execHashPrime (s x) ^ (Nat.log (execHashPrime (s x)) (q x) + 1))
      encIn encUnary := by
  have hp : ComputableInPolyTime (fun x => execHashPrime (s x)) encIn encUnary := by polytime
  have hlog := computableInPolyTime_hashLog hs hq
  have hD : ComputableInPolyTime (fun x => Nat.log (execHashPrime (s x)) (q x) + 1)
      encIn encUnary := by polytime
  have hcap : ComputableInPolyTime (fun x => execHashPrime (s x) * (q x + 1))
      encIn encUnary := by polytime
  have hpow := ComputableInPolyTime.binary_pow'
    (ComputableInPolyTime.unary_to_binary.comp hp) hD
  refine (ComputableInPolyTime.binary_min_unary' hcap hpow).of_enc_eq fun x =>
    congrArg encUnary (Nat.min_eq_right ?_).symm
  rcases Nat.eq_zero_or_pos (q x) with h0 | hpos
  · simp [h0]
  · rw [pow_succ']
    exact Nat.mul_le_mul_left _
      ((Nat.pow_log_le_self _ hpos.ne').trans (Nat.le_succ _))

/-- Inputs `(s, D, idx, x)` for evaluating `evalLinearHash (execHashPrime s) D idx x`. -/
private structure HashEvalIn where
  /-- Colour count `s` determining the prime `execHashPrime s`. -/
  s : ℕ
  /-- Number of base-`p` digits `D`. -/
  D : ℕ
  /-- Linear-hash seed index `idx`. -/
  idx : ℕ
  /-- Domain point `x`. -/
  x : ℕ

private enc_structure encHashEvalIn : HashEvalIn where
  s : encUnary,
  D : encUnary,
  idx : encUnary,
  x : encUnary

private theorem computableInPolyTime_evalHashIdx :
    ComputableInPolyTime
      (fun z : HashEvalIn => evalLinearHash (execHashPrime z.s) z.D z.idx z.x)
      encHashEvalIn encUnary := by
  have hpU : ComputableInPolyTime (fun z : HashEvalIn => execHashPrime z.s)
      encHashEvalIn encUnary :=
    computableInPolyTime_execHashPrime.comp (by polytime)
  have hterm : ComputableInPolyTime
      (fun y : HashEvalIn × ℕ =>
        (y.1.idx / execHashPrime y.1.s ^ y.2 % execHashPrime y.1.s) *
          (y.1.x / execHashPrime y.1.s ^ y.2 % execHashPrime y.1.s))
      (encProd encHashEvalIn encUnary) encNat := by
    have hp := ComputableInPolyTime.unary_to_binary.comp
      (hpU.comp (.fst encHashEvalIn encUnary))
    have hpi := ComputableInPolyTime.binary_pow' hp (.snd encHashEvalIn encUnary)
    have hidx : ComputableInPolyTime (fun y : HashEvalIn × ℕ => y.1.idx)
        (encProd encHashEvalIn encUnary) encNat := by polytime
    have hx : ComputableInPolyTime (fun y : HashEvalIn × ℕ => y.1.x)
        (encProd encHashEvalIn encUnary) encNat := by polytime
    exact .binary_mul' (.binary_mod' (.binary_div' hidx hpi) hp)
      (.binary_mod' (.binary_div' hx hpi) hp)
  have hsum : ComputableInPolyTime
      (fun z : HashEvalIn =>
        ((List.range z.D).map fun i =>
          (z.idx / execHashPrime z.s ^ i % execHashPrime z.s) *
            (z.x / execHashPrime z.s ^ i % execHashPrime z.s)).sum)
      encHashEvalIn encNat :=
    ComputableInPolyTime.binary_sum.comp (.listTabulate (by polytime) hterm)
  have hmod := ComputableInPolyTime.binary_mod' hsum
    (ComputableInPolyTime.unary_to_binary.comp hpU)
  refine (ComputableInPolyTime.binary_min_unary' hpU hmod).of_enc_eq fun z =>
    congrArg encUnary (Nat.min_eq_right ?_).symm
  have hpos : 0 < execHashPrime z.s := execHashPrime_eq z.s ▸ (Cslib.hashPrime_spec z.s).1.pos
  exact (Nat.mod_lt _ hpos).le

/-- Inputs for `combineHash`. -/
private structure CombineHashIn where
  /-- Domain size `q`. -/
  q : ℕ
  /-- Colour count `s`. -/
  s : ℕ
  /-- Base-`p` digit count `D`. -/
  D : ℕ
  /-- Linear-hash seed index `idx`. -/
  idx : ℕ
  /-- Split threshold `θ`. -/
  θ : ℕ
  /-- Left recursive colouring `g₁`. -/
  g₁ : List ℕ
  /-- Right recursive colouring `g₂`. -/
  g₂ : List ℕ

private abbrev encNatCoordList : List ℕ ↪ List Bool := encList encNat
private abbrev encRatCoordList : List ℚ ↪ List Bool := encList encRat

private enc_structure encCombineHashIn : CombineHashIn where
  q : encUnary,
  s : encUnary,
  D : encUnary,
  idx : encUnary,
  θ : encUnary,
  g₁ : encNatCoordList,
  g₂ : encNatCoordList

private theorem computableInPolyTime_combineHash :
    ComputableInPolyTime
      (fun c : CombineHashIn => combineHash c.q c.s c.D c.idx c.θ c.g₁ c.g₂)
      encCombineHashIn (encList encNat) := by
  have hy : ComputableInPolyTime
      (fun z : CombineHashIn × ℕ => evalLinearHash (execHashPrime z.1.s) z.1.D z.1.idx z.2)
      (encProd encCombineHashIn encUnary) encUnary :=
    computableInPolyTime_evalHashIdx.comp
      (g := fun z : CombineHashIn × ℕ => HashEvalIn.mk z.1.s z.1.D z.1.idx z.2) (by polytime)
  have hbody : ComputableInPolyTime
      (fun z : CombineHashIn × ℕ =>
        let y := evalLinearHash (execHashPrime z.1.s) z.1.D z.1.idx z.2
        if y < z.1.θ then z.1.g₁.getD y 0 else z.1.s / 2 + z.1.g₂.getD y 0)
      (encProd encCombineHashIn encUnary) encNat := by
    have hθ : ComputableInPolyTime (fun z : CombineHashIn × ℕ => z.1.θ)
        (encProd encCombineHashIn encUnary) encUnary := by polytime
    have hlt := ComputableInPolyTime.unary_lt.comp (hy.prod hθ)
    have hg1 := ComputableInPolyTime.listGetDWithInput (encA := encNat)
      (list := fun z : CombineHashIn × ℕ => z.1.g₁) (by polytime) hy 0
    have hg2 := ComputableInPolyTime.listGetDWithInput (encA := encNat)
      (list := fun z : CombineHashIn × ℕ => z.1.g₂) (by polytime) hy 0
    have hhalf : ComputableInPolyTime (fun z : CombineHashIn × ℕ => z.1.s / 2)
        (encProd encCombineHashIn encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.unary_div_const 2).comp (by polytime))
    simpa only [Function.comp_apply, decide_eq_true_eq] using
      ComputableInPolyTime.ite' hlt hg1 (.binary_add' hhalf hg2)
  exact .listTabulate (by polytime) hbody

/-- Inputs `(q, s, g₁s, g₂s)` for `phfStep`. -/
private structure PhfStepIn where
  /-- Domain size `q`. -/
  q : ℕ
  /-- Colour count `s`. -/
  s : ℕ
  /-- Precomputed family for `(execHashPrime s, s / 2)`. -/
  g₁s : List (List ℕ)
  /-- Precomputed family for `(execHashPrime s, s - s / 2)`. -/
  g₂s : List (List ℕ)

private enc_structure encPhfStepIn : PhfStepIn where
  q : encUnary,
  s : encUnary,
  g₁s : encNatPointList,
  g₂s : encNatPointList

/-- Context for the inner loop of `phfStep` after fixing `(q, s, p, D, g₁s, g₂s)`. -/
private structure PhfLoopCtx where
  /-- Domain size `q`. -/
  q : ℕ
  /-- Colour count `s`. -/
  s : ℕ
  /-- Prime `p = execHashPrime s`. -/
  p : ℕ
  /-- Digit count `D = Nat.log p q + 1`. -/
  D : ℕ
  /-- Left recursive family. -/
  g₁s : List (List ℕ)
  /-- Right recursive family. -/
  g₂s : List (List ℕ)

private enc_structure encPhfLoopCtx : PhfLoopCtx where
  q : encUnary,
  s : encUnary,
  p : encUnary,
  D : encUnary,
  g₁s : encNatPointList,
  g₂s : encNatPointList

private theorem computableInPolyTime_phfRaw :
    ComputableInPolyTime
      (fun c : PhfLoopCtx =>
        (List.range (execHashPrime c.s ^ (Nat.log (execHashPrime c.s) c.q + 1))).flatMap fun idx =>
          (List.range c.p).flatMap fun θ =>
            c.g₁s.flatMap fun g₁ =>
              c.g₂s.map fun g₂ => combineHash c.q c.s c.D idx θ g₁ g₂)
      encPhfLoopCtx encNatPointList := by
  have hseeds := computableInPolyTime_hashSeedCount
    (encIn := encPhfLoopCtx) (s := PhfLoopCtx.s) (q := PhfLoopCtx.q) (by polytime) (by polytime)
  refine .flatMapWithInput (ComputableInPolyTime.range.comp hseeds) ?_
  refine .flatMapWithInput (by polytime) ?_
  refine .flatMapWithInput (by polytime) ?_
  refine .mapWithInput (by polytime) ?_
  exact computableInPolyTime_combineHash.comp
    (g := fun z : (((PhfLoopCtx × ℕ) × ℕ) × List ℕ) × List ℕ =>
      CombineHashIn.mk z.1.1.1.1.q z.1.1.1.1.s z.1.1.1.1.D z.1.1.1.2 z.1.1.2 z.1.2 z.2)
    (by polytime)

private theorem computableInPolyTime_phfStep :
    ComputableInPolyTime
      (fun z : PhfStepIn => phfStep z.q z.s z.g₁s z.g₂s)
      encPhfStepIn encNatPointList := by
  have hq : ComputableInPolyTime PhfStepIn.q encPhfStepIn encUnary := by polytime
  have hs : ComputableInPolyTime PhfStepIn.s encPhfStepIn encUnary := by polytime
  have hp := computableInPolyTime_execHashPrime.comp hs
  have hD := ComputableInPolyTime.unary_add' (computableInPolyTime_hashLog hs hq) (.const 1)
  have hctx : ComputableInPolyTime
      (fun z : PhfStepIn =>
        PhfLoopCtx.mk z.q z.s (execHashPrime z.s) (Nat.log (execHashPrime z.s) z.q + 1)
          z.g₁s z.g₂s)
      encPhfStepIn encPhfLoopCtx := by polytime
  have hdedup := ComputableInPolyTime.dedup (computableInPolyTime_phfRaw.comp hctx)
  have hrel : ComputableInPolyTime
      (fun z : (PhfStepIn × List ℕ) × List ℕ => decide (z.1.2 ≤ z.2))
      (encCapturedComparison encPhfStepIn (encList encNat)) encBool :=
    (ComputableInPolyTime.list_lex_le .binary_lt).comp
      (((ComputableInPolyTime.fst _ _).snd').prod (.snd _ _))
  have hsort := ComputableInPolyTime.insertionSortWithInput (r := fun _ a b => a ≤ b) hdedup hrel
  have hone : ComputableInPolyTime (fun z : PhfStepIn => [List.replicate z.q 0])
      encPhfStepIn encNatPointList :=
    .cons' (.replicate hq (.const 0)) (.const [])
  have hq0 := ComputableInPolyTime.decide_eq' hq (.const 0)
  have hs0 := ComputableInPolyTime.decide_eq' hs (.const 0)
  have hs1 := ComputableInPolyTime.decide_eq' hs (.const 1)
  simpa only [phfStep, Function.comp_def, decide_eq_true_eq] using
    ComputableInPolyTime.ite' hq0 (.const [])
      (.ite' hs0 (.const []) (.ite' hs1 hone hsort))

/-- Evaluate one `phfStep` using a course-of-values table `T` whose row `s'` stores
`genPerfectHashFamily (execHashPrime t) s'` at index `t`. -/
private def phfFromTable (T : List (List (List (List ℕ)))) (q s : ℕ) : List (List ℕ) :=
  phfStep q s ((T.getD (s / 2) []).getD s []) ((T.getD (s - s / 2) []).getD s [])

/-- Course-of-values step producing row `s = T.length` over prime domains `execHashPrime t` for
`t = 0, …, R`. -/
private def phfTableStep (R : ℕ) (T : List (List (List (List ℕ)))) : List (List (List ℕ)) :=
  (List.range (R + 1)).map fun t => phfFromTable T (execHashPrime t) T.length

/-- Bottom-up table of `genPerfectHashFamily (execHashPrime t) s` for `s < R` and `t ≤ R`. -/
private def phfTable (R : ℕ) : List (List (List (List ℕ))) :=
  courseOfValues (phfTableStep R) R

private theorem phfFromTable_eq_of_rows {R q s : ℕ} {T : List (List (List (List ℕ)))}
    (hsR : s ≤ R)
    (hrows : ∀ s' < s, T.getD s' [] =
      (List.range (R + 1)).map fun t => genPerfectHashFamily (execHashPrime t) s') :
    phfFromTable T q s = genPerfectHashFamily q s := by
  by_cases hs : s < 2
  · rw [genPerfectHashFamily, dite_eq_left hs, phfFromTable]
    rcases s with _ | _ | s
    · simp [phfStep]
    · simp [phfStep]
    · omega
  · have hs2 : 2 ≤ s := by omega
    have hlt1 : s / 2 < s := by omega
    have hlt2 : s - s / 2 < s := by omega
    have hsR' : s < R + 1 := Nat.lt_succ_of_le hsR
    rw [phfFromTable, hrows _ hlt1, hrows _ hlt2, genPerfectHashFamily, dite_eq_right hs]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hsR',
      Option.map_some, Option.getD_some]

private theorem courseOfValuesVal_phfTableStep (R : ℕ) :
    ∀ s ≤ R, courseOfValuesVal (phfTableStep R) s =
      (List.range (R + 1)).map fun t => genPerfectHashFamily (execHashPrime t) s := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hsR
    rw [courseOfValuesVal, phfTableStep, length_courseOfValues]
    refine List.map_congr_left fun t _ => phfFromTable_eq_of_rows hsR fun s' hs' => ?_
    rw [getD_courseOfValues _ _ hs', ih s' hs' (hs'.le.trans hsR)]

private theorem phfFromTable_phfTable {R q r : ℕ} (hr : r ≤ R) :
    phfFromTable (phfTable R) q r = genPerfectHashFamily q r :=
  phfFromTable_eq_of_rows hr fun s' hs' => by
    rw [phfTable, getD_courseOfValues _ _ (hs'.trans_le hr),
      courseOfValuesVal_phfTableStep R s' (hs'.le.trans hr)]

private theorem computableInPolyTime_phfFromTable {α : Type} {encIn : α ↪ List Bool}
    {T : α → List (List (List (List ℕ)))} {q s : α → ℕ}
    (hT : ComputableInPolyTime T encIn (encList (encList encNatPointList)))
    (hq : ComputableInPolyTime q encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun x => phfFromTable (T x) (q x) (s x)) encIn encNatPointList := by
  have hhalf := (ComputableInPolyTime.unary_div_const 2).comp hs
  have hrem := ComputableInPolyTime.unary_sub' hs hhalf
  have hg1 := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hT hhalf []) hs []
  have hg2 := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hT hrem []) hs []
  exact computableInPolyTime_phfStep.comp
    (g := fun x => PhfStepIn.mk (q x) (s x)
      (((T x).getD (s x / 2) []).getD (s x) [])
      (((T x).getD (s x - s x / 2) []).getD (s x) []))
    (by polytime)

private theorem length_enc_phfTableRow_le (w s : ℕ) (hs : s < Nat.log 2 w + 1) :
    let M := w + 1
    let P := 2 * (M ^ 2 + 1)
    (encList encNatPointList
      (courseOfValuesVal (phfTableStep (Nat.log 2 w + 1)) s)).length ≤
      (M + 1) * (2 * (P * (2 * M) ^ 25 * (2 * (P * (2 * M + 1)) + 1)) + 1) := by
  intro M P
  set R := Nat.log 2 w + 1
  have hRM : R ≤ M := Nat.add_le_add_right (Nat.log_le_self 2 w) 1
  rw [courseOfValuesVal_phfTableStep R s hs.le]
  have hrowLen : ((List.range (R + 1)).map fun t =>
      genPerfectHashFamily (execHashPrime t) s).length ≤ M + 1 := by
    rw [List.length_map, List.length_range]
    exact Nat.add_le_add_right hRM 1
  refine length_encList_le_mul encNatPointList hrowLen fun fam hfam => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hfam
  have htM : t ≤ M := (Nat.lt_succ_iff.mp (List.mem_range.mp ht)).trans hRM
  have hpP : execHashPrime t ≤ P := by
    rw [execHashPrime_eq]
    refine (Cslib.hashPrime_spec t).2.2.trans ?_
    dsimp only [P]
    gcongr
  have h2s : 2 ^ (25 * s) ≤ (2 * M) ^ 25 := by
    rw [mul_comm 25, pow_mul]
    exact Nat.pow_le_pow_left (two_pow_le_of_le_log_succ hs.le) 25
  refine length_encList_le_mul (encList encNat)
    ((length_genPerfectHashFamily_le _ _).trans (Nat.mul_le_mul hpP h2s)) fun l hl => ?_
  refine length_encList_le_mul encNat
    ((length_eq_of_mem_genPerfectHashFamily hl).trans_le hpP) fun c hc => ?_
  have hcM : c ≤ M := (lt_of_mem_genPerfectHashFamily hl hc).le.trans (hs.le.trans hRM)
  simpa only [encNat_apply, Nat.size_eq_bits_len] using (Nat.size_le_self c).trans hcM

private theorem computableInPolyTime_phfTable :
    ComputableInPolyTime (fun w : ℕ => phfTable (Nat.log 2 w + 1))
      encUnary (encList (encList encNatPointList)) := by
  have hR : ComputableInPolyTime (fun w : ℕ => Nat.log 2 w + 1) encUnary encUnary := by polytime
  have hstep : ComputableInPolyTime
      (fun z : ℕ × List (List (List (List ℕ))) => phfTableStep z.1 z.2)
      (encProd encUnary (encList (encList encNatPointList))) (encList encNatPointList) := by
    refine .listTabulate (by polytime) ?_
    have hT : ComputableInPolyTime
        (fun y : (ℕ × List (List (List (List ℕ)))) × ℕ => y.1.2)
        (encProd (encProd encUnary (encList (encList encNatPointList))) encUnary)
        (encList (encList encNatPointList)) := by polytime
    exact computableInPolyTime_phfFromTable hT
      (computableInPolyTime_execHashPrime.comp (by polytime))
      ((ComputableInPolyTime.length_list (encList encNatPointList)).comp hT)
  refine ComputableInPolyTime.courseOfValuesWith (par := fun w => Nat.log 2 w + 1)
    (count := fun w => Nat.log 2 w + 1) (step := phfTableStep) hR hR hstep
    (elemBound := fun w =>
      let M := w + 1
      let P := 2 * (M ^ 2 + 1)
      (M + 1) * (2 * (P * (2 * M) ^ 25 * (2 * (P * (2 * M + 1)) + 1)) + 1))
    (by growth_poly) (fun w s hs => length_enc_phfTableRow_le w s hs)

/-- **Polynomial-time perfect hash family generation:** whenever `n`, `r`, and `w` are computable
in unary and `r x ≤ Nat.log 2 (w x) + 1` for every input `x`, `genPerfectHashFamily (n x) (r x)` is
computable in deterministic polynomial time (outputting `encNatPointList`). -/
theorem computableInPolyTime_genPerfectHashFamily {α : Type} {encIn : α ↪ List Bool}
    {n r w : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hrw : ∀ x, r x ≤ Nat.log 2 (w x) + 1) :
    ComputableInPolyTime (fun x => genPerfectHashFamily (n x) (r x)) encIn encNatPointList :=
  (computableInPolyTime_phfFromTable (computableInPolyTime_phfTable.comp hw) hn hr).of_enc_eq
    fun x => congrArg encNatPointList (phfFromTable_phfTable (hrw x)).symm

/-- Inputs `(M, e, s)` for `evalLagrangeBasis`. -/
private structure LagrangeIn where
  /-- Number of interpolation nodes `M`. -/
  M : ℕ
  /-- Basis index `e`. -/
  e : ℕ
  /-- Evaluation point `s`. -/
  s : ℕ

private enc_structure encLagrangeIn : LagrangeIn where
  M : encUnary,
  e : encUnary,
  s : encUnary

private theorem computableInPolyTime_evalLagrangeBasis :
    ComputableInPolyTime
      (fun z : LagrangeIn => evalLagrangeBasis z.M z.e z.s) encLagrangeIn encRat := by
  have hterm : ComputableInPolyTime
      (fun y : LagrangeIn × ℕ =>
        if y.2 = y.1.e then (1 : ℚ)
        else ((y.1.s : ℚ) - (y.2 : ℚ)) / ((y.1.e : ℚ) - (y.2 : ℚ)))
      (encProd encLagrangeIn encUnary) encRat := by
    have he : ComputableInPolyTime (fun y : LagrangeIn × ℕ => y.1.e)
        (encProd encLagrangeIn encUnary) encUnary := by polytime
    have hs : ComputableInPolyTime (fun y : LagrangeIn × ℕ => y.1.s)
        (encProd encLagrangeIn encUnary) encUnary := by polytime
    have he' : ComputableInPolyTime (fun y : LagrangeIn × ℕ => y.2)
        (encProd encLagrangeIn encUnary) encUnary := .snd _ _
    have toRat (f : LagrangeIn × ℕ → ℕ)
        (hf : ComputableInPolyTime f (encProd encLagrangeIn encUnary) encUnary) :
        ComputableInPolyTime (fun y => (f y : ℚ)) (encProd encLagrangeIn encUnary) encRat :=
      ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hf)
    have hfrac := ComputableInPolyTime.rat_div'
      (.rat_sub' (toRat _ hs) (toRat _ he')) (.rat_sub' (toRat _ he) (toRat _ he'))
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite' (.decide_eq' he' he) (.const 1) hfrac
  exact ComputableInPolyTime.rat_prod.comp (.listTabulate (by polytime) hterm)

/-- Inputs `(P, w, s, τ, j)` for capped evaluation of `evalSeedCoord`. -/
private structure SeedCoordIn where
  /-- Sorted, duplicate-free colouring list `P`. -/
  P : List (List ℕ)
  /-- Width parameter `w` capping `2 ^ c ≤ 2 * (w + 1)`. -/
  w : ℕ
  /-- Seed evaluation point `s`. -/
  s : ℕ
  /-- Curve evaluation point `τ`. -/
  τ : ℕ
  /-- Coordinate index `j`. -/
  j : ℕ

private enc_structure encSeedCoordIn : SeedCoordIn where
  P : encNatPointList,
  w : encUnary,
  s : encUnary,
  τ : encUnary,
  j : encUnary

private theorem computableInPolyTime_evalSeedCoordCapped :
    ComputableInPolyTime
      (fun z : SeedCoordIn =>
        ((List.range z.P.length).map fun e =>
          evalLagrangeBasis z.P.length e z.s *
            (z.τ : ℚ) ^ cappedTwoPow z.w ((z.P.getD e []).getD z.j 0)).sum)
      encSeedCoordIn encRat := by
  have hM : ComputableInPolyTime (fun z : SeedCoordIn => z.P.length) encSeedCoordIn encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp (by polytime)
  have hterm : ComputableInPolyTime
      (fun y : SeedCoordIn × ℕ =>
        evalLagrangeBasis y.1.P.length y.2 y.1.s *
          (y.1.τ : ℚ) ^ cappedTwoPow y.1.w ((y.1.P.getD y.2 []).getD y.1.j 0))
      (encProd encSeedCoordIn encUnary) encRat := by
    have hM' : ComputableInPolyTime (fun y : SeedCoordIn × ℕ => y.1.P.length)
        (encProd encSeedCoordIn encUnary) encUnary := hM.comp (.fst _ _)
    have hlagIn : ComputableInPolyTime
        (fun y : SeedCoordIn × ℕ => LagrangeIn.mk y.1.P.length y.2 y.1.s)
        (encProd encSeedCoordIn encUnary) encLagrangeIn := by polytime
    have hlag := computableInPolyTime_evalLagrangeBasis.comp hlagIn
    have hrow := ComputableInPolyTime.listGetDWithInput (encA := encList encNat)
      (encIn := encProd encSeedCoordIn encUnary)
      (list := fun y : SeedCoordIn × ℕ => y.1.P) (by polytime) (.snd _ _) []
    have hc := ComputableInPolyTime.listGetDWithInput (encA := encNat) hrow
      (index := fun y : SeedCoordIn × ℕ => y.1.j) (by polytime) 0
    have hexp := computableInPolyTime_cappedTwoPow
      (w := fun y : SeedCoordIn × ℕ => y.1.w) (by polytime) hc
    have hτ : ComputableInPolyTime (fun y : SeedCoordIn × ℕ => (y.1.τ : ℚ))
        (encProd encSeedCoordIn encUnary) encRat :=
      ComputableInPolyTime.rat_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp (by polytime))
    exact .rat_mul' hlag (.rat_pow' hτ hexp)
  exact ComputableInPolyTime.rat_sum.comp (.listTabulate hM hterm)

/-- Context `(n, w, P, T)` for `genConcentratingShifts`. -/
private structure ShiftsCtx where
  /-- Number of variables `n`. -/
  n : ℕ
  /-- Width parameter `w`. -/
  w : ℕ
  /-- Precomputed `genPerfectHashFamily n (Nat.log 2 w + 1)`. -/
  P : List (List ℕ)
  /-- Upper bound `n * 2 ^ (Nat.log 2 w + 1) + 1` on `τ`. -/
  T : ℕ

private enc_structure encShiftsCtx : ShiftsCtx where
  n : encUnary,
  w : encUnary,
  P : encNatPointList,
  T : encUnary

/-- **Deterministic polynomial-time concentrating-shift generator:** on unary `(n, w)`,
`genConcentratingShifts n w` is computable in deterministic polynomial time on a multi-tape Turing
machine, outputting binary-encoded rational points (`encRatPointList`). -/
@[fun_prop]
theorem computableInPolyTime_genConcentratingShifts :
    ComputableInPolyTime (fun p : ℕ × ℕ => genConcentratingShifts p.1 p.2)
      (encProd encUnary encUnary) encRatPointList := by
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encProd encUnary encUnary) encUnary :=
    .fst _ _
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encProd encUnary encUnary) encUnary :=
    .snd _ _
  have hk := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_log_two.comp hw) (.const 1)
  have hP := computableInPolyTime_genPerfectHashFamily hn hk hw (fun _ => le_rfl)
  have h2k := computableInPolyTime_cappedTwoPow hw
    (ComputableInPolyTime.unary_to_binary.comp hk)
  have hctx : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ShiftsCtx.mk p.1 p.2 (genPerfectHashFamily p.1 (Nat.log 2 p.2 + 1))
          (p.1 * cappedTwoPow p.2 (Nat.log 2 p.2 + 1) + 1))
      (encProd encUnary encUnary) encShiftsCtx := by polytime
  have hgrid : ComputableInPolyTime
      (fun c : ShiftsCtx =>
        (List.range (c.n * c.P.length + 1)).flatMap fun s : ℕ =>
          (List.range c.T).map fun τ : ℕ =>
            (List.range c.n).map fun j : ℕ =>
              ((List.range c.P.length).map fun e : ℕ =>
                evalLagrangeBasis c.P.length e s *
                  (τ : ℚ) ^ cappedTwoPow c.w ((c.P.getD e []).getD j 0)).sum)
      encShiftsCtx encRatPointList := by
    refine .flatMapWithInput (by polytime) ?_
    refine .mapWithInput (by polytime) ?_
    refine .mapWithInput (by polytime) ?_
    have hsc : ComputableInPolyTime
        (fun z : ((ShiftsCtx × ℕ) × ℕ) × ℕ =>
          SeedCoordIn.mk z.1.1.1.P z.1.1.1.w z.1.1.2 z.1.2 z.2)
        (encProd (encProd (encProd encShiftsCtx encUnary) encUnary) encUnary)
        encSeedCoordIn := by polytime
    exact computableInPolyTime_evalSeedCoordCapped.comp hsc
  refine (hgrid.comp hctx).of_enc_eq fun p => congrArg encRatPointList ?_
  simp only [Function.comp_apply, genConcentratingShifts, evalSeedCoord, cappedTwoPow_eq le_rfl]
  refine congrArg List.flatten (List.map_congr_left fun s _ =>
    List.map_congr_left fun τ _ => List.map_congr_left fun j _ =>
      congrArg List.sum (List.map_congr_left fun e _ => ?_))
  rw [cappedTwoPow_eq (getD_getD_genPerfectHashFamily_le p.1 (Nat.log 2 p.2 + 1) e j)]

/-- Inputs for `combineAnyOrderPoint`. -/
private structure CombinePointIn where
  /-- Number of variables `n`. -/
  n : ℕ
  /-- Shift point `a`. -/
  a : List ℚ
  /-- Colouring `h`. -/
  h : List ℕ
  /-- Colour-subset bitmask `mask`. -/
  mask : ℕ
  /-- Logarithmic hitting-set point `b`. -/
  b : List ℚ
  /-- Scalar `t`. -/
  t : ℕ

private enc_structure encCombinePointIn : CombinePointIn where
  n : encUnary,
  a : encRatCoordList,
  h : encNatCoordList,
  mask : encUnary,
  b : encRatCoordList,
  t : encUnary

private theorem computableInPolyTime_combineAnyOrderPoint :
    ComputableInPolyTime
      (fun c : CombinePointIn => combineAnyOrderPoint c.n c.a c.h c.mask c.b c.t)
      encCombinePointIn (encList encRat) := by
  have hbody : ComputableInPolyTime
      (fun z : CombinePointIn × ℕ =>
        z.1.a.getD z.2 0 +
          if z.1.mask.testBit (z.1.h.getD z.2 0) then 0 else (z.1.t : ℚ) * z.1.b.getD z.2 0)
      (encProd encCombinePointIn encUnary) encRat := by
    have ha := ComputableInPolyTime.listGetDWithInput (encA := encRat)
      (encIn := encProd encCombinePointIn encUnary)
      (list := fun z : CombinePointIn × ℕ => z.1.a) (by polytime) (.snd _ _) 0
    have hb := ComputableInPolyTime.listGetDWithInput (encA := encRat)
      (encIn := encProd encCombinePointIn encUnary)
      (list := fun z : CombinePointIn × ℕ => z.1.b) (by polytime) (.snd _ _) 0
    have hh := ComputableInPolyTime.listGetDWithInput (encA := encNat)
      (encIn := encProd encCombinePointIn encUnary)
      (list := fun z : CombinePointIn × ℕ => z.1.h) (by polytime) (.snd _ _) 0
    have hbit := ComputableInPolyTime.binary_testBit_binary
      (n := fun z : CombinePointIn × ℕ => z.1.mask) (by polytime) hh
    have ht : ComputableInPolyTime (fun z : CombinePointIn × ℕ => (z.1.t : ℚ))
        (encProd encCombinePointIn encUnary) encRat :=
      ComputableInPolyTime.rat_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp (by polytime))
    exact .rat_add' ha (.ite hbit (.const 0) (.rat_mul' ht hb))
  exact .listTabulate (by polytime) hbody

/-- Inputs for `genAnyOrderLayer`. -/
private structure AnyOrderLayerIn where
  /-- Number of variables `n`. -/
  n : ℕ
  /-- Precomputed concentrating shifts. -/
  shifts : List (List ℚ)
  /-- Precomputed perfect hash family for `r` colours. -/
  hs : List (List ℕ)
  /-- Bitmask range bound `M = 2 ^ r`. -/
  M : ℕ
  /-- Precomputed logarithmic hitting set for rank `2 ^ r * w`. -/
  bs : List (List ℚ)

private enc_structure encAnyOrderLayerIn : AnyOrderLayerIn where
  n : encUnary,
  shifts : encRatPointList,
  hs : encNatPointList,
  M : encUnary,
  bs : encRatPointList

private theorem computableInPolyTime_genAnyOrderLayer :
    ComputableInPolyTime
      (fun c : AnyOrderLayerIn => genAnyOrderLayer c.n c.shifts c.hs c.M c.bs)
      encAnyOrderLayerIn encRatPointList := by
  refine .flatMapWithInput (by polytime) ?_
  refine .flatMapWithInput (by polytime) ?_
  refine .flatMapWithInput (by polytime) ?_
  refine .flatMapWithInput (by polytime) ?_
  refine .mapWithInput (by polytime) ?_
  exact computableInPolyTime_combineAnyOrderPoint.comp
    (g := fun z : ((((AnyOrderLayerIn × List ℚ) × List ℕ) × ℕ) × List ℚ) × ℕ =>
      CombinePointIn.mk z.1.1.1.1.1.n z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2 z.2)
    (by polytime)

/-- Outer context `(n, w, shifts)` for `genAnyOrderHittingSet`. -/
private structure AnyOrderCtx where
  /-- Number of variables `n`. -/
  n : ℕ
  /-- Width parameter `w`. -/
  w : ℕ
  /-- Precomputed concentrating shifts. -/
  shifts : List (List ℚ)

private enc_structure encAnyOrderCtx : AnyOrderCtx where
  n : encUnary,
  w : encUnary,
  shifts : encRatPointList

/-- **Deterministic polynomial-time multilinear any-order ROABP hitting-set generator:** on unary
`(n, w)` (`encProd encUnary encUnary`), `genAnyOrderHittingSet n w` is computable in deterministic
polynomial time on a multi-tape Turing machine, producing binary-encoded rational points
(`encRatPointList`). -/
@[fun_prop]
theorem computableInPolyTime_genAnyOrderHittingSet :
    ComputableInPolyTime (fun p : ℕ × ℕ => genAnyOrderHittingSet p.1 p.2)
      (encProd encUnary encUnary) encRatPointList := by
  have hshifts := computableInPolyTime_genConcentratingShifts
  have hctx : ComputableInPolyTime
      (fun p : ℕ × ℕ => AnyOrderCtx.mk p.1 p.2 (genConcentratingShifts p.1 p.2))
      (encProd encUnary encUnary) encAnyOrderCtx := by polytime
  have hlayer : ComputableInPolyTime
      (fun z : AnyOrderCtx × ℕ =>
        genAnyOrderLayer z.1.n z.1.shifts
          (genPerfectHashFamily z.1.n (min z.2 (Nat.log 2 z.1.w + 1)))
          (cappedTwoPow z.1.w z.2)
          (genLogHittingSet z.1.n (cappedTwoPow z.1.w z.2 * z.1.w) z.1.n))
      (encProd encAnyOrderCtx encUnary) encRatPointList := by
    have hn : ComputableInPolyTime (fun z : AnyOrderCtx × ℕ => z.1.n)
        (encProd encAnyOrderCtx encUnary) encUnary := by polytime
    have hw : ComputableInPolyTime (fun z : AnyOrderCtx × ℕ => z.1.w)
        (encProd encAnyOrderCtx encUnary) encUnary := by polytime
    have hr : ComputableInPolyTime
        (fun z : AnyOrderCtx × ℕ => min z.2 (Nat.log 2 z.1.w + 1))
        (encProd encAnyOrderCtx encUnary) encUnary :=
      ComputableInPolyTime.unary_min.comp ((ComputableInPolyTime.snd _ _).prod
        (.unary_add' (ComputableInPolyTime.unary_log_two.comp hw) (.const 1)))
    have hhs := computableInPolyTime_genPerfectHashFamily hn hr hw (fun _ => min_le_right _ _)
    have hM := computableInPolyTime_cappedTwoPow hw
      (ComputableInPolyTime.unary_to_binary.comp (.snd encAnyOrderCtx encUnary))
    have hbsIn : ComputableInPolyTime
        (fun z : AnyOrderCtx × ℕ => (z.1.n, cappedTwoPow z.1.w z.2 * z.1.w, z.1.n))
        (encProd encAnyOrderCtx encUnary) (encProd encUnary (encProd encUnary encUnary)) := by
      polytime
    have hbs := computableInPolyTime_genLogHittingSet.comp hbsIn
    exact computableInPolyTime_genAnyOrderLayer.comp
      (g := fun z : AnyOrderCtx × ℕ =>
        AnyOrderLayerIn.mk z.1.n z.1.shifts
          (genPerfectHashFamily z.1.n (min z.2 (Nat.log 2 z.1.w + 1)))
          (cappedTwoPow z.1.w z.2)
          (genLogHittingSet z.1.n (cappedTwoPow z.1.w z.2 * z.1.w) z.1.n))
      (by polytime)
  have hrange : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (Nat.log 2 p.2 + 1))
      (encProd encUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (.unary_add' (ComputableInPolyTime.unary_log_two.comp (.snd _ _)) (.const 1))
  have hrest := ComputableInPolyTime.flatMapWith hlayer hctx hrange
  refine (ComputableInPolyTime.listAppend' hshifts hrest).of_enc_eq fun p =>
    congrArg encRatPointList ?_
  simp only [genAnyOrderHittingSet]
  congr 1
  refine congrArg List.flatten (List.map_congr_left fun r hr => ?_)
  have hrle : r ≤ Nat.log 2 p.2 + 1 := (List.mem_range.mp hr).le
  rw [Nat.min_eq_left hrle, cappedTwoPow_eq hrle]

end Cslib.Circuits.Arithmetic

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib.Circuits.Arithmetic

-- Concrete prime-search check: `execHashPrime 2 = 7` and `execHashPrime 3 = 11`.
private example : execHashPrime 2 = 7 ∧ execHashPrime 3 = 11 := by
  decide

-- Concrete recursive perfect-hash-family check (`n = 2, r = 2`, exercising `execHashPrime 2 = 7`,
-- linear hashing, deduplication, and lexicographic sorting).
private example : genPerfectHashFamily 2 2 = [[0, 0], [0, 1], [1, 1]] := by
  have hpExec : execHashPrime 2 = 7 := by decide
  have hp : Cslib.hashPrime 2 = 7 := (execHashPrime_eq 2).symm.trans hpExec
  have h1 : genPerfectHashFamily 7 1 = [List.replicate 7 0] := by
    rw [genPerfectHashFamily, dite_eq_left (by decide)]
    rfl
  have hcomb (idx θ : ℕ) (hidx : idx < 7) :
      combineHash 2 2 1 idx θ (List.replicate 7 0) (List.replicate 7 0) =
        [if 0 < θ then 0 else 1, if idx < θ then 0 else 1] := by
    have hget (y : ℕ) : (List.replicate 7 0).getD y 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    simp only [combineHash, evalLinearHash, hpExec, hget]
    simp [List.range_succ, Nat.mod_eq_of_lt hidx]
  have hpw2 : ([[0, 0], [0, 1], [1, 1]] : List (List ℕ)).Pairwise (· < ·) := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.Lex.cons (List.Lex.rel (by decide))
      · rw [List.mem_singleton.mp hx]
        exact List.Lex.rel (by decide)
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact List.Lex.rel (by decide)
  have hperm : (genPerfectHashFamily 2 2).Perm [[0, 0], [0, 1], [1, 1]] := by
    refine (List.perm_ext_iff_of_nodup (nodup_genPerfectHashFamily 2 2) (hpw2.imp ne_of_lt)).mpr
      fun l => ?_
    rw [genPerfectHashFamily, dite_eq_right (by decide),
      mem_phfStep_of_two_le (by decide) (by decide)]
    simp only [hpExec, hp, show (2 : ℕ) / 2 = 1 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
      show Nat.log 7 2 = 0 by decide, zero_add, pow_one, h1,
      exists_eq_left, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨idx, hidx, θ, -, rfl⟩
      rw [hcomb idx θ hidx]
      by_cases hθ0 : 0 < θ
      · by_cases hlt : idx < θ
        · simp [hθ0, hlt]
        · simp [hθ0, hlt]
      · simp [hθ0, show ¬ idx < θ by omega]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, 1, by decide, (hcomb 0 1 (by decide)).trans (by decide)⟩
      · exact ⟨1, by decide, 1, by decide, (hcomb 1 1 (by decide)).trans (by decide)⟩
      · exact ⟨0, by decide, 0, by decide, (hcomb 0 0 (by decide)).trans (by decide)⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim)
    (pairwise_lt_genPerfectHashFamily 2 2) hpw2

-- Boundary check (`n = 0`): for zero variables, only the single empty point `[]` is emitted.
private example (w : ℕ) : genAnyOrderHittingSet 0 w = [[]] := by
  have hP (r : ℕ) : genPerfectHashFamily 0 r = [] := by
    rw [genPerfectHashFamily]
    split_ifs <;> simp [phfStep]
  simp [genAnyOrderHittingSet, genConcentratingShifts, genAnyOrderLayer, hP]

-- Boundary check (`w = 0`): `Nat.log 2 0 = 0` and `genPerfectHashFamily n 0 = []`, so only the
-- concentrating shifts are emitted.
private example (n : ℕ) : genAnyOrderHittingSet n 0 = genConcentratingShifts n 0 := by
  have hP : genPerfectHashFamily n 0 = [] := by
    rw [genPerfectHashFamily, dite_eq_left (by decide)]
    simp [phfStep]
  simp [genAnyOrderHittingSet, genAnyOrderLayer, hP]

-- Concrete check (`n = 2, w = 1`): `genAnyOrderHittingSet 2 1` emits 15 points and casts onto
-- `anyOrderHittingSet ℚ 2 1 = {(τ, τ) | τ < 5}`.
private example :
    (genAnyOrderHittingSet 2 1).length = 15 ∧
      ((genAnyOrderHittingSet 2 1).map (ratPointToVec ℚ 2)).toFinset =
        anyOrderHittingSet ℚ 2 1 ∧
      ((genAnyOrderHittingSet 2 1).map (ratPointToVec ℚ 2)).toFinset =
        (Finset.range 5).image (fun (τ : ℕ) (_ : Fin 2) => (τ : ℚ)) := by
  have hP1 : genPerfectHashFamily 2 1 = [[0, 0]] := by
    rw [genPerfectHashFamily, dite_eq_left (by decide)]
    rfl
  have hP0 : genPerfectHashFamily 2 0 = [] := by
    rw [genPerfectHashFamily, dite_eq_left (by decide)]
    rfl
  have hlog : Nat.log 2 1 = 0 := by decide
  have hlist : genAnyOrderHittingSet 2 1 =
      (List.range 3).flatMap fun _ : ℕ =>
        (List.range 5).map fun τ : ℕ => [(τ : ℚ), (τ : ℚ)] := by
    simp [genAnyOrderHittingSet, genConcentratingShifts, genAnyOrderLayer, hlog, hP1, hP0,
      evalSeedCoord, evalLagrangeBasis, List.range_succ]
  refine ⟨by simp [hlist, List.length_flatMap], toFinset_map_genAnyOrderHittingSet ℚ 2 1, ?_⟩
  ext v
  simp only [List.mem_toFinset, List.mem_map, hlist, List.mem_flatMap, List.mem_range,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨_, -, τ, hτ, rfl⟩, rfl⟩
    exact ⟨τ, hτ, funext fun i => by fin_cases i <;> simp [ratPointToVec]⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨[(τ : ℚ), (τ : ℚ)], ⟨0, by decide, τ, hτ, rfl⟩,
      funext fun i => by fin_cases i <;> simp [ratPointToVec]⟩

-- Non-vacuity check (`n = 2, w = 1` over `ℚ`): `genAnyOrderHittingSet 2 1` hits the nonzero
-- multilinear width-1 any-order ROABP polynomial `(X 0 - 1) * X 1` (which vanishes at `(0, 0)`
-- and `(1, 1)`).
private example :
    ∃ pt ∈ genAnyOrderHittingSet 2 1, pt.length = 2 ∧
      MvPolynomial.eval (ratPointToVec ℚ 2 pt)
        (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) - 1) * MvPolynomial.X 1) ≠ 0 := by
  let p : Fin 2 → Polynomial ℚ := ![Polynomial.X - 1, Polynomial.X]
  let f : MvPolynomial (Fin 2) ℚ :=
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) - 1) * MvPolynomial.X 1
  have hmul : ∀ i : Fin 2, f.degreeOf i ≤ 1 := by
    intro i
    fin_cases i
    · refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
      have h0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) - 1).degreeOf 0 ≤ 1 :=
        (MvPolynomial.degreeOf_sub_le 0 _ _).trans (by simp)
      have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).degreeOf 0 = 0 := by
        simp [MvPolynomial.degreeOf_X]
      omega
    · refine (MvPolynomial.degreeOf_mul_le 1 _ _).trans ?_
      have h0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) - 1).degreeOf 1 ≤ 0 :=
        (MvPolynomial.degreeOf_sub_le 1 _ _).trans (by simp [MvPolynomial.degreeOf_X])
      have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).degreeOf 1 ≤ 1 := by simp
      omega
  have hroabp : IsAnyOrderROABP 1 f := by
    intro l hnd hall
    let M : Fin 2 → Matrix (Fin 1) (Fin 1) (Polynomial ℚ) := fun i => Matrix.of fun _ _ => p i
    refine ⟨M, 0, 0, ?_⟩
    have hprod : ∀ m : List (Fin 2),
        roabpProd M m 0 0 =
          (m.map fun i =>
            Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) (p i)).prod := by
      intro m
      induction m with
      | nil => simp [roabpProd]
      | cons a m ih =>
        dsimp only [roabpProd] at ih ⊢
        rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.map_apply, List.map_cons, List.prod_cons]
        exact congrArg _ ih
    have hperm : l.Perm [0, 1] :=
      (List.perm_ext_iff_of_nodup hnd (by decide)).mpr fun i => by
        fin_cases i <;> simp [hall]
    rw [hprod, (hperm.map _).prod_eq]
    simp [f, p]
  have hf0 : f ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (2 : ℚ))) h0
    norm_num [f] at h
  exact exists_mem_genAnyOrderHittingSet_eval_ne_zero hmul hroabp hf0

end Cslib.Circuits.Arithmetic
