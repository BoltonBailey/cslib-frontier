/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.Basic
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.PiLex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PrimeSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Certified polynomial-time enumeration of perfect hash families

Provides a computable, duplicate-free, lexicographically sorted enumeration
`Cslib.Complexity.genPerfectHashFamily n r : List (List ℕ)` of
`Cslib.perfectHashFamily n r`
(`CslibFrontier/Foundations/Combinatorics/PerfectHashFamily/Basic.lean`) together with its native
multi-tape deterministic polynomial-time certificate.

## Construction and encoding

1. **Prime selection (`execHashPrime`):** computes `Cslib.hashPrime s` via the shared bounded
   ascending prime search `Cslib.leastPrimeIn` over `[s ^ 2 + 2, 2 * (s ^ 2 + 1)]`
   (`execHashPrime_eq`, `computableInPolyTime_execHashPrime`).
2. **Perfect hash family enumeration (`genPerfectHashFamily`):** recursively enumerates
   `Cslib.perfectHashFamily n r` as length-`n` lists of natural numbers below `r`, matching
   `Cslib.perfectHashFamily_eq_empty`, `Cslib.perfectHashFamily_one`, and
   `Cslib.mem_perfectHashFamily_of_two_le`, deduplicated (`List.dedup`) and sorted
   lexicographically (`List.insertionSort`) so that index `e` matches the `Lex (Fin n → Fin r)`
   order embedding (`getD_genPerfectHashFamily_eq_orderEmbOfFin`). With `R = Nat.log 2 w + 1`,
   every `s ≤ R` satisfies `2 ^ (25 * s) ≤ (2 * (w + 1)) ^ 25`, which is polynomial in unary `w`,
   so bottom-up course-of-values tabulation over `s < R` and the `R + 1` prime domains
   `execHashPrime t` (`t ≤ R`) certifies `genPerfectHashFamily n r` in polynomial time for all
   `r ≤ R` (`computableInPolyTime_genPerfectHashFamily`, outputting `encList (encList encNat)`).

## Main definitions

* `Cslib.Complexity.execHashPrime`: bounded-search computation of `Cslib.hashPrime`.
* `Cslib.Complexity.genPerfectHashFamily`: duplicate-free, lexicographically sorted enumeration of
  `Cslib.perfectHashFamily n r`.

## Interface lemmas

* `Cslib.Complexity.genPerfectHashFamily_eq_nil`, `Cslib.Complexity.genPerfectHashFamily_one`:
  base-case formulas for `n = 0 ∨ r = 0` and `r = 1`.
* `Cslib.Complexity.getD_getD_genPerfectHashFamily_le`: coordinate upper bound `≤ r`.
* `Cslib.Complexity.two_pow_le_of_le_log_succ`: `2 ^ c ≤ 2 * (w + 1)` whenever
  `c ≤ Nat.log 2 w + 1`.

## Main results

* `Cslib.Complexity.execHashPrime_eq`, `Cslib.Complexity.computableInPolyTime_execHashPrime`:
  agreement with `Cslib.hashPrime` and unary polynomial-time certificate.
* `Cslib.Complexity.mem_genPerfectHashFamily`, `Cslib.Complexity.nodup_genPerfectHashFamily`,
  `Cslib.Complexity.length_eq_of_mem_genPerfectHashFamily`,
  `Cslib.Complexity.length_genPerfectHashFamily`,
  `Cslib.Complexity.length_genPerfectHashFamily_le`,
  `Cslib.Complexity.getD_genPerfectHashFamily_eq_orderEmbOfFin`,
  `Cslib.Complexity.computableInPolyTime_genPerfectHashFamily`: exact bridge to
  `Cslib.perfectHashFamily`, lexicographic order alignment, size bound, and polynomial-time
  certificate for `r ≤ Nat.log 2 w + 1`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM
open Cslib.ForMathlib.List (courseOfValues courseOfValuesVal getD_courseOfValues
  length_courseOfValues)

/-! ### Executable prime selection and perfect hash family -/

/-- Executable bounded-search computation of `Cslib.hashPrime s`, the least prime strictly
greater than `s ^ 2 + 1`, via `Cslib.leastPrimeIn`. -/
def execHashPrime (s : ℕ) : ℕ :=
  Cslib.leastPrimeIn (s ^ 2 + 2) (2 * (s ^ 2 + 1))

/-- `execHashPrime s` agrees with `Cslib.hashPrime s`. -/
theorem execHashPrime_eq (s : ℕ) : execHashPrime s = Cslib.hashPrime s :=
  Cslib.leastPrimeIn_eq_of_least (Cslib.hashPrime_spec s).1 (Cslib.hashPrime_spec s).2.1
    (Cslib.hashPrime_spec s).2.2 fun _ hq hlt => Cslib.hashPrime_le_of_prime hq hlt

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

/-- `genPerfectHashFamily n r` is empty when `n = 0` or `r = 0`. -/
theorem genPerfectHashFamily_eq_nil {n r : ℕ} (h : n = 0 ∨ r = 0) :
    genPerfectHashFamily n r = [] := by
  rw [genPerfectHashFamily]
  rcases h with rfl | rfl
  · split_ifs <;> simp [phfStep]
  · simp [phfStep]

/-- For `n ≠ 0`, `genPerfectHashFamily n 1` consists solely of `[List.replicate n 0]`. -/
theorem genPerfectHashFamily_one {n : ℕ} (hn : n ≠ 0) :
    genPerfectHashFamily n 1 = [List.replicate n 0] := by
  rw [genPerfectHashFamily, dite_eq_left (by decide)]
  simp [phfStep, hn]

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
      rw [genPerfectHashFamily_eq_nil (.inl rfl), Cslib.perfectHashFamily_eq_empty (.inl rfl)]
      simp
    by_cases hr : r < 2
    · rcases r with _ | _ | r
      · simp [genPerfectHashFamily_eq_nil (.inr rfl), Cslib.perfectHashFamily_eq_empty (.inr rfl)]
      · simp [genPerfectHashFamily_one hn, Cslib.perfectHashFamily_one hn, List.ofFn_const]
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

/-- Every coordinate entry read via `getD` from `genPerfectHashFamily n r` is at most `r`. -/
theorem getD_getD_genPerfectHashFamily_le (n r e j : ℕ) :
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

/-- Indexing into `genPerfectHashFamily n k` matches the lexicographic `orderEmbOfFin` enumeration
of `Cslib.perfectHashFamily n k`. -/
theorem getD_genPerfectHashFamily_eq_orderEmbOfFin (n k : ℕ)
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

/-- Any exponent `c ≤ Nat.log 2 w + 1` satisfies `2 ^ c ≤ 2 * (w + 1)`. -/
theorem two_pow_le_of_le_log_succ {w c : ℕ} (hc : c ≤ Nat.log 2 w + 1) :
    2 ^ c ≤ 2 * (w + 1) := by
  calc 2 ^ c ≤ 2 ^ (Nat.log 2 w + 1) := Nat.pow_le_pow_right (by decide) hc
    _ = 2 * 2 ^ Nat.log 2 w := pow_succ' 2 _
    _ ≤ 2 * (w + 1) := Nat.mul_le_mul_left 2 (Nat.pow_log_le_add_one 2 w)

/-! ### Native multi-tape polynomial-time certificates -/

/-- `execHashPrime` is computable in deterministic polynomial time on unary naturals. -/
@[fun_prop]
theorem computableInPolyTime_execHashPrime :
    ComputableInPolyTime execHashPrime encUnary encUnary := by
  unfold execHashPrime
  exact ComputableInPolyTime.unary_leastPrimeIn (by polytime) (by polytime)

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
private abbrev encNatFam : List (List ℕ) ↪ List Bool := encList (encList encNat)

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
  g₁s : encNatFam,
  g₂s : encNatFam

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
  g₁s : encNatFam,
  g₂s : encNatFam

private theorem computableInPolyTime_phfRaw :
    ComputableInPolyTime
      (fun c : PhfLoopCtx =>
        (List.range (execHashPrime c.s ^ (Nat.log (execHashPrime c.s) c.q + 1))).flatMap fun idx =>
          (List.range c.p).flatMap fun θ =>
            c.g₁s.flatMap fun g₁ =>
              c.g₂s.map fun g₂ => combineHash c.q c.s c.D idx θ g₁ g₂)
      encPhfLoopCtx encNatFam := by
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
      encPhfStepIn encNatFam := by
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
      encPhfStepIn encNatFam :=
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
    (hT : ComputableInPolyTime T encIn (encList (encList encNatFam)))
    (hq : ComputableInPolyTime q encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun x => phfFromTable (T x) (q x) (s x)) encIn encNatFam := by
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
    (encList encNatFam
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
  refine length_encList_le_mul encNatFam hrowLen fun fam hfam => ?_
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
      encUnary (encList (encList encNatFam)) := by
  have hR : ComputableInPolyTime (fun w : ℕ => Nat.log 2 w + 1) encUnary encUnary := by polytime
  have hstep : ComputableInPolyTime
      (fun z : ℕ × List (List (List (List ℕ))) => phfTableStep z.1 z.2)
      (encProd encUnary (encList (encList encNatFam))) (encList encNatFam) := by
    refine .listTabulate (by polytime) ?_
    have hT : ComputableInPolyTime
        (fun y : (ℕ × List (List (List (List ℕ)))) × ℕ => y.1.2)
        (encProd (encProd encUnary (encList (encList encNatFam))) encUnary)
        (encList (encList encNatFam)) := by polytime
    exact computableInPolyTime_phfFromTable hT
      (computableInPolyTime_execHashPrime.comp (by polytime))
      ((ComputableInPolyTime.length_list (encList encNatFam)).comp hT)
  refine ComputableInPolyTime.courseOfValuesWith (par := fun w => Nat.log 2 w + 1)
    (count := fun w => Nat.log 2 w + 1) (step := phfTableStep) hR hR hstep
    (elemBound := fun w =>
      let M := w + 1
      let P := 2 * (M ^ 2 + 1)
      (M + 1) * (2 * (P * (2 * M) ^ 25 * (2 * (P * (2 * M + 1)) + 1)) + 1))
    (by growth_poly) (fun w s hs => length_enc_phfTableRow_le w s hs)

/-- **Polynomial-time perfect hash family generation:** whenever `n`, `r`, and `w` are computable
in unary and `r x ≤ Nat.log 2 (w x) + 1` for every input `x`, `genPerfectHashFamily (n x) (r x)` is
computable in deterministic polynomial time (outputting `encList (encList encNat)`). -/
theorem computableInPolyTime_genPerfectHashFamily {α : Type} {encIn : α ↪ List Bool}
    {n r w : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hrw : ∀ x, r x ≤ Nat.log 2 (w x) + 1) :
    ComputableInPolyTime
      (fun x => genPerfectHashFamily (n x) (r x)) encIn (encList (encList encNat)) :=
  (computableInPolyTime_phfFromTable (computableInPolyTime_phfTable.comp hw) hn hr).of_enc_eq
    fun x => congrArg encNatFam (phfFromTable_phfTable (hrw x)).symm

end Cslib.Complexity

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib.Complexity

-- Concrete prime-search check: `execHashPrime 2 = 7` and `execHashPrime 3 = 11`.
private example : execHashPrime 2 = 7 ∧ execHashPrime 3 = 11 := by
  decide

-- Concrete recursive perfect-hash-family check (`n = 2, r = 2`, exercising `execHashPrime 2 = 7`,
-- linear hashing, deduplication, and lexicographic sorting).
private example : genPerfectHashFamily 2 2 = [[0, 0], [0, 1], [1, 1]] := by
  have hpExec : execHashPrime 2 = 7 := by decide
  have hp : Cslib.hashPrime 2 = 7 := (execHashPrime_eq 2).symm.trans hpExec
  have h1 : genPerfectHashFamily 7 1 = [List.replicate 7 0] := genPerfectHashFamily_one (by decide)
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

end Cslib.Complexity
