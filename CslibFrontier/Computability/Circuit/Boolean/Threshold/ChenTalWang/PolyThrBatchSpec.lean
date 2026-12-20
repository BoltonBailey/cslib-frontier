/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.F2Poly
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.StructureLemmas
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.RandomRestrictionAlg
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.Spec
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.BitString.ListParity
import CslibFrontier.Foundations.Data.List.IterateFlatMap
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intermediate specification step for batched `POLY_{𝔽₂} ∘ THR` column counting

This module provides an **intermediate specification step** toward `#16252`, implementing the pure
specification, algebraic correctness, and structural parameter bounds modeled after
[ChenTalWang2026], Lemma 5.3 / Appendix A.4; it is an internal pipeline step feeding
`PolyThrBatchEval.lean`, not a standalone registered cited endpoint. Given an `n`-input
`POLY_{𝔽₂} ∘ THR` circuit `(gs, P)` and a live-coordinate list `I ⊆ [n]`, compile the circuit into
a single `SymAndThrInstance` (`AND_2 ∘ THR`) over the `n - |I|` complement coordinates whose
`countList` modulo `2 ^ (|I| + 1)` recovers the exact number of live completions `y ∈ {0, 1}^{|I|}`
satisfying `P(gs(y; z)) = 1` for every column `z ∈ {0, 1}^{[n] \ I}` simultaneously.

## Pipeline

1. **Disjoint-OR expansion (`polyThrToEthrList`):** Replace each bottom `THR` gate `g ∈ gs` by its
   disjoint `ETHR` decomposition `thrToDorEthr n g` and iteratively distribute each monomial of `P`
   via `StructureLemmas.combineEthrStep`, yielding a list of `ETHR` gates whose satisfied count
   modulo `2` equals `P(gs(x))`.
2. **Modulus amplification (`polyThrAmpEthrs`):** Apply the `2 ^ (|I| + 1)`-modulus parity
   amplifier `parityAmpModTwoPow (|I| + 1)` via iterated `ETHR` powers `ethrPowStep`, yielding a
   list of `ETHR` gates whose satisfied count modulo `2 ^ (|I| + 1)` equals `(P(gs(x))).toNat`.
3. **Hardwiring and batch instance (`polyThrBatchInst`, `polyThrColumnCounts`):** Hardwire every
   live assignment `y ∈ allMasks I.length` via `reindexHardwireLTFCode` and realize each resulting
   `ETHR` gate as two `THR` gates (`ethrToTwoLTFs`), producing a single `AND_2 ∘ THR`
   `SymAndThrInstance` on `(compIndices n I).length` inputs. Reducing `countList` modulo
   `2 ^ (|I| + 1)` recovers the exact column acceptance count for every `z`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.polyThrToEthrList`: `POLY_{𝔽₂} ∘ THR → ⊕ ∘ ETHR` list.
* `Cslib.Circuits.Boolean.ChenTalWang.polyThrAmpEthrs`: modulus-amplified `ETHR` collection.
* `Cslib.Circuits.Boolean.ChenTalWang.polyThrBatchInst`: compiled `AND_2 ∘ THR` `SymAndThrInstance`.
* `Cslib.Circuits.Boolean.ChenTalWang.polyThrColumnCounts`: exact per-column acceptance counts.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.countP_polyThrToEthrList_mod2`: mod-2 exactness of
  `polyThrToEthrList`.
* `Cslib.Circuits.Boolean.ChenTalWang.countP_polyThrAmpEthrs_mod`: mod-`2 ^ (k + 1)` exactness of
  `polyThrAmpEthrs`.
* `Cslib.Circuits.Boolean.ChenTalWang.getElem_polyThrColumnCounts`: exact per-column acceptance
  count specification for every `z ∈ {0, 1}^{n - |I|}` in `BitString.equivFin` order.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Lemma 5.3 & Appendix A.4][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib.BitString Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM

/-! ### 1. `POLY_{𝔽₂} ∘ THR` expansion via `combineEthrStep` -/

private theorem ltfAbsSum_lt_two_pow_size_add_bits (n : ℕ) (L : IntLTFCode) :
    ltfAbsSum n L < 2 ^ ((n + 1).size + ltfBits L) := by
  have hth := natAbs_threshold_lt_two_pow_ltfBits L
  have hsum : ((List.range n).map fun i => (L.weights.getD i 0).natAbs).sum ≤
      n * 2 ^ ltfBits L :=
    (List.sum_le_sum fun i _ => (natAbs_getD_lt_two_pow_ltfBits L i).le).trans_eq
      (by rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range])
  have h1 : ltfAbsSum n L < (n + 1) * 2 ^ ltfBits L := by
    unfold ltfAbsSum
    have := Nat.add_mul n 1 (2 ^ ltfBits L)
    simp only [one_mul] at this
    omega
  exact h1.trans_le (by
    rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_size_self (n + 1)).le)

private theorem ltfBits_zero_ethr (n : ℕ) : ltfBits ⟨List.replicate n 0, 0⟩ = 1 := by
  have hle : listMax (fun w : ℤ => w.natAbs.size + 1) (List.replicate n (0 : ℤ)) ≤ 1 :=
    listMax_le fun w hw => by rw [(List.mem_replicate.mp hw).2]; decide
  have h0 : ((0 : ℤ).natAbs.size + 1) = 1 := by decide
  change max ((0 : ℤ).natAbs.size + 1)
    (listMax (fun w : ℤ => w.natAbs.size + 1) (List.replicate n (0 : ℤ))) = 1
  omega

/-- Base bit-width `b` such that every `E ∈ thrToDorEthr n g` (`g ∈ gs`) has
`ltfBits E ≤ b` and `ltfAbsSum n E < 2 ^ b`. -/
@[expose] def polyThrBaseBits (n : ℕ) (gs : List IntLTFCode) : ℕ :=
  2 * listMax ltfBits gs + 3 * (n + 4).size + 18

/-- Power-of-2 base `2 ^ polyThrBaseBits n gs` used to combine `ETHR` gates inside monomials. -/
@[expose] def polyThrBase (n : ℕ) (gs : List IntLTFCode) : ℕ :=
  2 ^ polyThrBaseBits n gs

private theorem ltfBits_thrToDorEthr_le_polyThrBaseBits (n : ℕ) {gs : List IntLTFCode}
    {g E : IntLTFCode} (hg : g ∈ gs) (hE : E ∈ thrToDorEthr n g) :
    ltfBits E ≤ polyThrBaseBits n gs := by
  have h1 := ltfBits_thrToDorEthr_le n g hE
  have h2 := le_listMax (f := ltfBits) hg
  unfold polyThrBaseBits; omega

private theorem ltfAbsSum_thrToDorEthr_lt_polyThrBase (n : ℕ) {gs : List IntLTFCode}
    {g E : IntLTFCode} (hg : g ∈ gs) (hE : E ∈ thrToDorEthr n g) :
    ltfAbsSum n E < polyThrBase n gs := by
  have h1 := ltfAbsSum_lt_two_pow_size_add_bits n E
  have h2 := ltfBits_thrToDorEthr_le n g hE
  have h3 := le_listMax (f := ltfBits) hg
  have h4 : (n + 1).size ≤ (n + 4).size := Nat.size_le_size (by omega)
  exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by unfold polyThrBaseBits; omega))

/-- Uniform upper bound on `(thrToDorEthr n g).length` across `g ∈ gs`. -/
@[expose] def dorMaxLen (n : ℕ) (gs : List IntLTFCode) : ℕ :=
  2 + listMax ltfBits gs * ((n + 1) * (n + 2))

private theorem length_thrToDorEthr_le_dorMaxLen (n : ℕ) {gs : List IntLTFCode} {g : IntLTFCode}
    (hg : g ∈ gs) : (thrToDorEthr n g).length ≤ dorMaxLen n gs := by
  rw [length_thrToDorEthr, dorMaxLen]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_listMax (f := ltfBits) hg)) 2

/-- One expansion step of `polyThrToEthrList`: pops the next variable index `j` from a monomial
and distributes over the disjoint `ETHR` list `thrToDorEthr n gs[j]` using `combineEthrStep`. -/
@[expose] def polyThrToEthrStep (n B : ℕ) (gs : List IntLTFCode) :
    List ℕ × IntLTFCode → List (List ℕ × IntLTFCode)
  | ([], acc) => [([], acc)]
  | (j :: rest, acc) =>
    if j < gs.length then
      (thrToDorEthr n (gs.getD j ⟨[], 0⟩)).map fun E => (rest, combineEthrStep n B E acc)
    else []

/-- Compile a `POLY_{𝔽₂} ∘ THR` circuit `(gs, P)` into a list of `ETHR` gates whose satisfied
count modulo `2` equals `P(gs(x))`. -/
@[expose] def polyThrToEthrList (n : ℕ) (gs : List IntLTFCode) (P : F2Poly) : List IntLTFCode :=
  let B := polyThrBase n gs
  let init := P.terms.map fun mon => (mon, combineEthrWithBase n B [])
  ((fun L => L.flatMap (polyThrToEthrStep n B gs))^[P.degree] init).map Prod.snd

private theorem sum_map_toNat_eq_countP {α : Type*} (l : List α) (p : α → Bool) :
    (l.map fun a => (p a).toNat).sum = l.countP p := by
  rw [List.countP_eq_length_filter, List.length_filter_eq_sum]
  exact congrArg List.sum (List.map_congr_left fun a _ => by cases p a <;> rfl)

private theorem countP_polyThrToEthrStep_iter (n : ℕ) (gs : List IntLTFCode) (x : Fin n → Bool)
    (k : ℕ) :
    ∀ (mon : List ℕ) (acc : IntLTFCode), mon.length ≤ k →
      (((fun L => L.flatMap (polyThrToEthrStep n (polyThrBase n gs) gs))^[k] [(mon, acc)]).countP
          fun p => evalIntETHRCode n p.2 x) =
        (evalIntETHRCode n acc x &&
          F2Poly.evalMonomial
            (fun j : Fin gs.length => evalIntLTFCode n gs[j.val] x) mon).toNat := by
  induction k with
  | zero =>
    intro mon acc hlen
    cases mon with
    | nil =>
      simp only [Function.iterate_zero_apply, List.countP_cons, List.countP_nil, Nat.zero_add,
        F2Poly.evalMonomial, List.all_nil, Bool.and_true]
      cases evalIntETHRCode n acc x <;> rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro mon acc hlen
    rw [Function.iterate_succ_apply]
    cases mon with
    | nil =>
      simpa [polyThrToEthrStep] using ih [] acc (Nat.zero_le k)
    | cons j rest =>
      simp only [List.length_cons] at hlen
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, polyThrToEthrStep]
      by_cases hj : j < gs.length
      · rw [ite_eq_left hj, Cslib.ForMathlib.List.flatMap_iterate_eq_flatMap, List.countP_flatMap,
          List.map_map, List.getD_eq_getElem _ _ hj]
        simp only [Function.comp_def]
        have hcongr : ((thrToDorEthr n gs[j]).map fun E =>
            ((fun L => L.flatMap (polyThrToEthrStep n (polyThrBase n gs) gs))^[k]
              [(rest, combineEthrStep n (polyThrBase n gs) E acc)]).countP
              (fun p => evalIntETHRCode n p.2 x)).sum =
            ((thrToDorEthr n gs[j]).map fun E =>
              (evalIntETHRCode n E x && evalIntETHRCode n acc x &&
                F2Poly.evalMonomial (fun i : Fin gs.length => evalIntLTFCode n gs[i.val] x)
                  rest).toNat).sum := by
          congr 1; refine List.map_congr_left fun E hE => ?_
          rw [ih rest _ (by omega),
            evalIntETHRCode_combineEthrStep
              (ltfAbsSum_thrToDorEthr_lt_polyThrBase n (List.getElem_mem hj) hE)]
        rw [hcongr, show F2Poly.evalMonomial
            (fun i : Fin gs.length => evalIntLTFCode n gs[i.val] x) (j :: rest) =
            (evalIntLTFCode n gs[j] x && F2Poly.evalMonomial
              (fun i : Fin gs.length => evalIntLTFCode n gs[i.val] x) rest) by
          simp [F2Poly.evalMonomial, hj]]
        cases evalIntETHRCode n acc x <;>
          cases F2Poly.evalMonomial (fun i : Fin gs.length => evalIntLTFCode n gs[i.val] x) rest
        · simp
        · simp
        · simp
        · simp only [Bool.true_and, Bool.and_true]
          rw [sum_map_toNat_eq_countP, countP_evalIntETHRCode_thrToDorEthr]
      · rw [ite_eq_right hj, Cslib.ForMathlib.List.flatMap_iterate_nil]
        simp [F2Poly.evalMonomial, hj]

private theorem countP_polyThrToEthrList_eq (n : ℕ) (gs : List IntLTFCode) (P : F2Poly)
    (x : Fin n → Bool) :
    (polyThrToEthrList n gs P).countP (fun E => evalIntETHRCode n E x) =
      P.terms.countP
        (F2Poly.evalMonomial fun j : Fin gs.length => evalIntLTFCode n gs[j.val] x) := by
  rw [polyThrToEthrList, List.countP_map, Cslib.ForMathlib.List.flatMap_iterate_eq_flatMap,
    List.countP_flatMap, List.map_map]
  simp only [Function.comp_def]
  have hcongr : (P.terms.map fun mon =>
      ((fun L => L.flatMap (polyThrToEthrStep n (polyThrBase n gs) gs))^[P.degree]
        [(mon, combineEthrWithBase n (polyThrBase n gs) [])]).countP
        (fun p => evalIntETHRCode n p.2 x)).sum =
      (P.terms.map fun mon =>
        (F2Poly.evalMonomial
          (fun j : Fin gs.length => evalIntLTFCode n gs[j.val] x) mon).toNat).sum := by
    congr 1; refine List.map_congr_left fun mon hmon => ?_
    rw [countP_polyThrToEthrStep_iter n gs x P.degree mon _
      (le_listMax (f := List.length) hmon),
      evalIntETHRCode_combineEthrWithBase n (polyThrBase n gs) [] (by simp) x,
      List.all_nil, Bool.true_and]
  rw [hcongr, sum_map_toNat_eq_countP]

/-- Modulo `2`, the satisfied-gate count of `polyThrToEthrList n gs P` equals `P(gs(x))`. -/
theorem countP_polyThrToEthrList_mod2 (n : ℕ) (gs : List IntLTFCode) (P : F2Poly)
    (x : Fin n → Bool) :
    ((polyThrToEthrList n gs P).countP (fun E => evalIntETHRCode n E x)) % 2 =
      (P.eval fun j : Fin gs.length => evalIntLTFCode n gs[j.val] x).toNat := by
  rw [countP_polyThrToEthrList_eq, F2Poly.eval, F2Poly.foldl_evalMonomial_eq_map,
    Cslib.BitString.foldl_xor_eq_countP_mod2, List.countP_map]
  rcases Nat.mod_two_eq_zero_or_one (P.terms.countP
    (F2Poly.evalMonomial fun j : Fin gs.length => evalIntLTFCode n gs[j.val] x)) with h | h <;>
    simp [h]

/-- Length bound on `k` iterations of `polyThrToEthrStep`. -/
theorem length_polyThrToEthrStep_iter_le (n : ℕ) (gs : List IntLTFCode) (k : ℕ)
    (init : List (List ℕ × IntLTFCode)) :
    ((fun L => L.flatMap (polyThrToEthrStep n (polyThrBase n gs) gs))^[k] init).length ≤
      init.length * (dorMaxLen n gs + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← Nat.mul_assoc]
    have hstep : ∀ L : List (List ℕ × IntLTFCode),
        (L.flatMap (polyThrToEthrStep n (polyThrBase n gs) gs)).length ≤
          L.length * (dorMaxLen n gs + 1) := fun L => by
      rw [List.length_flatMap]
      calc (L.map fun a => (polyThrToEthrStep n (polyThrBase n gs) gs a).length).sum
          ≤ (L.map fun _ => dorMaxLen n gs + 1).sum := by
            refine List.sum_le_sum fun a _ => ?_
            rcases a with ⟨mon, acc⟩
            cases mon with
            | nil => simp [polyThrToEthrStep]
            | cons j rest =>
              simp only [polyThrToEthrStep]
              split_ifs with hj
              · simp only [List.length_map, List.getD_eq_getElem _ _ hj]
                exact (length_thrToDorEthr_le_dorMaxLen n (List.getElem_mem hj)).trans
                  (Nat.le_succ _)
              · simp
        _ = L.length * (dorMaxLen n gs + 1) := by
            rw [List.map_const', List.sum_replicate, smul_eq_mul]
    exact (hstep _).trans (Nat.mul_le_mul_right _ ih)

/-- Uniform upper bound on `(polyThrToEthrList n gs P).length`. -/
@[expose] def polyThrEsMaxLen (n : ℕ) (gs : List IntLTFCode) (P : F2Poly) : ℕ :=
  (P.terms.length + 1) * (dorMaxLen n gs + 1) ^ P.degree

/-- `(polyThrToEthrList n gs P).length` is bounded by `polyThrEsMaxLen n gs P`. -/
theorem length_polyThrToEthrList_le (n : ℕ) (gs : List IntLTFCode) (P : F2Poly) :
    (polyThrToEthrList n gs P).length ≤ polyThrEsMaxLen n gs P := by
  rw [polyThrToEthrList, List.length_map, polyThrEsMaxLen]
  refine (length_polyThrToEthrStep_iter_le n gs P.degree _).trans ?_
  rw [List.length_map]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- Member invariant for `k` iterations of `polyThrToEthrStep`: remaining monomial is a suffix of
some initial monomial, `weights.length = n`, and `ltfBits ≤ 1 + k * polyThrBaseBits n gs`. -/
theorem mem_polyThrToEthrStep_iter_bounds (n : ℕ) (gs : List IntLTFCode) (P : F2Poly) (k : ℕ) :
    ∀ p ∈ (fun L => L.flatMap (polyThrToEthrStep n (polyThrBase n gs) gs))^[k]
        (P.terms.map fun mon => (mon, combineEthrWithBase n (polyThrBase n gs) [])),
      (∃ mon ∈ P.terms, p.1 <:+ mon) ∧ p.2.weights.length = n ∧
        ltfBits p.2 ≤ 1 + k * polyThrBaseBits n gs := by
  induction k with
  | zero =>
    intro p hp
    simp only [Function.iterate_zero_apply, List.mem_map] at hp
    obtain ⟨mon, hmon, rfl⟩ := hp
    exact ⟨⟨mon, hmon, List.suffix_refl mon⟩, by simp, by simp [ltfBits_zero_ethr]⟩
  | succ k ih =>
    intro p hp
    rw [Function.iterate_succ_apply', List.mem_flatMap] at hp
    obtain ⟨⟨mon, acc⟩, hmem, hp'⟩ := hp
    obtain ⟨⟨orig, horig, hsuf⟩, hlen, hbits⟩ := ih (mon, acc) hmem
    cases mon with
    | nil =>
      simp only [polyThrToEthrStep, List.mem_singleton] at hp'
      subst hp'
      exact ⟨⟨orig, horig, hsuf⟩, hlen, by nlinarith⟩
    | cons j rest =>
      simp only [polyThrToEthrStep] at hp'
      split_ifs at hp' with hj
      · obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hp'
        rw [List.getD_eq_getElem _ _ hj] at hE
        have hEb := ltfBits_thrToDorEthr_le_polyThrBaseBits n (List.getElem_mem hj) hE
        have hnew := ltfBits_combineEthrStep_le n (polyThrBaseBits n gs) (acc := acc) hEb
        refine ⟨⟨orig, horig, (List.suffix_cons j rest).trans hsuf⟩,
          weights_length_combineEthrStep _ _ _ _, ?_⟩
        dsimp only at hbits ⊢; unfold polyThrBase; rw [Nat.succ_mul]; omega
      · simp at hp'

/-- Every `E ∈ polyThrToEthrList n gs P` has `E.weights.length = n`. -/
theorem weights_length_mem_polyThrToEthrList (n : ℕ) (gs : List IntLTFCode) (P : F2Poly)
    {E : IntLTFCode} (hE : E ∈ polyThrToEthrList n gs P) : E.weights.length = n := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hE
  exact (mem_polyThrToEthrStep_iter_bounds n gs P P.degree p hp).2.1

private theorem ltfBits_mem_polyThrToEthrList_le (n : ℕ) (gs : List IntLTFCode) (P : F2Poly)
    {E : IntLTFCode} (hE : E ∈ polyThrToEthrList n gs P) :
    ltfBits E ≤ 1 + P.degree * polyThrBaseBits n gs := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hE
  exact (mem_polyThrToEthrStep_iter_bounds n gs P P.degree p hp).2.2

/-! ### 2. Modulus amplification via iterated `ETHR` powers (Lemma 3.12) -/

/-- Base bit-width `bE` sufficient to combine any `ETHR` gates produced by `polyThrToEthrList` of
degree at most `d`. -/
@[expose] def polyThrAmpBaseBits (n : ℕ) (gs : List IntLTFCode) (d : ℕ) : ℕ :=
  (n + 1).size + d * polyThrBaseBits n gs + 2

/-- Power-of-2 base `2 ^ polyThrAmpBaseBits n gs d` for iterated `ETHR` powers. -/
@[expose] def polyThrAmpBase (n : ℕ) (gs : List IntLTFCode) (d : ℕ) : ℕ :=
  2 ^ polyThrAmpBaseBits n gs d

/-- Every `E ∈ polyThrToEthrList n gs P` has bit-width at most
`polyThrAmpBaseBits n gs P.degree`. -/
theorem ltfBits_mem_polyThrToEthrList_le_ampBaseBits (n : ℕ) (gs : List IntLTFCode)
    (P : F2Poly) {E : IntLTFCode} (hE : E ∈ polyThrToEthrList n gs P) :
    ltfBits E ≤ polyThrAmpBaseBits n gs P.degree := by
  have h := ltfBits_mem_polyThrToEthrList_le n gs P hE
  unfold polyThrAmpBaseBits; omega

/-- Every `E ∈ polyThrToEthrList n gs P` satisfies
`ltfAbsSum n E < polyThrAmpBase n gs P.degree`. -/
theorem ltfAbsSum_mem_polyThrToEthrList_lt_ampBase (n : ℕ) (gs : List IntLTFCode)
    (P : F2Poly) {E : IntLTFCode} (hE : E ∈ polyThrToEthrList n gs P) :
    ltfAbsSum n E < polyThrAmpBase n gs P.degree := by
  have h1 := ltfAbsSum_lt_two_pow_size_add_bits n E
  have h2 := ltfBits_mem_polyThrToEthrList_le n gs P hE
  exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by unfold polyThrAmpBaseBits; omega))

/-- Iteration state for computing `∑_{j=1}^{2k+1} c_j · (∑_{E ∈ Es} E)^j` as a list of `ETHR`
gates. -/
structure EthrPowState where
  /-- Ambient input arity `n`. -/
  n : ℕ
  /-- Combination base `B` satisfying `ltfAbsSum n E < B` for all `E ∈ baseEthrs`. -/
  base : ℕ
  /-- Current exponent `j` already computed in `curPow`. -/
  stepIdx : ℕ
  /-- Amplification polynomial coefficients `[c_0, c_1, …]`. -/
  coeffs : List ℕ
  /-- Base list of `ETHR` gates (`Es`). -/
  baseEthrs : List IntLTFCode
  /-- Current `j`-fold product list of `ETHR` gates. -/
  curPow : List IntLTFCode
  /-- Accumulated amplified `ETHR` gates for exponents `1, …, j`. -/
  acc : List IntLTFCode
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `EthrPowState` (with unary `n` and binary remaining fields). -/
enc_structure encEthrPowState : EthrPowState where
  n : encUnary, base : encNat, stepIdx : encNat, coeffs : (encList encNat),
  baseEthrs : (encList encIntLTFCode), curPow : (encList encIntLTFCode),
  acc : (encList encIntLTFCode)

/-- Initial state for `ethrPowStep` iteration (`j = 0`, `curPow = [combineEthrWithBase n B []]`,
`acc = []`). -/
@[expose] def ethrPowInit (n B : ℕ) (coeffs : List ℕ) (Es : List IntLTFCode) : EthrPowState :=
  ⟨n, B, 0, coeffs, Es, [combineEthrWithBase n B []], []⟩

/-- One power-amplification step: multiplies `curPow` by `baseEthrs` via `combineEthrStep`,
replicates the resulting `(j + 1)`-st power `coeffs.getD (j + 1) 0` times, and appends to `acc`. -/
@[expose] def ethrPowStep (st : EthrPowState) : EthrPowState :=
  let nextPow := st.curPow.flatMap fun E1 =>
    st.baseEthrs.map fun E2 => combineEthrStep st.n st.base E2 E1
  let reps := (List.range (st.coeffs.getD (st.stepIdx + 1) 0)).flatMap fun _ => nextPow
  { st with
    stepIdx := st.stepIdx + 1
    curPow := nextPow
    acc := st.acc ++ reps }

/-- Modulus-amplified `ETHR` collection for `(gs, P)` targeting modulus `2 ^ (k + 1)`. -/
@[expose] def polyThrAmpEthrs (n k : ℕ) (gs : List IntLTFCode) (P : F2Poly) : List IntLTFCode :=
  let Es := polyThrToEthrList n gs P
  let B := polyThrAmpBase n gs P.degree
  let coeffs := parityAmpModTwoPow (k + 1)
  (ethrPowStep^[2 * k + 1] (ethrPowInit n B coeffs Es)).acc

private theorem countP_cartProd_combineEthrStep {n B : ℕ} {L1 L2 : List IntLTFCode}
    (hB : ∀ E ∈ L2, ltfAbsSum n E < B) (x : Fin n → Bool) :
    ((L1.flatMap fun E1 => L2.map fun E2 => combineEthrStep n B E2 E1).countP
        fun E => evalIntETHRCode n E x) =
      L1.countP (fun E => evalIntETHRCode n E x) * L2.countP (fun E => evalIntETHRCode n E x) := by
  induction L1 with
  | nil => simp
  | cons E1 t ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_cons, List.countP_map]
    have hmap : (L2.countP ((fun E => evalIntETHRCode n E x) ∘ (combineEthrStep n B · E1))) =
        (evalIntETHRCode n E1 x).toNat * L2.countP (fun E => evalIntETHRCode n E x) := by
      clear ih
      induction L2 with
      | nil => simp
      | cons E2 t2 ih2 =>
        rw [List.countP_cons, List.countP_cons, ih2 (fun E hE => hB E (List.mem_cons_of_mem _ hE))]
        simp only [Function.comp_def,
          evalIntETHRCode_combineEthrStep (hB E2 List.mem_cons_self)]
        cases evalIntETHRCode n E1 x <;> cases evalIntETHRCode n E2 x <;> simp
    rw [hmap]
    cases evalIntETHRCode n E1 x
    · simp
    · simp; ring

/-- Field preservation across `j` iterations of `ethrPowStep` (unconditional). -/
theorem ethrPowStep_iter_fields (n B : ℕ) (coeffs : List ℕ) (Es : List IntLTFCode) (j : ℕ) :
    let st := ethrPowStep^[j] (ethrPowInit n B coeffs Es)
    st.n = n ∧ st.base = B ∧ st.stepIdx = j ∧ st.coeffs = coeffs ∧ st.baseEthrs = Es := by
  induction j with
  | zero => simp [ethrPowInit]
  | succ j ih =>
    obtain ⟨hn, hba, hidx, hco, hes⟩ := ih
    rw [Function.iterate_succ_apply']
    simp [ethrPowStep, hn, hba, hidx, hco, hes]

/-- Exact list lengths of `curPow` and `acc` after `j` iterations of `ethrPowStep`
(unconditional). -/
theorem ethrPowStep_iter_lengths (n B : ℕ) (coeffs : List ℕ) (Es : List IntLTFCode) (j : ℕ) :
    let st := ethrPowStep^[j] (ethrPowInit n B coeffs Es)
    st.curPow.length = Es.length ^ j ∧
    st.acc.length = ∑ t ∈ Finset.range j, coeffs.getD (t + 1) 0 * Es.length ^ (t + 1) := by
  induction j with
  | zero => simp [ethrPowInit]
  | succ j ih =>
    obtain ⟨_, _, hidx, hco, hes⟩ := ethrPowStep_iter_fields n B coeffs Es j
    obtain ⟨hclen, halen⟩ := ih
    rw [Function.iterate_succ_apply']
    have hnext : (ethrPowStep (ethrPowStep^[j] (ethrPowInit n B coeffs Es))).curPow.length =
        Es.length ^ (j + 1) := by
      simp [ethrPowStep, List.length_flatMap, List.map_const', List.sum_replicate,
        hclen, hes, pow_succ]
    refine ⟨hnext, ?_⟩
    rw [Finset.sum_range_succ, ← halen]
    simp [ethrPowStep, List.length_flatMap, List.map_const', List.sum_replicate,
      hco, hidx, hclen, hes, pow_succ]

/-- Every `ETHR` gate in `curPow` or `acc` after `j` iterations of `ethrPowStep` has weight list
length `n` (unconditional). -/
theorem ethrPowStep_iter_weights_length (n B : ℕ) (coeffs : List ℕ) (Es : List IntLTFCode)
    (j : ℕ) :
    let st := ethrPowStep^[j] (ethrPowInit n B coeffs Es)
    (∀ E ∈ st.curPow, E.weights.length = n) ∧ (∀ E ∈ st.acc, E.weights.length = n) := by
  induction j with
  | zero =>
    refine ⟨fun E hE => ?_, fun E hE => by simp [ethrPowInit] at hE⟩
    simp only [ethrPowInit, Function.iterate_zero_apply, List.mem_singleton] at hE
    subst hE; simp
  | succ j ih =>
    obtain ⟨hn, _, _, _, _⟩ := ethrPowStep_iter_fields n B coeffs Es j
    rw [Function.iterate_succ_apply']
    have hcur : ∀ E ∈ (ethrPowStep (ethrPowStep^[j] (ethrPowInit n B coeffs Es))).curPow,
        E.weights.length = n := fun E hE => by
      simp only [ethrPowStep, List.mem_flatMap, List.mem_map, hn] at hE
      obtain ⟨_, _, _, _, rfl⟩ := hE
      exact weights_length_combineEthrStep _ _ _ _
    refine ⟨hcur, fun E hE => ?_⟩
    dsimp only [ethrPowStep] at hE
    rw [List.mem_append, List.mem_flatMap] at hE
    rcases hE with h1 | ⟨_, _, h2⟩
    · exact ih.2 E h1
    · exact hcur E h2

/-- Bit-width bound on every `ETHR` gate in `curPow` or `acc` after `j` iterations of
`ethrPowStep` at power-of-two base `2 ^ bE`. -/
theorem ethrPowStep_iter_ltfBits {n bE : ℕ} {coeffs : List ℕ} {Es : List IntLTFCode}
    (hWb : ∀ E ∈ Es, ltfBits E ≤ bE) (j : ℕ) :
    let st := ethrPowStep^[j] (ethrPowInit n (2 ^ bE) coeffs Es)
    (∀ E ∈ st.curPow, ltfBits E ≤ 1 + j * bE) ∧ (∀ E ∈ st.acc, ltfBits E ≤ 1 + j * bE) := by
  induction j with
  | zero =>
    refine ⟨fun E hE => ?_, fun E hE => by simp [ethrPowInit] at hE⟩
    simp only [ethrPowInit, Function.iterate_zero_apply, List.mem_singleton] at hE
    subst hE; simp [ltfBits_zero_ethr]
  | succ j ih =>
    obtain ⟨hn, hba, _, _, hes⟩ := ethrPowStep_iter_fields n (2 ^ bE) coeffs Es j
    rw [Function.iterate_succ_apply']
    have hcur : ∀ E ∈ (ethrPowStep (ethrPowStep^[j] (ethrPowInit n (2 ^ bE) coeffs Es))).curPow,
        ltfBits E ≤ 1 + (j + 1) * bE := fun E hE => by
      simp only [ethrPowStep, List.mem_flatMap, List.mem_map, hn, hba, hes] at hE
      obtain ⟨E1, hE1, E2, hE2, rfl⟩ := hE
      have h1 := ih.1 E1 hE1
      have h2 := ltfBits_combineEthrStep_le n bE (acc := E1) (hWb E2 hE2)
      rw [Nat.succ_mul]; omega
    refine ⟨hcur, fun E hE => ?_⟩
    dsimp only [ethrPowStep] at hE
    rw [List.mem_append, List.mem_flatMap] at hE
    rcases hE with h1 | ⟨_, _, h2⟩
    · exact (ih.2 E h1).trans (by nlinarith)
    · exact hcur E h2

/-- Satisfied-gate counts of `curPow` and `acc` after `j` iterations of `ethrPowStep` whenever
`∀ E ∈ Es, ltfAbsSum n E < B`. -/
theorem ethrPowStep_iter_countP {n B : ℕ} {coeffs : List ℕ} {Es : List IntLTFCode}
    (hB : ∀ E ∈ Es, ltfAbsSum n E < B) (j : ℕ) (x : Fin n → Bool) :
    let st := ethrPowStep^[j] (ethrPowInit n B coeffs Es)
    st.curPow.countP (fun E => evalIntETHRCode n E x) =
      (Es.countP (fun E => evalIntETHRCode n E x)) ^ j ∧
    st.acc.countP (fun E => evalIntETHRCode n E x) =
      ∑ t ∈ Finset.range j,
        coeffs.getD (t + 1) 0 * (Es.countP (fun E => evalIntETHRCode n E x)) ^ (t + 1) := by
  induction j with
  | zero =>
    have h0 := evalIntETHRCode_combineEthrWithBase n B [] (by simp) x
    simp only [combineEthrWithBase_nil, List.all_nil] at h0
    simp [ethrPowInit, h0]
  | succ j ih =>
    obtain ⟨hn, hba, hidx, hco, hes⟩ := ethrPowStep_iter_fields n B coeffs Es j
    rw [Function.iterate_succ_apply']
    have hnext : (ethrPowStep (ethrPowStep^[j] (ethrPowInit n B coeffs Es))).curPow.countP
        (fun E => evalIntETHRCode n E x) =
        (Es.countP (fun E => evalIntETHRCode n E x)) ^ (j + 1) := by
      simp only [ethrPowStep, hn, hba, hes]
      rw [countP_cartProd_combineEthrStep hB x, ih.1, pow_succ]
    refine ⟨hnext, ?_⟩
    rw [Finset.sum_range_succ, ← ih.2]
    simp only [ethrPowStep, List.countP_append, hco, hidx]
    rw [List.countP_flatMap]
    simp only [Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_range]
    exact congrArg (fun u => _ + _ * u) hnext

/-- Modulo `2 ^ (k + 1)`, the satisfied-gate count of `polyThrAmpEthrs n k gs P` equals
`(P(gs(x))).toNat`. -/
theorem countP_polyThrAmpEthrs_mod (n k : ℕ) (gs : List IntLTFCode) (P : F2Poly)
    (x : Fin n → Bool) :
    ((polyThrAmpEthrs n k gs P).countP (fun E => evalIntETHRCode n E x)) % 2 ^ (k + 1) =
      (P.eval fun j : Fin gs.length => evalIntLTFCode n gs[j.val] x).toNat := by
  have hcnt := (ethrPowStep_iter_countP
    (coeffs := parityAmpModTwoPow (k + 1))
    (fun E hE => ltfAbsSum_mem_polyThrToEthrList_lt_ampBase n gs P hE) (2 * k + 1) x).2
  set y := (polyThrToEthrList n gs P).countP (fun E => evalIntETHRCode n E x)
  obtain ⟨h0, hmod⟩ := eval_parityAmpModTwoPow_mod (Nat.succ_pos k) y
  have hsum_eq : ∑ t ∈ Finset.range (2 * (k + 1)), (parityAmpModTwoPow (k + 1)).getD t 0 * y ^ t =
      ∑ t ∈ Finset.range (2 * k + 1),
        (parityAmpModTwoPow (k + 1)).getD (t + 1) 0 * y ^ (t + 1) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ', h0]; simp
  rw [polyThrAmpEthrs]; dsimp only
  rw [hcnt, ← hsum_eq, hmod, countP_polyThrToEthrList_mod2]

/-- Every `E ∈ polyThrAmpEthrs n k gs P` has `E.weights.length = n`. -/
theorem weights_length_mem_polyThrAmpEthrs (n k : ℕ) (gs : List IntLTFCode) (P : F2Poly)
    {E : IntLTFCode} (hE : E ∈ polyThrAmpEthrs n k gs P) : E.weights.length = n :=
  (ethrPowStep_iter_weights_length n (polyThrAmpBase n gs P.degree)
    (parityAmpModTwoPow (k + 1)) (polyThrToEthrList n gs P) (2 * k + 1)).2 E hE

/-- Uniform bit-width upper bound on every `E ∈ polyThrAmpEthrs n k gs P`. -/
theorem ltfBits_mem_polyThrAmpEthrs_le (n k : ℕ) (gs : List IntLTFCode) (P : F2Poly)
    {E : IntLTFCode} (hE : E ∈ polyThrAmpEthrs n k gs P) :
    ltfBits E ≤ 1 + (2 * k + 1) * polyThrAmpBaseBits n gs P.degree :=
  (ethrPowStep_iter_ltfBits (coeffs := parityAmpModTwoPow (k + 1))
    (fun _ hE' => ltfBits_mem_polyThrToEthrList_le_ampBaseBits n gs P hE') (2 * k + 1)).2 E hE

/-- Every entry of `parityAmpModTwoPow m` read with default `0` is at most `2 ^ m`. -/
theorem getD_parityAmpModTwoPow_le (m t : ℕ) : (parityAmpModTwoPow m).getD t 0 ≤ 2 ^ m := by
  by_cases ht : t < (parityAmpModTwoPow m).length
  · rw [List.getD_eq_getElem _ _ ht]
    exact (mem_parityAmpModTwoPow_lt m (List.getElem_mem ht)).le
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht)]

/-- Upper bound on `(polyThrAmpEthrs n k gs P).length`. -/
theorem length_polyThrAmpEthrs_le (n k : ℕ) (gs : List IntLTFCode) (P : F2Poly) :
    (polyThrAmpEthrs n k gs P).length ≤
      (2 * k + 1) * 2 ^ (k + 1) * (polyThrEsMaxLen n gs P + 1) ^ (2 * k + 1) := by
  have hlen := (ethrPowStep_iter_lengths n (polyThrAmpBase n gs P.degree)
    (parityAmpModTwoPow (k + 1)) (polyThrToEthrList n gs P) (2 * k + 1)).2
  rw [polyThrAmpEthrs]; dsimp only; rw [hlen]
  have hEs : (polyThrToEthrList n gs P).length ≤ polyThrEsMaxLen n gs P + 1 :=
    (length_polyThrToEthrList_le n gs P).trans (Nat.le_succ _)
  calc ∑ t ∈ Finset.range (2 * k + 1),
        (parityAmpModTwoPow (k + 1)).getD (t + 1) 0 * (polyThrToEthrList n gs P).length ^ (t + 1)
      ≤ ∑ _t ∈ Finset.range (2 * k + 1),
        2 ^ (k + 1) * (polyThrEsMaxLen n gs P + 1) ^ (2 * k + 1) :=
          Finset.sum_le_sum fun t ht =>
            Nat.mul_le_mul (getD_parityAmpModTwoPow_le (k + 1) (t + 1))
              ((Nat.pow_le_pow_left hEs _).trans
                (Nat.pow_le_pow_right (Nat.succ_pos _) (by have := Finset.mem_range.mp ht; omega)))
    _ = (2 * k + 1) * 2 ^ (k + 1) * (polyThrEsMaxLen n gs P + 1) ^ (2 * k + 1) := by
          simp [mul_assoc]

/-! ### 3. Compiled `AND_2 ∘ THR` batch instance and exact column counts -/

/-- Single `AND_2 ∘ THR` `SymAndThrInstance` on `(compIndices n I).length` inputs whose `countList`
modulo `2 ^ (I.length + 1)` gives exact per-column acceptance counts of `P(gs(x))`. -/
@[expose] def polyThrBatchInst (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly) :
    SymAndThrInstance :=
  { n := (compIndices n I).length
    gates := (polyThrAmpEthrs n I.length gs P).flatMap fun E =>
      (allMasks I.length).map fun y => ethrToTwoLTFs (reindexHardwireLTFCode n I E y) }

/-- Exact per-column acceptance counts of `P(gs(x))` across all `2 ^ (compIndices n I).length`
columns in `BitString.equivFin` order. -/
@[expose] def polyThrColumnCounts (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly) :
    List ℕ :=
  (polyThrBatchInst n I gs P).countList.map (· % 2 ^ (I.length + 1))

/-- Every AND gate in `polyThrBatchInst` has fan-in `2`, so `maxFanIn ≤ 2`. -/
theorem maxFanIn_polyThrBatchInst_le (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly) :
    (polyThrBatchInst n I gs P).maxFanIn ≤ 2 := by
  refine listMax_le fun g hg => ?_
  simp only [polyThrBatchInst, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨_, _, _, _, rfl⟩ := hg
  simp [ethrToTwoLTFs]

/-- Every LTF gate inside `polyThrBatchInst` has weight list length equal to
`(polyThrBatchInst n I gs P).n`. -/
theorem weights_length_polyThrBatchInst (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly)
    {g : List IntLTFCode} (hg : g ∈ (polyThrBatchInst n I gs P).gates)
    {L : IntLTFCode} (hL : L ∈ g) : L.weights.length = (polyThrBatchInst n I gs P).n := by
  simp only [polyThrBatchInst, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨E, _, y, _, rfl⟩ := hg
  simp only [ethrToTwoLTFs, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl <;> simp [polyThrBatchInst]

/-- Gate-count upper bound for `polyThrBatchInst`. -/
theorem gates_length_polyThrBatchInst_le (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly) :
    (polyThrBatchInst n I gs P).gates.length ≤
      (2 * I.length + 1) * 2 ^ (2 * I.length + 1) *
        (polyThrEsMaxLen n gs P + 1) ^ (2 * I.length + 1) := by
  have hlen : (polyThrBatchInst n I gs P).gates.length =
      (polyThrAmpEthrs n I.length gs P).length * 2 ^ I.length := by
    simp [polyThrBatchInst, List.length_flatMap, List.map_const', List.sum_replicate,
      length_allMasks]
  rw [hlen]
  calc (polyThrAmpEthrs n I.length gs P).length * 2 ^ I.length
      ≤ ((2 * I.length + 1) * 2 ^ (I.length + 1) *
          (polyThrEsMaxLen n gs P + 1) ^ (2 * I.length + 1)) * 2 ^ I.length :=
        Nat.mul_le_mul_right _ (length_polyThrAmpEthrs_le n I.length gs P)
    _ = (2 * I.length + 1) * (2 ^ (I.length + 1) * 2 ^ I.length) *
          (polyThrEsMaxLen n gs P + 1) ^ (2 * I.length + 1) := by ring
    _ = (2 * I.length + 1) * 2 ^ (2 * I.length + 1) *
          (polyThrEsMaxLen n gs P + 1) ^ (2 * I.length + 1) := by
        rw [← pow_add, show I.length + 1 + I.length = 2 * I.length + 1 by omega]

/-- Uniform weight bit-width bound on `polyThrBatchInst` when `I.length ≤ n`. -/
theorem maxWeightBits_polyThrBatchInst_le {n : ℕ} {I : List ℕ} (hI : I.length ≤ n)
    (gs : List IntLTFCode) (P : F2Poly) :
    (polyThrBatchInst n I gs P).maxWeightBits ≤
      (2 * I.length + 1) * polyThrAmpBaseBits n gs P.degree + (n + 1).size + 3 := by
  refine listMax_le fun g hg => ?_
  simp only [polyThrBatchInst, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨E, hE, y, _, rfl⟩ := hg
  refine listMax_le fun L hL => ?_
  have hLb : ltfBits L = ltfBits (reindexHardwireLTFCode n I E y) := by
    simp only [ethrToTwoLTFs, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl <;> simp
  change ltfBits L ≤ _
  rw [hLb]
  have h1 := ltfBits_reindexHardwireLTFCode_le E y hI
  have h2 := ltfBits_mem_polyThrAmpEthrs_le n I.length gs P hE
  omega

@[simp, scoped grind =]
theorem length_polyThrColumnCounts (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (P : F2Poly) :
    (polyThrColumnCounts n I gs P).length = 2 ^ (compIndices n I).length := by
  simp [polyThrColumnCounts, polyThrBatchInst]

private theorem count_polyThrBatchInst_eq_sum {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n)
    (gs : List IntLTFCode) (P : F2Poly) (z : Fin (compIndices n I).length → Bool) :
    (polyThrBatchInst n I gs P).count z =
      ((allMasks I.length).map fun y =>
        (polyThrAmpEthrs n I.length gs P).countP fun E =>
          evalIntETHRCode n E (mergeAssign n I hnd hlt (fun a => y.getD a.val false) z)).sum := by
  unfold SymAndThrInstance.count
  dsimp only [polyThrBatchInst]
  have hflat : ∀ (Es : List IntLTFCode),
      ((Es.flatMap fun E => (allMasks I.length).map fun y =>
          ethrToTwoLTFs (reindexHardwireLTFCode n I E y)).countP
        fun g => g.all fun L => evalIntLTFCode (compIndices n I).length L z) =
      ((allMasks I.length).map fun y =>
        Es.countP fun E =>
          evalIntETHRCode n E (mergeAssign n I hnd hlt (fun a => y.getD a.val false) z)).sum := by
    intro Es; induction Es with
    | nil => simp
    | cons E t ih =>
      rw [List.flatMap_cons, List.countP_append, ih, List.countP_map]
      have hstep : ∀ (ys : List (List Bool)),
          (ys.countP ((fun g : List IntLTFCode =>
            g.all fun L => evalIntLTFCode (compIndices n I).length L z) ∘
            fun y => ethrToTwoLTFs (reindexHardwireLTFCode n I E y))) +
          (ys.map fun y => t.countP fun E' =>
            evalIntETHRCode n E' (mergeAssign n I hnd hlt (fun a => y.getD a.val false) z)).sum =
          (ys.map fun y => (E :: t).countP fun E' =>
            evalIntETHRCode n E'
              (mergeAssign n I hnd hlt (fun a => y.getD a.val false) z)).sum := by
        intro ys; induction ys with
        | nil => simp
        | cons y ys' ihys =>
          rw [List.countP_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.countP_cons]
          simp only [Function.comp_def, all_evalIntLTFCode_ethrToTwoLTFs,
            evalIntETHRCode_reindexHardwireLTFCode hnd hlt] at ihys ⊢
          omega
      exact hstep (allMasks I.length)
  exact hflat (polyThrAmpEthrs n I.length gs P)

/-- Exact column-count specification of `polyThrColumnCounts` (a step of Lemma 5.3 / Appendix A.4):
for every column index `idx < 2 ^ (compIndices n I).length`, entry `idx` of
`polyThrColumnCounts n I gs P` equals the exact number of live assignments `y : Fin I.length → Bool`
for which `P(gs(mergeAssign n I hnd hlt y z)) = true`, where
`z = (BitString.equivFin (compIndices n I).length).symm ⟨idx, hidx⟩`. -/
theorem getElem_polyThrColumnCounts {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (gs : List IntLTFCode) (P : F2Poly) (idx : ℕ)
    (hidx : idx < (polyThrColumnCounts n I gs P).length) :
    (polyThrColumnCounts n I gs P)[idx] =
      #(Finset.univ.filter fun y : Fin I.length → Bool =>
        P.eval (fun j : Fin gs.length =>
          evalIntLTFCode n gs[j.val]
            (mergeAssign n I hnd hlt y
              ((BitString.equivFin (compIndices n I).length).symm
                ⟨idx, by simpa using hidx⟩))) = true) := by
  set m := (compIndices n I).length
  have hidx_m : idx < 2 ^ m := by simpa [m] using hidx
  set z : Fin m → Bool := (BitString.equivFin m).symm ⟨idx, hidx_m⟩
  have hcnt := count_polyThrBatchInst_eq_sum hnd hlt gs P z
  have hsum_mod :
      ((allMasks I.length).map fun y =>
        (polyThrAmpEthrs n I.length gs P).countP fun E =>
          evalIntETHRCode n E (mergeAssign n I hnd hlt (fun a => y.getD a.val false) z)).sum %
          2 ^ (I.length + 1) =
      ((allMasks I.length).map fun y =>
        (P.eval fun j : Fin gs.length =>
          evalIntLTFCode n gs[j.val]
            (mergeAssign n I hnd hlt (fun a => y.getD a.val false) z)).toNat).sum %
          2 ^ (I.length + 1) := by
    have hlist_mod : ∀ (ys : List (List Bool)),
        (ys.map fun y => (polyThrAmpEthrs n I.length gs P).countP fun E =>
          evalIntETHRCode n E (mergeAssign n I hnd hlt (fun a => y.getD a.val false) z)).sum %
          2 ^ (I.length + 1) =
        (ys.map fun y => (P.eval fun j : Fin gs.length =>
          evalIntLTFCode n gs[j.val]
            (mergeAssign n I hnd hlt (fun a => y.getD a.val false) z)).toNat).sum %
          2 ^ (I.length + 1) := fun ys => by
      induction ys with
      | nil => simp
      | cons y ys' ihys =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.add_mod,
          countP_polyThrAmpEthrs_mod, ihys, Nat.add_mod_mod]
    exact hlist_mod (allMasks I.length)
  have hsum_eq :
      ((allMasks I.length).map fun y =>
        (P.eval fun j : Fin gs.length =>
          evalIntLTFCode n gs[j.val]
            (mergeAssign n I hnd hlt (fun a => y.getD a.val false) z)).toNat).sum =
      #(Finset.univ.filter fun y : Fin I.length → Bool =>
        P.eval (fun j : Fin gs.length =>
          evalIntLTFCode n gs[j.val] (mergeAssign n I hnd hlt y z)) = true) := by
    rw [allMasks_eq, List.map_map, List.sum_map_range_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
      Finset.card_filter, ← Equiv.sum_comp (BitString.equivFin I.length).symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfun : (fun a : Fin I.length => (lowBits I.length k.val).getD a.val false) =
        (BitString.equivFin I.length).symm k := funext fun a => by
      simp [lowBits_eq_ofFn_equivFin_symm, List.getD_eq_getElem?_getD, a.isLt]
    dsimp only [Function.comp_def]
    rw [hfun]
    cases P.eval (fun j : Fin gs.length =>
      evalIntLTFCode n gs[j.val]
        (mergeAssign n I hnd hlt ((BitString.equivFin I.length).symm k) z)) <;> simp
  have hlt_mod :
      #(Finset.univ.filter fun y : Fin I.length → Bool =>
        P.eval (fun j : Fin gs.length =>
          evalIntLTFCode n gs[j.val] (mergeAssign n I hnd hlt y z)) = true) <
        2 ^ (I.length + 1) := by
    have h1 : #(Finset.univ.filter fun y : Fin I.length → Bool =>
        P.eval (fun j : Fin gs.length =>
          evalIntLTFCode n gs[j.val] (mergeAssign n I hnd hlt y z)) = true) ≤ 2 ^ I.length :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    have hpos : 0 < 2 ^ I.length := Nat.two_pow_pos _
    rw [pow_succ]
    omega
  simp only [polyThrColumnCounts, List.getElem_map, SymAndThrInstance.getElem_countList]
  change (polyThrBatchInst n I gs P).count z % 2 ^ (I.length + 1) = _
  rw [hcnt, hsum_mod, hsum_eq, Nat.mod_eq_of_lt hlt_mod]

/-! ### Checked concrete non-vacuity witnesses -/

-- On `n = 1`, `I = []`, single threshold gate `x₀ ≥ 1`, and `P = g₀`:
-- column `z = [false]` has count `0`, and column `z = [true]` has count `1`.
private example :
    polyThrColumnCounts 1 [] [⟨[1], 1⟩] ⟨[[0]]⟩ = [0, 1] := by
  decide

-- On `n = 2`, `I = [0]`, constant polynomial `P = 1`: every column has both live completions (`2`).
private example :
    polyThrColumnCounts 2 [0] [⟨[1, 0], 1⟩] ⟨[[]]⟩ = [2, 2] := by
  decide

end Cslib.Circuits.Boolean.ChenTalWang
