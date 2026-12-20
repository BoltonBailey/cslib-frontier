/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Encoding
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ROABP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Certified quasipolynomial-time hitting-set generator for unknown-order ROABPs

This module gives a computable, native multi-tape quasipolynomial-time generator
`genROABPHittingSet n w δ` producing the finite hitting set `roabpHittingSet F n w δ` of
`CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/ROABP.lean` for width-`w` read-once
oblivious algebraic branching programs in `n` variables with univariate layer degrees at most `δ`
in an unknown variable order, over any field of characteristic zero
([AgrawalGurjarKorwarSaxena2015], Theorem 1).

## Construction

1. **Exact prime selection:** scans `[2 n² w⁸ + δ + 1, 2 (2 n² w⁸ + δ + 1)]` with trial division
   to locate `roabpPrime n w δ` exactly in time polynomial in unary `(n, w, δ)`.
2. **Level parameter lists:** enumerates all lists of length at most `L = ⌈lg n⌉` over
   `0, …, p - 1` by `L` rounds of extension from `[[]]`, matching `levelLists p L` with length at
   most `(L + 1) * p ^ L`.
3. **Weight and point evaluation (`genROABPHittingSet`, `pointToVec`):** computes
   `levelWeight p B a i` via modular exponentiation `powMod p x (i + 1)` folded over `a.reverse`,
   and raises each `τ ∈ {0, …, n δ (B + p) ^ L}` to that weight in binary `encNat`. Casting entries
   into any `[Field F]` reproduces `roabpHittingSet F n w δ` verbatim
   (`toFinset_map_genROABPHittingSet`), transferring `isHittingSet_roabpHittingSet` over any
   `[CharZero F]` (`isHittingSet_genROABPHittingSet`, `exists_mem_genROABPHittingSet_eval_ne_zero`).
4. **Native quasipolynomial runtime (`exists_computableInO_genROABPHittingSet`):** certifies a
   polynomial-time padded generator on `((n, w, δ), N)` (capping intermediate list lengths and
   power exponents by unary `N`), instantiates `N = 2 ^ ν(n, w, δ)` with
   `ν(n, w, δ) = (⌈lg n⌉ + 1) * ((B + p).size + 1)` via
   `Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pad`, and bounds the resulting
   time, space, and encoded output length (including binary bit-lengths of `τ ^ (levelWeight ...)`)
   by `(n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1))` (and hence `(n * w * δ + 2) ^ O(⌈lg n⌉ + 1)`
   for positive `n, w, δ` via `additive_quasipoly_le_mul`).

## Main definitions

* `Cslib.Circuits.Arithmetic.encROABPParams`: documented unary parameter-triple encoding
  (reusing `Cslib.Circuits.Arithmetic.encNatPointList` and `Cslib.Circuits.Arithmetic.pointToVec`
  from `CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/Encoding.lean`).
* `Cslib.Circuits.Arithmetic.genROABPHittingSet`: computable hitting-set list generator.

## Main results

* `Cslib.Circuits.Arithmetic.toFinset_map_genROABPHittingSet`: exact equality with
  `roabpHittingSet F n w δ` over any field `F`.
* `Cslib.Circuits.Arithmetic.isHittingSet_genROABPHittingSet`,
  `Cslib.Circuits.Arithmetic.exists_mem_genROABPHittingSet_eval_ne_zero`: hitting-set correctness
  for unknown-order ROABPs over any `[Field F] [CharZero F]`.
* `Cslib.Circuits.Arithmetic.exists_computableInO_genROABPHittingSet`: native multi-tape
  quasipolynomial time, workspace, and encoded-output bounds on unary `(n, w, δ)`.
* `Cslib.Circuits.Arithmetic.additive_quasipoly_le_mul`: comparison with the multiplicative
  quasipolynomial base for positive `n, w, δ`.

## References

* [M. Agrawal, R. Gurjar, A. Korwar, N. Saxena, *Hitting-sets for ROABP and sum of
  set-multilinear circuits*][AgrawalGurjarKorwarSaxena2015], arXiv:1406.7535v1, Theorem 1 (p. 2),
  §2 (p. 5), and §3, Lemmas 6 and 8 (pp. 7–8) (locator not re-verified against primary PDF)
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM

/-! ### Encodings and computable generator definitions -/

/-- Unary encoding of an ROABP parameter triple `(n, w, δ)` as a right-nested `encProd` of
`encUnary` encodings (`n` and `w` framed, `δ` unframed). -/
abbrev encROABPParams : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encUnary encUnary)

/-- Lower bound `2 n² w⁸ + δ + 1` for the prime selected in the ROABP hitting set. -/
private def roabpPrimeBound (n w δ : ℕ) : ℕ :=
  2 * n * (w ^ 2) ^ 4 * n + δ + 1

/-- Computable trial-division search finding the least prime `≥ 2 n² w⁸ + δ + 1` within the
Bertrand window `[2 n² w⁸ + δ + 1, 2 (2 n² w⁸ + δ + 1)]`. -/
private def computeROABPPrime (n w δ : ℕ) : ℕ :=
  let b := roabpPrimeBound n w δ
  ((List.range (2 * b + 1)).find? fun q => decide (b ≤ q) && decide q.Prime).getD 0

/-- One extension round for parameter lists over `0, …, p - 1`: keep the empty list and prepend
every `x < p` to every list in `acc`. -/
private def levelListsStep (p : ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  [] :: (List.range p).flatMap fun x => acc.map (x :: ·)

/-- Computable enumeration of all parameter lists of length at most `L` with entries below `p`. -/
private def levelListsList (p L : ℕ) : List (List ℕ) :=
  (levelListsStep p)^[L] [[]]

/-- Computable evaluation of `levelWeight p B a i` by folding `x ^ (i + 1) % p` (or `1` at
`p = 0`) over `a.reverse`. -/
private def evalLevelWeight (p B : ℕ) (a : List ℕ) (i : ℕ) : ℕ :=
  a.reverse.foldl (fun acc x => B * acc + if p = 0 then 1 else x ^ (i + 1) % p) 1

/-- A single `n`-coordinate hitting-set point `(τ ^ evalLevelWeight p B a i)_{i < n}`. -/
private def genROABPPoint (n p B : ℕ) (a : List ℕ) (τ : ℕ) : List ℕ :=
  (List.range n).map fun i => τ ^ evalLevelWeight p B a i

/-- Computable quasipolynomial hitting-set generator for width-`w` unknown-order ROABPs in `n`
variables with layer degrees at most `δ`. -/
def genROABPHittingSet (n w δ : ℕ) : List (List ℕ) :=
  let p := computeROABPPrime n w δ
  let B := n * δ * p + 1
  let L := Nat.clog 2 n
  let T := n * δ * (B + p) ^ L + 1
  (levelListsList p L).flatMap fun a =>
    (List.range T).map fun τ =>
      genROABPPoint n p B a τ

/-! ### Correctness and exact bridge to `roabpHittingSet` -/

private theorem computeROABPPrime_eq_roabpPrime (n w δ : ℕ) :
    computeROABPPrime n w δ = roabpPrime n w δ := by
  have hpred : (decide (roabpPrimeBound n w δ ≤ roabpPrime n w δ) &&
      decide (roabpPrime n w δ).Prime) = true := by
    simp [roabpPrimeBound, lt_roabpPrime, roabpPrime_prime]
  rcases hfind : (List.range (2 * roabpPrimeBound n w δ + 1)).find?
      (fun q => decide (roabpPrimeBound n w δ ≤ q) && decide q.Prime) with _ | q
  · exact absurd (List.find?_eq_none.1 hfind _
      (List.mem_range.2 (Nat.lt_succ_of_le (roabpPrime_le n w δ)))) (by simp [hpred])
  · obtain ⟨hq, i, hi, rfl, hmin⟩ := List.find?_eq_some_iff_getElem.1 hfind
    simp only [computeROABPPrime, hfind, Option.getD_some, List.getElem_range,
      Bool.and_eq_true, decide_eq_true_eq] at hq hmin ⊢
    exact le_antisymm (not_lt.1 fun hlt => absurd (hmin _ hlt) (by simp [hpred]))
      (roabpPrime_le_of_prime hq.2 hq.1)

private theorem mem_levelListsStep {p : ℕ} {acc : List (List ℕ)} {a : List ℕ} :
    a ∈ levelListsStep p acc ↔ a = [] ∨ ∃ x < p, ∃ as ∈ acc, a = x :: as := by
  simp [levelListsStep, eq_comm]

private theorem mem_levelListsList {p L : ℕ} {a : List ℕ} :
    a ∈ levelListsList p L ↔ a.length ≤ L ∧ ∀ x ∈ a, x < p := by
  induction L generalizing a with
  | zero => simp [levelListsList]; grind
  | succ L ih =>
    rw [levelListsList, Function.iterate_succ_apply', ← levelListsList, mem_levelListsStep]
    cases a <;> simp [ih, and_left_comm]

private theorem length_levelListsList_le_max (p : ℕ) :
    ∀ L, (levelListsList p L).length ≤ (L + 1) * max 1 p ^ L
  | 0 => by simp [levelListsList]
  | L + 1 => by
    have hstep : (levelListsList p (L + 1)).length = p * (levelListsList p L).length + 1 := by
      simp [levelListsList, Function.iterate_succ_apply', levelListsStep, List.length_flatMap,
        List.sum_replicate]
    rw [hstep, pow_succ']
    nlinarith [le_max_left 1 p, Nat.one_le_pow L (max 1 p) (le_max_left 1 p),
      Nat.mul_le_mul (le_max_right 1 p) (length_levelListsList_le_max p L)]

private theorem evalLevelWeight_eq_levelWeight {n p B : ℕ} (hp : p ≠ 0) :
    ∀ (a : List ℕ) (i : Fin n), evalLevelWeight p B a i.val = levelWeight p B a i
  | [], _ => by simp [evalLevelWeight]
  | x :: xs, i => by
    simpa [evalLevelWeight, hp] using
      congrArg (B * · + x ^ (i.val + 1) % p) (evalLevelWeight_eq_levelWeight hp xs i)

/-- Every point in `genROABPHittingSet n w δ` has length `n`. -/
theorem length_eq_of_mem_genROABPHittingSet {n w δ : ℕ} {pt : List ℕ}
    (hpt : pt ∈ genROABPHittingSet n w δ) : pt.length = n := by
  simp only [genROABPHittingSet, List.mem_flatMap, List.mem_map, List.mem_range] at hpt
  obtain ⟨_, -, _, -, rfl⟩ := hpt
  simp [genROABPPoint]

/-- Quasipolynomial upper bound on the number of generated points in `genROABPHittingSet n w δ`. -/
theorem length_genROABPHittingSet_le (n w δ : ℕ) :
    (genROABPHittingSet n w δ).length ≤
      (Nat.clog 2 n + 1) * roabpPrime n w δ ^ Nat.clog 2 n *
        (n * δ * (n * δ * roabpPrime n w δ + 1 + roabpPrime n w δ) ^ Nat.clog 2 n + 1) := by
  simp only [genROABPHittingSet, computeROABPPrime_eq_roabpPrime, List.length_flatMap,
    List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  exact Nat.mul_le_mul_right _ <| by
    simpa [max_eq_right (Nat.succ_le_of_lt (roabpPrime_prime n w δ).pos)] using
      length_levelListsList_le_max (roabpPrime n w δ) (Nat.clog 2 n)

private theorem pointToVec_genROABPPoint {F : Type*} [Semiring F] {n p B : ℕ} (hp : p ≠ 0)
    (a : List ℕ) (τ : ℕ) :
    pointToVec F n (genROABPPoint n p B a τ) = fun i => (τ : F) ^ levelWeight p B a i :=
  funext fun _ => by simp [pointToVec, genROABPPoint, List.getD_eq_getElem?_getD,
    evalLevelWeight_eq_levelWeight hp]

/-- Exact membership equivalence between `roabpHittingSet F n w δ` and the points produced by
`genROABPHittingSet n w δ` cast into any field `F`. -/
theorem mem_roabpHittingSet_iff_exists_mem_genROABPHittingSet {F : Type*} [Field F]
    {n w δ : ℕ} {v : Fin n → F} :
    v ∈ roabpHittingSet F n w δ ↔
      ∃ pt ∈ genROABPHittingSet n w δ, pointToVec F n pt = v := by
  have hp : roabpPrime n w δ ≠ 0 := (roabpPrime_prime n w δ).ne_zero
  simp only [mem_roabpHittingSet, genROABPHittingSet, computeROABPPrime_eq_roabpPrime,
    List.mem_flatMap, List.mem_map, List.mem_range, mem_levelListsList]
  exact ⟨fun ⟨a, hlen, ha, τ, hτ, hv⟩ =>
      ⟨_, ⟨a, ⟨hlen, ha⟩, τ, hτ, rfl⟩, hv ▸ pointToVec_genROABPPoint hp a τ⟩,
    fun ⟨_, ⟨a, ⟨hlen, ha⟩, τ, hτ, rfl⟩, hv⟩ =>
      ⟨a, hlen, ha, τ, hτ, hv ▸ pointToVec_genROABPPoint hp a τ⟩⟩

/-- Over any field `F`, casting `genROABPHittingSet n w δ` into `Fin n → F` reproduces
`roabpHittingSet F n w δ` exactly. -/
theorem toFinset_map_genROABPHittingSet (F : Type*) [Field F] (n w δ : ℕ)
    [DecidableEq (Fin n → F)] :
    ((genROABPHittingSet n w δ).map (pointToVec F n)).toFinset = roabpHittingSet F n w δ := by
  ext v
  simp only [List.mem_toFinset, List.mem_map, mem_roabpHittingSet_iff_exists_mem_genROABPHittingSet]

/-- **Hitting-set correctness of `genROABPHittingSet`:** over any field of characteristic zero,
the points produced by `genROABPHittingSet n w δ` form a hitting set for width-`w` unknown-order
ROABPs in `n` variables with layer degrees at most `δ`. -/
theorem isHittingSet_genROABPHittingSet (F : Type*) [Field F] [CharZero F] (n w δ : ℕ)
    [DecidableEq (Fin n → F)] :
    IsHittingSet (((genROABPHittingSet n w δ).map (pointToVec F n)).toFinset)
      {f | IsROABP w δ f} :=
  toFinset_map_genROABPHittingSet F n w δ ▸ isHittingSet_roabpHittingSet

/-- Explicit point-witness form of `isHittingSet_genROABPHittingSet`: for every nonzero polynomial
`f` with `IsROABP w δ f` over a characteristic-zero field `F`, some `n`-entry point generated by
`genROABPHittingSet n w δ` evaluates `f` to a nonzero value. -/
theorem exists_mem_genROABPHittingSet_eval_ne_zero {F : Type*} [Field F] [CharZero F]
    {n w δ : ℕ} {f : MvPolynomial (Fin n) F} (hf : IsROABP w δ f) (hf0 : f ≠ 0) :
    ∃ pt ∈ genROABPHittingSet n w δ,
      pt.length = n ∧ MvPolynomial.eval (pointToVec F n pt) f ≠ 0 := by
  obtain ⟨v, hv, hne⟩ := isHittingSet_roabpHittingSet (F := F) (n := n) (w := w) (δ := δ) f hf hf0
  obtain ⟨pt, hpt, rfl⟩ := mem_roabpHittingSet_iff_exists_mem_genROABPHittingSet.1 hv
  exact ⟨pt, hpt, length_eq_of_mem_genROABPHittingSet hpt, hne⟩

/-! ### Native multi-tape quasipolynomial running-time certificate -/

@[local fun_prop]
private theorem computableInPolyTime_computeROABPPrime {α : Type} {encIn : α ↪ List Bool}
    {n w δ : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) (hδ : ComputableInPolyTime δ encIn encUnary) :
    ComputableInPolyTime (fun x => computeROABPPrime (n x) (w x) (δ x)) encIn encUnary := by
  have : ComputableInPolyTime (fun p : α × ℕ => decide p.2.Prime)
      (encProd encIn encUnary) encBool :=
    ComputableInPolyTime.unary_decide_prime.comp (.snd _ _)
  polytime [computeROABPPrime, roabpPrimeBound]

/-- Capped extension round for `levelListsList`: keeps at most `N` lists so every intermediate
iterate has polynomially bounded encoded size in `(p, N)`. -/
private def levelListsStepPadded (p N : ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  (levelListsStep p acc).take N

/-- Parameters `(p, L, N)` for `levelListsStepPadded` iteration. -/
private structure LevelListsIn where
  /-- Prime modulus `p`. -/
  p : ℕ
  /-- Maximum list length `L`. -/
  L : ℕ
  /-- Unary length cap `N`. -/
  N : ℕ

private enc_structure encLevelListsIn : LevelListsIn where
  p : encUnary,
  L : encUnary,
  N : encUnary

private theorem levelListsStepPadded_inv (p N : ℕ) :
    ∀ i, ((levelListsStepPadded p N)^[i] [[]]).length ≤ N + 1 ∧
      ∀ a ∈ (levelListsStepPadded p N)^[i] [[]], a.length ≤ i ∧ ∀ x ∈ a, x < p
  | 0 => ⟨Nat.le_add_left 1 N, by simp⟩
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    refine ⟨(List.length_take_le _ _).trans (Nat.le_succ _), fun a ha => ?_⟩
    rcases mem_levelListsStep.1 (List.mem_of_mem_take ha) with rfl | ⟨x, hx, as, has, rfl⟩
    · simp
    · obtain ⟨hlen, hasp⟩ := (levelListsStepPadded_inv p N i).2 as has
      exact ⟨Nat.succ_le_succ hlen, List.forall_mem_cons.2 ⟨hx, hasp⟩⟩

private theorem levelListsStepPadded_eq_of_le {p L N : ℕ}
    (hN : (L + 1) * max 1 p ^ L ≤ N) :
    ∀ i ≤ L, (levelListsStepPadded p N)^[i] [[]] = (levelListsStep p)^[i] [[]]
  | 0, _ => rfl
  | i + 1, hi => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      levelListsStepPadded_eq_of_le hN i (by omega), levelListsStepPadded, List.take_of_length_le]
    simpa [levelListsList, Function.iterate_succ_apply'] using
      (length_levelListsList_le_max p (i + 1)).trans
        ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (le_max_left 1 p) hi)).trans hN)

private theorem computableInPolyTime_levelListsPadded :
    ComputableInPolyTime
      (fun q : LevelListsIn => (levelListsStepPadded q.p q.N)^[q.L] [[]])
      encLevelListsIn encNatPointList :=
  ComputableInPolyTime.iterateWith (encState := encNatPointList)
    (step := fun q acc => levelListsStepPadded q.p q.N acc) (count := LevelListsIn.L)
    .id' (by polytime) (.const [[]])
    (.listTakeWithInput (.cons' (.const [])
      (.flatMapWith (.mapWith (by polytime : ComputableInPolyTime (fun v : ℕ × List ℕ => v.1 :: v.2)
          (encProd encUnary (encList encNat)) (encList encNat))
        (.snd _ _) (.fst _ _)) (.snd _ _) (by polytime))) (by polytime))
    (ComputableInPolyTime.polyBounded
      (f := fun q : LevelListsIn => (q.N + 1) * (2 * (q.L * (2 * q.p + 1)) + 1)) (by polytime))
    fun q i hi => length_encList_le_mul (encList encNat) (levelListsStepPadded_inv q.p q.N i).1
      fun a ha => length_encList_le_mul encNat
        (((levelListsStepPadded_inv q.p q.N i).2 a ha).1.trans hi)
        fun x hx => by
          simpa only [encNat_apply, Nat.size_eq_bits_len] using
            (Nat.size_le_self x).trans (((levelListsStepPadded_inv q.p q.N i).2 a ha).2 x hx).le

/-- Binary parameters `(p, B, i)` for `evalLevelWeight`. -/
private structure EvalWeightPar where
  /-- Prime modulus `p`. -/
  p : ℕ
  /-- Radix base `B`. -/
  B : ℕ
  /-- Variable index `i`. -/
  i : ℕ

private enc_structure encEvalWeightPar : EvalWeightPar where
  p : encNat,
  B : encNat,
  i : encNat

private theorem evalLevelWeight_fold_le (p B i : ℕ) (l : List ℕ) :
    l.foldl (fun acc x => B * acc + powMod p x (i + 1)) 1 ≤ (B + max 1 p + 1) ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, pow_succ']
    have hpm : powMod p x (i + 1) ≤ max 1 p := by
      by_cases hp0 : p = 0
      · simp [powMod, hp0]
      · simp only [powMod, hp0, ↓reduceIte]
        exact le_max_of_le_right (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le
    nlinarith [Nat.one_le_pow l.length (B + max 1 p + 1) (by omega)]

@[local fun_prop]
private theorem computableInPolyTime_evalLevelWeight {α : Type} {encIn : α ↪ List Bool}
    {p B i : α → ℕ} {a : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat) (hB : ComputableInPolyTime B encIn encNat)
    (ha : ComputableInPolyTime a encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => evalLevelWeight (p x) (B x) (a x) (i x)) encIn encNat :=
  (ComputableInPolyTime.foldlWith (encA := encNat) (encB := encNat)
    (encL := encList encNat) (encP := encEvalWeightPar)
    (step := fun par acc x => par.B * acc + powMod par.p x (par.i + 1))
    (par := fun x => EvalWeightPar.mk (p x) (B x) (i x)) (list := fun x => (a x).reverse)
    (by polytime) (by polytime) (.const 1)
    (.binary_add' (by polytime)
      (computableInPolyTime_powMod (by polytime) (by polytime) (by polytime)))
    (ComputableInPolyTime.polyBounded
      (f := fun x => (a x).length * ((B x).size + (p x).size + 4) + 1) (by polytime))
    fun x j _ => by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      have hbase : (B x + max 1 (p x) + 1).size ≤ (B x).size + (p x).size + 4 :=
        ((Nat.size_le_size (by omega : _ ≤ B x + (p x + 2))).trans (Nat.size_add_le ..)).trans
          (by linarith [Nat.size_add_le (p x) 2, show (2 : ℕ).size = 2 by decide])
      exact ((Nat.size_le_size (evalLevelWeight_fold_le (p x) (B x) (i x) _)).trans
        (Nat.size_pow_le _ _)).trans (Nat.add_le_add_right
          (Nat.mul_le_mul (by simp [List.length_take]) hbase) 1)).of_enc_eq fun _ => rfl

/-- Padded polynomial-time version of `genROABPHittingSet`: caps the intermediate level-list count,
the `τ`-range bound `(B + p) ^ L`, and each exponent `evalLevelWeight p B a i` by the unary
padding parameter `N`. -/
private def genROABPHittingSetPadded (q : (ℕ × ℕ × ℕ) × ℕ) : List (List ℕ) :=
  let (n, w, δ) := q.1
  let N := q.2
  let p := computeROABPPrime n w δ
  let B := n * δ * p + 1
  let L := Nat.clog 2 n
  let M := min N ((B + p) ^ L)
  let T := n * δ * M + 1
  ((levelListsStepPadded p N)^[L] [[]]).flatMap fun a =>
    (List.range T).map fun τ =>
      (List.range n).map fun i =>
        τ ^ min N (evalLevelWeight p B a i)

/-- Precomputed generator parameters for `genROABPHittingSetPadded`. -/
private structure ROABPGenCtx where
  /-- Number of variables `n`. -/
  n : ℕ
  /-- Prime modulus `p = computeROABPPrime n w δ`. -/
  p : ℕ
  /-- Radix base `B = n * δ * p + 1`. -/
  B : ℕ
  /-- Evaluation range size `T = n * δ * min N ((B + p) ^ L) + 1`. -/
  T : ℕ
  /-- Unary cap `N`. -/
  N : ℕ

private enc_structure encROABPGenCtx : ROABPGenCtx where
  n : encUnary,
  p : encNat,
  B : encNat,
  T : encUnary,
  N : encUnary

/-- Padding exponent `ν(n, w, δ) = (⌈lg n⌉ + 1) * ((B + p).size + 1)`: computable in polynomial
time in unary, with `2 ^ ν` dominating both `(B + p) ^ ⌈lg n⌉` and `(⌈lg n⌉ + 1) * p ^ ⌈lg n⌉`. -/
private def roabpPadExp (q : ℕ × ℕ × ℕ) : ℕ :=
  let (n, w, δ) := q
  let p := computeROABPPrime n w δ
  let B := n * δ * p + 1
  (Nat.clog 2 n + 1) * ((B + p).size + 1)

private theorem computableInPolyTime_roabpPadExp :
    ComputableInPolyTime roabpPadExp encROABPParams encUnary := by
  polytime [roabpPadExp]

private theorem genROABPHittingSetPadded_eq : ∀ q : ℕ × ℕ × ℕ,
    genROABPHittingSetPadded (q, 2 ^ roabpPadExp q) =
      let (n, w, δ) := q; genROABPHittingSet n w δ
  | ⟨n, w, δ⟩ => by
    dsimp only [genROABPHittingSetPadded, genROABPHittingSet, roabpPadExp]
    set p := computeROABPPrime n w δ
    set B := n * δ * p + 1
    set L := Nat.clog 2 n
    have hp_pos : 0 < p := show 0 < computeROABPPrime n w δ from
      computeROABPPrime_eq_roabpPrime n w δ ▸ (roabpPrime_prime n w δ).pos
    have hN : (L + 1) * (B + p) ^ L ≤ 2 ^ ((L + 1) * ((B + p).size + 1)) :=
      ((Nat.mul_le_mul Nat.lt_two_pow_self ((Nat.pow_le_pow_left (Nat.lt_size_self _).le L).trans_eq
          (by rw [← pow_mul, mul_comm]))).trans_eq
        (by rw [← pow_add, show L + L * (B + p).size = L * ((B + p).size + 1) by ring])).trans
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ L)))
    have hM_le := (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans hN
    rw [levelListsStepPadded_eq_of_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (max_le (by omega) (Nat.le_add_left p B)) L)).trans hN) L le_rfl, Nat.min_eq_right hM_le]
    refine congrArg List.flatten <| List.map_congr_left fun a ha => List.map_congr_left fun τ _ =>
      List.map_congr_left fun i hi => congrArg (τ ^ ·) <| Nat.min_eq_right <| by
        rw [evalLevelWeight_eq_levelWeight (n := n) hp_pos.ne' a ⟨i, List.mem_range.1 hi⟩]
        exact (levelWeight_le hp_pos (Nat.succ_pos _) a _).trans
          ((Nat.pow_le_pow_right (by omega) (mem_levelListsList.1 ha).1).trans hM_le)

private theorem computableInPolyTime_genROABPHittingSetPadded :
    ComputableInPolyTime genROABPHittingSetPadded
      (encProd encROABPParams encUnary) encNatPointList :=
  (ComputableInPolyTime.flatMapWith (encA := encList encNat) (encB := encList encNat)
    (encP := encROABPGenCtx)
    (f := fun x : ROABPGenCtx × List ℕ =>
      (List.range x.1.T).map fun τ => (List.range x.1.n).map fun i =>
        τ ^ min x.1.N (evalLevelWeight x.1.p x.1.B x.2 i))
    (par := fun q : (ℕ × ℕ × ℕ) × ℕ =>
      let p := computeROABPPrime q.1.1 q.1.2.1 q.1.2.2
      ROABPGenCtx.mk q.1.1 p (q.1.1 * q.1.2.2 * p + 1)
        (q.1.1 * q.1.2.2 * min q.2 ((q.1.1 * q.1.2.2 * p + 1 + p) ^ Nat.clog 2 q.1.1) + 1) q.2)
    (by polytime) (by polytime)
    (computableInPolyTime_levelListsPadded.comp (g := fun q : (ℕ × ℕ × ℕ) × ℕ =>
      LevelListsIn.mk (computeROABPPrime q.1.1 q.1.2.1 q.1.2.2) (Nat.clog 2 q.1.1) q.2)
      (by polytime))).of_enc_eq fun ⟨⟨_, _, _⟩, _⟩ => rfl

private theorem two_pow_roabpPadExp_le (n w δ : ℕ) :
    2 ^ roabpPadExp (n, w, δ) ≤ (n + w + δ + 2) ^ (18 * (Nat.clog 2 n + 1)) := by
  dsimp only [roabpPadExp]
  set p := computeROABPPrime n w δ
  generalize hQ : n + w + δ + 2 = Q
  have hp : p ≤ Q ^ 13 := by
    have h1 : p ≤ 2 * (2 * n * (w ^ 2) ^ 4 * n + δ + 1) := by
      simpa only [p, computeROABPPrime_eq_roabpPrime] using roabpPrime_le n w δ
    have h2 : 2 * n * (w ^ 2) ^ 4 * n ≤ Q ^ 11 :=
      (show _ ≤ Q * Q * (Q ^ 2) ^ 4 * Q by gcongr <;> omega).trans_eq (by ring)
    nlinarith [Nat.le_self_pow (by decide : 11 ≠ 0) Q,
      show Q ^ 13 = Q ^ 2 * Q ^ 11 by ring, show 4 ≤ Q ^ 2 by nlinarith]
  have hsz : 2 ^ ((n * δ * p + 1 + p).size + 1) ≤ Q ^ 18 := by
    have hnd : n * δ * p + 1 + p ≤ Q ^ 15 := by
      nlinarith [Nat.mul_le_mul_left (n * δ) hp, Nat.one_le_pow 13 Q (by omega),
        show Q ^ 15 = Q ^ 2 * Q ^ 13 by ring, show n * δ + 2 ≤ Q ^ 2 by nlinarith]
    rw [pow_succ']
    nlinarith [Nat.two_pow_size_le (n * δ * p + 1 + p), Nat.one_le_pow 15 Q (by omega),
      show Q ^ 18 = Q ^ 3 * Q ^ 15 by ring,
      (by decide : 6 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left (by omega : 2 ≤ Q) 3)]
  rw [Nat.mul_comm (Nat.clog 2 n + 1), pow_mul]
  exact (Nat.pow_le_pow_left hsz _).trans_eq (by rw [← pow_mul])

/-- **Native multi-tape quasipolynomial time, workspace, and output-length certificate for
`genROABPHittingSet`:** on unary `(n, w, δ)`, `genROABPHittingSet n w δ` (with binary-encoded
integer coordinates `τ ^ levelWeight ...`) is computable in `ComputableInOWithOutput` time and space
`O((n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1)))` for an absolute constant `C`. -/
theorem exists_computableInO_genROABPHittingSet :
    ∃ C : ℕ, ComputableInOWithOutput
      (fun q : ℕ × ℕ × ℕ => let (n, w, δ) := q; genROABPHittingSet n w δ)
      encROABPParams encNatPointList
      (fun q => let (n, w, δ) := q; (n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1)))
      (fun q => let (n, w, δ) := q; (n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1))) := by
  obtain ⟨C₀, D, hpad⟩ :=
    computableInPolyTime_genROABPHittingSetPadded.exists_computableInO_pad
      computableInPolyTime_roabpPadExp
  have hbound : ∀ q : ℕ × ℕ × ℕ,
      C₀ * 2 ^ (D * roabpPadExp q) * ((encROABPParams q).length + 1) ^ D ≤
        (C₀ + 1) * ((q.1 + q.2.1 + q.2.2 + 2) ^ (20 * D * (Nat.clog 2 q.1 + 1)) + 1) := by
    rintro ⟨n, w, δ⟩
    set Q := n + w + δ + 2
    have h1 : 2 ^ (D * roabpPadExp (n, w, δ)) ≤ Q ^ (18 * D * (Nat.clog 2 n + 1)) := by
      rw [Nat.mul_comm D, pow_mul]
      exact (Nat.pow_le_pow_left (two_pow_roabpPadExp_le n w δ) D).trans_eq
        (by rw [← pow_mul, show 18 * (Nat.clog 2 n + 1) * D = 18 * D * (Nat.clog 2 n + 1) by ring])
    have h2 : ((encROABPParams (n, w, δ)).length + 1) ^ D ≤ Q ^ (2 * D * (Nat.clog 2 n + 1)) := by
      have : (encROABPParams (n, w, δ)).length + 1 ≤ 2 * Q := by enc_len [encROABPParams]
      exact ((Nat.pow_le_pow_left (by nlinarith [show 2 ≤ Q by omega] : _ ≤ Q ^ 2) D).trans_eq
        (by rw [← pow_mul])).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    exact ((Nat.mul_le_mul (Nat.mul_le_mul_left C₀ h1) h2).trans_eq (by
      rw [Nat.mul_assoc, ← pow_add,
        show 18 * D * (Nat.clog 2 n + 1) + 2 * D * (Nat.clog 2 n + 1) =
          20 * D * (Nat.clog 2 n + 1) by ring])).trans
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  exact ⟨20 * D,
    (hpad.of_enc_eq fun q => congrArg encNatPointList (genROABPHittingSetPadded_eq q).symm).mono
      (C₀ + 1) hbound hbound⟩

/-- On positive parameters `1 ≤ n`, `1 ≤ w`, `1 ≤ δ`, the additive quasipolynomial bound
`(n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1))` is bounded by the multiplicative form
`(n * w * δ + 2) ^ (2 * C * (Nat.clog 2 n + 1))`. -/
theorem additive_quasipoly_le_mul {n w δ C : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (hδ : 1 ≤ δ) :
    (n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1)) ≤
      (n * w * δ + 2) ^ (2 * C * (Nat.clog 2 n + 1)) := by
  have hbase : n + w + δ + 2 ≤ (n * w * δ + 2) ^ 2 := by
    nlinarith [Nat.le_mul_of_pos_right n hw, Nat.le_mul_of_pos_right (n * w) hδ,
      Nat.le_mul_of_pos_left w hn, Nat.le_mul_of_pos_left δ (Nat.mul_pos hn hw)]
  exact (Nat.pow_le_pow_left hbase _).trans_eq (by rw [← pow_mul, ← mul_assoc])

/-! ### Boundary and non-vacuity checks -/

-- Boundary check (`n = 0`): for zero variables, `Nat.clog 2 0 = 0`, `T = 1`, and the generator
-- emits the single empty point `[[]]`.
private example (w δ : ℕ) : genROABPHittingSet 0 w δ = [[]] := by
  simp [genROABPHittingSet, levelListsList, genROABPPoint]

-- Non-vacuity check (`n = 1, w = 1, δ = 1` over `ℚ`): `genROABPHittingSet 1 1 1` hits the
-- nonzero width-1 degree-1 ROABP polynomial `X 0 - 1` (showing that the generated set contains
-- a point where `X 0 ≠ 1`).
private example :
    ∃ pt ∈ genROABPHittingSet 1 1 1,
      pt.length = 1 ∧
        MvPolynomial.eval (pointToVec ℚ 1 pt)
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) - 1) ≠ 0 :=
  exists_mem_genROABPHittingSet_eval_ne_zero
    ⟨[0], fun _ _ _ => Polynomial.X - 1, 0, 0, by simp,
      fun _ _ _ => by rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C],
      by simp [roabpProd, Matrix.map]⟩
    fun h => by simpa using congrArg (MvPolynomial.eval (0 : Fin 1 → ℚ)) h

end Cslib.Circuits.Arithmetic
