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
  unfold computeROABPPrime
  set b := roabpPrimeBound n w δ
  set pred : ℕ → Bool := fun q => decide (b ≤ q) && decide q.Prime
  have hmem : roabpPrime n w δ ∈ List.range (2 * b + 1) :=
    List.mem_range.2 (Nat.lt_succ_of_le (roabpPrime_le n w δ))
  have hpred : pred (roabpPrime n w δ) = true := by
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨lt_roabpPrime n w δ, roabpPrime_prime n w δ⟩
  rcases hfind : (List.range (2 * b + 1)).find? pred with _ | q
  · exact absurd (List.find?_eq_none.1 hfind _ hmem) (by simp [hpred])
  · dsimp only
    rw [hfind]
    simp only [Option.getD_some]
    have hq_pred := List.find?_some hfind
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hq_pred
    have hle1 : roabpPrime n w δ ≤ q := roabpPrime_le_of_prime hq_pred.2 hq_pred.1
    have hle2 : q ≤ roabpPrime n w δ := by
      by_contra hgt
      obtain ⟨_, i, hi, hqi, hmin⟩ := List.find?_eq_some_iff_getElem.1 hfind
      simp only [List.length_range] at hi
      simp only [List.getElem_range] at hqi
      have hfalse := hmin (roabpPrime n w δ) (by omega)
      simp only [List.getElem_range] at hfalse
      exact absurd hfalse (by simp [hpred])
    omega

private theorem mem_levelListsStep {p : ℕ} {acc : List (List ℕ)} {a : List ℕ} :
    a ∈ levelListsStep p acc ↔ a = [] ∨ ∃ x < p, ∃ as ∈ acc, a = x :: as := by
  simp only [levelListsStep, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro (rfl | ⟨x, hx, as, has, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, as, has, rfl⟩
  · rintro (rfl | ⟨x, hx, as, has, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, as, has, rfl⟩

private theorem mem_levelListsList {p L : ℕ} {a : List ℕ} :
    a ∈ levelListsList p L ↔ a.length ≤ L ∧ ∀ x ∈ a, x < p := by
  induction L generalizing a with
  | zero =>
    simp only [levelListsList, Function.iterate_zero, id_eq, List.mem_singleton, Nat.le_zero,
      List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | succ L ih =>
    rw [levelListsList, Function.iterate_succ_apply', ← levelListsList, mem_levelListsStep]
    cases a with
    | nil => simp
    | cons x as =>
      simp only [reduceCtorEq, List.cons.injEq, false_or, List.length_cons,
        Nat.add_le_add_iff_right, List.mem_cons, forall_eq_or_imp, ih]
      refine ⟨fun ⟨y, hy, bs, ⟨hlen, hbs⟩, hxy, has⟩ => ?_,
        fun ⟨hlen, hx, has⟩ => ⟨x, hx, as, ⟨hlen, has⟩, rfl, rfl⟩⟩
      subst hxy
      subst has
      exact ⟨hlen, hy, hbs⟩

private theorem length_levelListsStep (p : ℕ) (acc : List (List ℕ)) :
    (levelListsStep p acc).length = 1 + p * acc.length := by
  simp [levelListsStep, List.length_flatMap, List.sum_replicate, Nat.add_comm]

private theorem length_levelListsList_le_max (p L : ℕ) :
    (levelListsList p L).length ≤ (L + 1) * max 1 p ^ L := by
  induction L with
  | zero => simp [levelListsList]
  | succ L ih =>
    rw [levelListsList, Function.iterate_succ_apply', ← levelListsList, length_levelListsStep]
    have hm : 1 ≤ max 1 p := le_max_left 1 p
    have hp : p ≤ max 1 p := le_max_right 1 p
    have hpow : 1 ≤ max 1 p ^ (L + 1) := Nat.one_le_pow _ _ hm
    calc 1 + p * (levelListsList p L).length
        ≤ 1 + max 1 p * ((L + 1) * max 1 p ^ L) :=
          Nat.add_le_add_left (Nat.mul_le_mul hp ih) 1
      _ = 1 + (L + 1) * max 1 p ^ (L + 1) := by
          rw [pow_succ']
          ring
      _ ≤ max 1 p ^ (L + 1) + (L + 1) * max 1 p ^ (L + 1) := Nat.add_le_add_right hpow _
      _ = (L + 2) * max 1 p ^ (L + 1) := by ring

private theorem evalLevelWeight_eq_levelWeight {n p B : ℕ} (hp : p ≠ 0) (a : List ℕ) (i : Fin n) :
    evalLevelWeight p B a i.val = levelWeight p B a i := by
  induction a with
  | nil => simp [evalLevelWeight]
  | cons x xs ih =>
    unfold evalLevelWeight at ih ⊢
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      levelWeight_cons]
    rw [ih]
    simp only [hp, ↓reduceIte]

/-- Every point in `genROABPHittingSet n w δ` has length `n`. -/
theorem length_eq_of_mem_genROABPHittingSet {n w δ : ℕ} {pt : List ℕ}
    (hpt : pt ∈ genROABPHittingSet n w δ) : pt.length = n := by
  simp only [genROABPHittingSet, List.mem_flatMap, List.mem_map, List.mem_range] at hpt
  rcases hpt with ⟨a, -, τ, -, rfl⟩
  simp [genROABPPoint]

/-- Quasipolynomial upper bound on the number of generated points in `genROABPHittingSet n w δ`. -/
theorem length_genROABPHittingSet_le (n w δ : ℕ) :
    (genROABPHittingSet n w δ).length ≤
      (Nat.clog 2 n + 1) * roabpPrime n w δ ^ Nat.clog 2 n *
        (n * δ * (n * δ * roabpPrime n w δ + 1 + roabpPrime n w δ) ^ Nat.clog 2 n + 1) := by
  simp only [genROABPHittingSet, computeROABPPrime_eq_roabpPrime, List.length_flatMap,
    List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  have hlen : (levelListsList (roabpPrime n w δ) (Nat.clog 2 n)).length ≤
      (Nat.clog 2 n + 1) * roabpPrime n w δ ^ Nat.clog 2 n := by
    simpa [max_eq_right (Nat.succ_le_of_lt (roabpPrime_prime n w δ).pos)] using
      length_levelListsList_le_max (roabpPrime n w δ) (Nat.clog 2 n)
  exact Nat.mul_le_mul_right _ hlen

private theorem pointToVec_genROABPPoint {F : Type*} [Semiring F] {n p B : ℕ} (hp : p ≠ 0)
    (a : List ℕ) (τ : ℕ) :
    pointToVec F n (genROABPPoint n p B a τ) = fun i => (τ : F) ^ levelWeight p B a i := by
  funext i
  have hi : i.val < (genROABPPoint n p B a τ).length := by
    simp [genROABPPoint]
  simp only [pointToVec, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.getD_some, genROABPPoint, List.getElem_map, List.getElem_range,
    evalLevelWeight_eq_levelWeight hp, Nat.cast_pow]

/-- Exact membership equivalence between `roabpHittingSet F n w δ` and the points produced by
`genROABPHittingSet n w δ` cast into any field `F`. -/
theorem mem_roabpHittingSet_iff_exists_mem_genROABPHittingSet {F : Type*} [Field F]
    {n w δ : ℕ} {v : Fin n → F} :
    v ∈ roabpHittingSet F n w δ ↔
      ∃ pt ∈ genROABPHittingSet n w δ, pointToVec F n pt = v := by
  have hp : roabpPrime n w δ ≠ 0 := (roabpPrime_prime n w δ).ne_zero
  rw [mem_roabpHittingSet]
  simp only [genROABPHittingSet, computeROABPPrime_eq_roabpPrime, List.mem_flatMap, List.mem_map,
    List.mem_range, mem_levelListsList]
  constructor
  · rintro ⟨a, hlen, ha, τ, hτ, rfl⟩
    exact ⟨genROABPPoint n (roabpPrime n w δ) (n * δ * roabpPrime n w δ + 1) a τ,
      ⟨a, ⟨hlen, ha⟩, τ, hτ, rfl⟩, pointToVec_genROABPPoint hp a τ⟩
  · rintro ⟨pt, ⟨a, ⟨hlen, ha⟩, τ, hτ, rfl⟩, rfl⟩
    exact ⟨a, hlen, ha, τ, hτ, pointToVec_genROABPPoint hp a τ⟩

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
      {f | IsROABP w δ f} := by
  rw [toFinset_map_genROABPHittingSet]
  exact isHittingSet_roabpHittingSet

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
  have hb : ComputableInPolyTime (fun x => roabpPrimeBound (n x) (w x) (δ x)) encIn encUnary := by
    polytime [roabpPrimeBound]
  have hprime : ComputableInPolyTime (fun p : α × ℕ => decide p.2.Prime)
      (encProd encIn encUnary) encBool :=
    ComputableInPolyTime.unary_decide_prime.comp (.snd _ _)
  polytime [computeROABPPrime]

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
      levelListsStepPadded_eq_of_le hN i (by omega), levelListsStepPadded,
      List.take_of_length_le]
    have hlen : ((levelListsStep p)^[i + 1] [[]]).length ≤ N :=
      (length_levelListsList_le_max p (i + 1)).trans ((Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (le_max_left 1 p) hi)).trans hN)
    simpa [Function.iterate_succ_apply'] using hlen

private theorem computableInPolyTime_levelListsPadded :
    ComputableInPolyTime
      (fun q : LevelListsIn => (levelListsStepPadded q.p q.N)^[q.L] [[]])
      encLevelListsIn encNatPointList := by
  have hmap : ComputableInPolyTime (fun u : List (List ℕ) × ℕ => u.1.map (u.2 :: ·))
      (encProd encNatPointList encUnary) encNatPointList :=
    ComputableInPolyTime.mapWith
      (by polytime : ComputableInPolyTime (fun v : ℕ × List ℕ => v.1 :: v.2)
        (encProd encUnary (encList encNat)) (encList encNat))
      (.snd _ _) (.fst _ _)
  have hstep : ComputableInPolyTime
      (fun r : LevelListsIn × List (List ℕ) => levelListsStepPadded r.1.p r.1.N r.2)
      (encProd encLevelListsIn encNatPointList) encNatPointList :=
    ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.cons' (.const [])
        (ComputableInPolyTime.flatMapWith hmap (.snd _ _) (by polytime)))
      (by polytime)
  refine ComputableInPolyTime.iterateWith (encState := encNatPointList)
    (step := fun q acc => levelListsStepPadded q.p q.N acc) (count := LevelListsIn.L)
    .id' (by polytime) (.const [[]]) hstep
    (ComputableInPolyTime.polyBounded
      (f := fun q : LevelListsIn => (q.N + 1) * (2 * (q.L * (2 * q.p + 1)) + 1)) (by polytime))
    fun q i hi => ?_
  obtain ⟨hlen, hmem⟩ := levelListsStepPadded_inv q.p q.N i
  refine length_encList_le_mul (encList encNat) hlen fun a ha => ?_
  obtain ⟨hal, hax⟩ := hmem a ha
  refine length_encList_le_mul encNat (hal.trans hi) fun x hx => ?_
  simpa only [encNat_apply, Nat.size_eq_bits_len] using (Nat.size_le_self x).trans (hax x hx).le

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
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, pow_succ']
    have hpm : powMod p x (i + 1) ≤ max 1 p := by
      unfold powMod
      split_ifs with hp0
      · exact le_max_left 1 p
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le.trans (le_max_right 1 p)
    have hpow : 1 ≤ (B + max 1 p + 1) ^ l.length := Nat.one_le_pow _ _ (by omega)
    nlinarith

@[local fun_prop]
private theorem computableInPolyTime_evalLevelWeight {α : Type} {encIn : α ↪ List Bool}
    {p B i : α → ℕ} {a : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat) (hB : ComputableInPolyTime B encIn encNat)
    (ha : ComputableInPolyTime a encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => evalLevelWeight (p x) (B x) (a x) (i x)) encIn encNat := by
  have hstep : ComputableInPolyTime
      (fun r : (EvalWeightPar × ℕ) × ℕ =>
        r.1.1.B * r.1.2 + powMod r.1.1.p r.2 (r.1.1.i + 1))
      (encProd (encProd encEvalWeightPar encNat) encNat) encNat :=
    ComputableInPolyTime.binary_add' (by polytime)
      (computableInPolyTime_powMod (by polytime) (by polytime) (by polytime))
  refine (ComputableInPolyTime.foldlWith (encA := encNat) (encB := encNat)
    (encL := encList encNat) (encP := encEvalWeightPar)
    (step := fun par acc x => par.B * acc + powMod par.p x (par.i + 1))
    (by polytime : ComputableInPolyTime (fun x => EvalWeightPar.mk (p x) (B x) (i x))
      encIn encEvalWeightPar)
    (by polytime : ComputableInPolyTime (fun x => (a x).reverse) encIn (encList encNat))
    (.const 1) hstep
    (ComputableInPolyTime.polyBounded
      (f := fun x => (a x).length * ((B x).size + (p x).size + 4) + 1) (by polytime))
    fun x j _ => ?_).of_enc_eq fun _ => rfl
  simp only [encNat_apply, Nat.size_eq_bits_len]
  have hbase : (B x + max 1 (p x) + 1).size ≤ (B x).size + (p x).size + 4 := by
    have h1 := Nat.size_le_size (show B x + max 1 (p x) + 1 ≤ B x + (p x + 2) by omega)
    have h2 := Nat.size_add_le (B x) (p x + 2)
    have h3 := Nat.size_add_le (p x) 2
    have h4 : (2 : ℕ).size = 2 := by decide
    omega
  have hlen : ((a x).reverse.take j).length ≤ (a x).length := by simp [List.length_take]
  exact ((Nat.size_le_size (evalLevelWeight_fold_le (p x) (B x) (i x) _)).trans
    (Nat.size_pow_le _ _)).trans (by gcongr)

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

private theorem genROABPHittingSetPadded_eq (q : ℕ × ℕ × ℕ) :
    genROABPHittingSetPadded (q, 2 ^ roabpPadExp q) =
      let (n, w, δ) := q; genROABPHittingSet n w δ := by
  rcases q with ⟨n, w, δ⟩
  dsimp only [genROABPHittingSetPadded, genROABPHittingSet, roabpPadExp]
  set p := computeROABPPrime n w δ
  set B := n * δ * p + 1
  set L := Nat.clog 2 n
  set N := 2 ^ ((L + 1) * ((B + p).size + 1))
  have hp_pos : 0 < p := by
    rw [show p = roabpPrime n w δ from computeROABPPrime_eq_roabpPrime n w δ]
    exact (roabpPrime_prime n w δ).pos
  have hM_le : (B + p) ^ L ≤ N := by
    calc (B + p) ^ L ≤ (2 ^ (B + p).size) ^ L := Nat.pow_le_pow_left (Nat.lt_size_self _).le L
      _ = 2 ^ (L * (B + p).size) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ N := Nat.pow_le_pow_right (by decide) (by gcongr <;> omega)
  have hL_le : (L + 1) * max 1 p ^ L ≤ N := by
    have hmax : max 1 p ≤ 2 ^ (B + p).size :=
      (max_le (by omega) (Nat.le_add_left p B)).trans (Nat.lt_size_self _).le
    have hL2 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    calc (L + 1) * max 1 p ^ L ≤ 2 ^ L * (2 ^ (B + p).size) ^ L := by gcongr
      _ = 2 ^ (L * ((B + p).size + 1)) := by
          rw [← pow_mul, ← pow_add, show L + (B + p).size * L = L * ((B + p).size + 1) by ring]
      _ ≤ N := Nat.pow_le_pow_right (by decide) (by gcongr; omega)
  rw [levelListsStepPadded_eq_of_le hL_le L le_rfl, Nat.min_eq_right hM_le]
  refine congrArg List.flatten (List.map_congr_left fun a ha => List.map_congr_left fun τ _ =>
    List.map_congr_left fun i hi => ?_)
  have he : evalLevelWeight p B a i ≤ N := by
    rw [evalLevelWeight_eq_levelWeight (n := n) hp_pos.ne' a ⟨i, List.mem_range.1 hi⟩]
    exact (levelWeight_le hp_pos (Nat.succ_pos _) a _).trans
      ((Nat.pow_le_pow_right (by omega) (mem_levelListsList.1 ha).1).trans hM_le)
  rw [Nat.min_eq_right he]

private theorem computableInPolyTime_genROABPHittingSetPadded :
    ComputableInPolyTime genROABPHittingSetPadded
      (encProd encROABPParams encUnary) encNatPointList := by
  let enc0 := encProd encROABPParams encUnary
  let p (q : ℕ × ℕ × ℕ) : ℕ := computeROABPPrime q.1 q.2.1 q.2.2
  have hlists0 : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ => (levelListsStepPadded (p q.1) q.2)^[Nat.clog 2 q.1.1] [[]])
      enc0 encNatPointList :=
    computableInPolyTime_levelListsPadded.comp (by polytime : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ => LevelListsIn.mk (p q.1) (Nat.clog 2 q.1.1) q.2)
      enc0 encLevelListsIn)
  have hctx0 : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ =>
        ROABPGenCtx.mk q.1.1 (p q.1) (q.1.1 * q.1.2.2 * p q.1 + 1)
          (q.1.1 * q.1.2.2 *
            min q.2 ((q.1.1 * q.1.2.2 * p q.1 + 1 + p q.1) ^ Nat.clog 2 q.1.1) + 1) q.2)
      enc0 encROABPGenCtx := by
    polytime
  have hlevel : ComputableInPolyTime
      (fun x : ROABPGenCtx × List ℕ =>
        (List.range x.1.T).map fun τ =>
          (List.range x.1.n).map fun i =>
            τ ^ min x.1.N (evalLevelWeight x.1.p x.1.B x.2 i))
      (encProd encROABPGenCtx (encList encNat)) encNatPointList := by
    polytime
  exact (ComputableInPolyTime.flatMapWith hlevel hctx0 hlists0).of_enc_eq fun ⟨⟨_, _, _⟩, _⟩ => rfl

private theorem two_pow_roabpPadExp_le (n w δ : ℕ) :
    2 ^ roabpPadExp (n, w, δ) ≤ (n + w + δ + 2) ^ (19 * (Nat.clog 2 n + 1)) := by
  dsimp only [roabpPadExp]
  set p := computeROABPPrime n w δ
  have hp : p ≤ 2 * roabpPrimeBound n w δ := by
    simpa only [p, computeROABPPrime_eq_roabpPrime, roabpPrimeBound] using roabpPrime_le n w δ
  generalize hQ : n + w + δ + 2 = Q
  have hQ2 : 2 ≤ Q := by omega
  have hpb : roabpPrimeBound n w δ ≤ Q ^ 12 := by
    unfold roabpPrimeBound
    have hw8 : (w ^ 2) ^ 4 ≤ Q ^ 8 := (pow_mul w 2 4).symm ▸ Nat.pow_le_pow_left (by omega) 8
    have h1 : 2 * n * (w ^ 2) ^ 4 * n ≤ Q ^ 11 :=
      (show 2 * n * (w ^ 2) ^ 4 * n ≤ Q * Q * Q ^ 8 * Q by gcongr <;> omega).trans_eq (by ring)
    have h2 : δ + 1 ≤ Q ^ 11 := (by omega : δ + 1 ≤ Q).trans (Nat.le_self_pow (by decide) Q)
    exact ((show 2 * n * (w ^ 2) ^ 4 * n + δ + 1 ≤ 2 * Q ^ 11 by omega).trans
      (Nat.mul_le_mul_right _ hQ2)).trans_eq (by ring)
  have hpQ : p ≤ Q ^ 13 :=
    ((hp.trans (Nat.mul_le_mul_left 2 hpb)).trans (Nat.mul_le_mul_right _ hQ2)).trans_eq (by ring)
  have hndp : n * δ * p ≤ Q ^ 15 :=
    (show n * δ * p ≤ Q * Q * Q ^ 13 by gcongr <;> omega).trans_eq (by ring)
  have hp15 : p ≤ Q ^ 15 := hpQ.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have h115 : 1 ≤ Q ^ 15 := Nat.one_le_pow 15 Q (by omega)
  have h2sz : 2 ^ ((n * δ * p + 1 + p).size + 1) ≤ Q ^ 19 := by
    have hsz := Nat.two_pow_size_le (n * δ * p + 1 + p)
    have h16 : 16 ≤ Q ^ 4 := Nat.pow_le_pow_left hQ2 4
    calc 2 ^ ((n * δ * p + 1 + p).size + 1) = 2 * 2 ^ (n * δ * p + 1 + p).size := pow_succ' 2 _
      _ ≤ 2 * (2 * (n * δ * p + 1 + p) + 1) := by gcongr
      _ ≤ 16 * Q ^ 15 := by omega
      _ ≤ Q ^ 4 * Q ^ 15 := Nat.mul_le_mul_right _ h16
      _ = Q ^ 19 := by ring
  rw [Nat.mul_comm (Nat.clog 2 n + 1), pow_mul]
  exact (Nat.pow_le_pow_left h2sz _).trans_eq (by rw [← pow_mul])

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
  have hgen :=
    hpad.of_enc_eq fun q => congrArg encNatPointList (genROABPHittingSetPadded_eq q).symm
  refine ⟨21 * D, hgen.mono (C₀ + 1) (fun q => ?_) (fun q => ?_)⟩
  all_goals
    rcases q with ⟨n, w, δ⟩
    set Q := n + w + δ + 2
    set L1 := Nat.clog 2 n + 1
    have hQ2 : 2 ≤ Q := by omega
    have h1 : 2 ^ (D * roabpPadExp (n, w, δ)) ≤ Q ^ (19 * D * L1) := by
      rw [Nat.mul_comm D, pow_mul]
      exact (Nat.pow_le_pow_left (two_pow_roabpPadExp_le n w δ) D).trans_eq
        (by rw [← pow_mul, show 19 * L1 * D = 19 * D * L1 by ring])
    have hlen : (encROABPParams (n, w, δ)).length + 1 ≤ Q ^ 2 := by
      have h2Q : (encROABPParams (n, w, δ)).length + 1 ≤ 2 * Q := by enc_len [encROABPParams]
      nlinarith
    have h2 : ((encROABPParams (n, w, δ)).length + 1) ^ D ≤ Q ^ (2 * D * L1) :=
      ((Nat.pow_le_pow_left hlen D).trans_eq (by rw [← pow_mul])).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    calc C₀ * 2 ^ (D * roabpPadExp (n, w, δ)) * ((encROABPParams (n, w, δ)).length + 1) ^ D
        ≤ C₀ * Q ^ (19 * D * L1) * Q ^ (2 * D * L1) := by gcongr
      _ = C₀ * Q ^ (21 * D * L1) := by
          rw [Nat.mul_assoc, ← pow_add, show 19 * D * L1 + 2 * D * L1 = 21 * D * L1 by ring]
      _ ≤ (C₀ + 1) * (Q ^ (21 * D * L1) + 1) := by gcongr <;> omega

/-- On positive parameters `1 ≤ n`, `1 ≤ w`, `1 ≤ δ`, the additive quasipolynomial bound
`(n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1))` is bounded by the multiplicative form
`(n * w * δ + 2) ^ (2 * C * (Nat.clog 2 n + 1))`. -/
theorem additive_quasipoly_le_mul {n w δ C : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (hδ : 1 ≤ δ) :
    (n + w + δ + 2) ^ (C * (Nat.clog 2 n + 1)) ≤
      (n * w * δ + 2) ^ (2 * C * (Nat.clog 2 n + 1)) := by
  have hbase : n + w + δ + 2 ≤ (n * w * δ + 2) ^ 2 := by
    have h1 : n ≤ n * w * δ := (Nat.le_mul_of_pos_right n hw).trans (Nat.le_mul_of_pos_right _ hδ)
    have h2 : w ≤ n * w * δ := (Nat.le_mul_of_pos_left w hn).trans (Nat.le_mul_of_pos_right _ hδ)
    have h3 : δ ≤ n * w * δ := Nat.le_mul_of_pos_left δ (Nat.mul_pos hn hw)
    nlinarith
  exact (Nat.pow_le_pow_left hbase _).trans_eq
    (by rw [← pow_mul, show 2 * (C * (Nat.clog 2 n + 1)) = 2 * C * (Nat.clog 2 n + 1) by ring])

/-! ### Boundary and non-vacuity checks -/

-- Boundary check (`n = 0`): for zero variables, `Nat.clog 2 0 = 0`, `T = 1`, and the generator
-- emits the single empty point `[[]]`.
private example (w δ : ℕ) : genROABPHittingSet 0 w δ = [[]] := by
  dsimp only [genROABPHittingSet, levelListsList, genROABPPoint]
  simp

-- Non-vacuity check (`n = 1, w = 1, δ = 1` over `ℚ`): `genROABPHittingSet 1 1 1` hits the
-- nonzero width-1 degree-1 ROABP polynomial `X 0 - 1` (showing that the generated set contains
-- a point where `X 0 ≠ 1`).
private example :
    ∃ pt ∈ genROABPHittingSet 1 1 1,
      pt.length = 1 ∧
        MvPolynomial.eval (pointToVec ℚ 1 pt)
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) - 1) ≠ 0 := by
  have hroabp : IsROABP (F := ℚ) (n := 1) 1 1 ((MvPolynomial.X 0) - 1) := by
    refine ⟨[0], fun _ _ _ => Polynomial.X - 1, 0, 0, by simp, fun _ _ _ => ?_, ?_⟩
    · rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
    · simp only [roabpProd, List.map_singleton, List.prod_singleton]
      change MvPolynomial.X 0 - 1 = Polynomial.aeval (MvPolynomial.X 0) (Polynomial.X - 1)
      simp
  have hne : ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) - 1) ≠ 0 := by
    intro h
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℚ))) h
    norm_num at h0
  exact exists_mem_genROABPHittingSet_eval_ne_zero hroabp hne

end Cslib.Circuits.Arithmetic
