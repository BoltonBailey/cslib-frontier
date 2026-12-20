/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Plookup Universal Lookup Argument: Standalone Bivariate Core

This module is a standalone algebraic and information-theoretic building block formalizing the
bivariate polynomial identity and random-challenge soundness core of the Plookup universal lookup
argument (following the technique of [GabizonWilliamson2020]):

1. **Bivariate polynomial equivalence (`plookup_polyIdentity_iff`)**: over any integral domain `F`,
   for any witness `f : Fin n → F` and lookup table `t : Fin (d + 2) → F` of length at least `2`,
   every entry of `f` lies in `Set.range t` if and only if there exists a merged vector
   `s : Fin (n + d + 2) → F` satisfying `plookupLHS f t = plookupRHS s` in `F[X][X]`.
   * The forward direction (`exists_plookup_polyIdentity_of_subset`, over any `[CommRing F]`) merges
     witness entries into the table blocks in order, matching the multiset of ordered adjacent
     pairs.
   * The reverse direction (`plookup_pairMultiset_eq_of_polyIdentity`, `plookup_polyIdentity_iff`,
     over `[CommRing F] [IsDomain F]`) extracts exact pair-multiset equality from roots in
     `FractionRing F[X]` and walks a boundary step from any witness value to a table transition
     pair.
2. **Bivariate Schwartz–Zippel soundness (`toOuterMeasure_plookupEval_eq_le`)**: over any finite
   integral domain `F`, if any entry `f i ∉ Set.range t`, then for every candidate merged vector
   `s : Fin (n + d + 2) → F` (fixed independently before sampling `(β, γ)`), the evaluation check
   `plookupEvalLHS f t β γ = plookupEvalRHS s β γ` passes on uniform `(β, γ) : F × F` with
   probability at most `2 * (n + d + 1) / |F|`, via
   `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_prod_eval₂_eq_zero_le`.

For the multiplicative-subgroup polynomial IOP layer (grand-product accumulator, four subgroup
identities, completeness, unconditional grand-product soundness, aggregation and quotient-check
soundness), see `CslibFrontier.Crypto.Protocols.Plookup.SubgroupIOP`.

## Scope

This module is a standalone algebraic and information-theoretic building block; no primary-source
section or page locators or `register_result` entry are claimed. Key model boundaries:

* The table length guard `|t| = d + 2 ≥ 2` is mathematically necessary and sharp: for a length-1
  table `t : Fin 1 → F`, there are `0` consecutive table pairs, so the naive length-1 Plookup
  identity holds for any `f = ![a]` and `s = ![a, a]` even when `a ∉ Set.range t` (witnessed in
  `CslibFrontierTests.Crypto.Plookup`).
* `toOuterMeasure_plookupEval_eq_le` is non-adaptive in `(f, t, s)` (they are fixed independently
  before sampling `(β, γ)`).
* Polynomial commitment compilation (e.g. KZG), uniform PPT efficiency, and zero-knowledge blinding
  are out of scope for this module.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.plookupPairPoly`: linear pair factor
  `γ (1 + β) + a + β b` in `F[X][X]`.
* `Cslib.Crypto.Protocols.Plookup.plookupLHS`,
  `Cslib.Crypto.Protocols.Plookup.plookupRHS`: bivariate Plookup polynomials `F(β, γ)` and
  `G(β, γ)` in `F[X][X]`.
* `Cslib.Crypto.Protocols.Plookup.plookupEvalLHS`,
  `Cslib.Crypto.Protocols.Plookup.plookupEvalRHS`: direct field evaluations at challenges `(β, γ)`.

## Main results

* `Cslib.Crypto.Protocols.Plookup.exists_plookup_polyIdentity_of_subset`: constructive existence of
  a merged vector `s` whenever `∀ i, f i ∈ Set.range t`.
* `Cslib.Crypto.Protocols.Plookup.plookup_pairMultiset_eq_of_polyIdentity`: exact ordered-pair
  multiset equality from `plookupLHS f t = plookupRHS s`.
* `Cslib.Crypto.Protocols.Plookup.plookup_polyIdentity_iff`: exact equivalence between
  `∀ i, f i ∈ Set.range t` and `∃ s, plookupLHS f t = plookupRHS s` for tables of length `≥ 2`.
* `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_plookupEval_eq_le`: concrete random-challenge
  soundness bound `2 * (n + d + 1) / |F|` over uniform `(β, γ) : F × F`.

## References

Background references motivating the bivariate Plookup identity and polynomial identity testing
(primary-source text was not inspected for theorem/section locators):

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [J. T. Schwartz, *Fast probabilistic algorithms for verification of polynomial
  identities*][Schwartz1980], J. ACM 27(4), 1980.
* [R. Zippel, *Probabilistic algorithms for sparse polynomials*][Zippel1979], EUROSAM 1979.
-/

public section

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

section BivariateCore

variable {F : Type*} [CommRing F]

/-- Linear pair factor `γ (1 + β) + a + β b` in `F[X][X]`, where the outer indeterminate `X`
represents `γ` and the inner indeterminate represents `β`. -/
@[expose] noncomputable def plookupPairPoly (a b : F) : F[X][X] :=
  X * C (1 + X) + C (C a) + C X * C (C b)

/-- The Plookup left-hand bivariate polynomial `F(β, γ)` for witness `f : Fin n → F` and lookup
table `t : Fin (d + 2) → F` (length `≥ 2`, guaranteeing `d + 1 ≥ 1` consecutive table pairs). -/
noncomputable def plookupLHS {n d : ℕ} (f : Fin n → F) (t : Fin (d + 2) → F) : F[X][X] :=
  (C (1 + X)) ^ n *
    (∏ i : Fin n, (X + C (C (f i)))) *
    (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ))

/-- The Plookup right-hand bivariate polynomial `G(β, γ)` for a candidate merged vector
`s : Fin (n + d + 2) → F` (`n + d + 1` consecutive pairs). -/
noncomputable def plookupRHS {n d : ℕ} (s : Fin (n + d + 2) → F) : F[X][X] :=
  ∏ k : Fin (n + d + 1), plookupPairPoly (s k.castSucc) (s k.succ)

private theorem plookupPairPoly_diag (a : F) :
    C (1 + X) * (X + C (C a)) = plookupPairPoly a a := by
  unfold plookupPairPoly
  simp only [map_add, map_one]
  ring

private theorem plookupLHS_eq_prod_pairPoly {n d : ℕ} (f : Fin n → F) (t : Fin (d + 2) → F) :
    plookupLHS f t =
      (∏ i : Fin n, plookupPairPoly (f i) (f i)) *
        (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ)) := by
  unfold plookupLHS
  congr 1
  have hpow : (C (1 + X) : F[X][X]) ^ n = ∏ _i : Fin n, (C (1 + X) : F[X][X]) := by
    simp
  rw [hpow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => plookupPairPoly_diag (f i)

/-! ### Forward Direction: Merging Witness Entries into the Table -/

private theorem zip_tail_append {α : Type*} (u v : List α) (hu : u ≠ []) (hv : v ≠ []) :
    (u ++ v).zip (u ++ v).tail =
      u.zip u.tail ++ [(u.getLast hu, v.head hv)] ++ v.zip v.tail := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons a u' ih =>
    cases u' with
    | nil =>
      cases v with
      | nil => exact (hv rfl).elim
      | cons b v' => simp
    | cons b u'' => simpa using ih (List.cons_ne_nil _ _)

private theorem zip_tail_replicate_succ {α : Type*} (k : ℕ) (a : α) :
    (List.replicate (k + 1) a).zip (List.replicate (k + 1) a).tail = List.replicate k (a, a) := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ] using ih

private theorem getLast_replicate_succ {α : Type*} (k : ℕ) (a : α) :
    (List.replicate (k + 1) a).getLast (by simp) = a := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ] using ih

private def mergeBlocks {α : Type*} :
    ∀ {m : ℕ}, (Fin (m + 1) → α) → (Fin (m + 1) → ℕ) → List α
  | 0, t, mult => List.replicate (mult 0 + 1) (t 0)
  | m + 1, t, mult =>
    mergeBlocks (fun j : Fin (m + 1) => t j.castSucc) (fun j : Fin (m + 1) => mult j.castSucc) ++
      List.replicate (mult (Fin.last (m + 1)) + 1) (t (Fin.last (m + 1)))

private theorem mergeBlocks_ne_nil {α : Type*} :
    ∀ {m : ℕ} (t : Fin (m + 1) → α) (mult : Fin (m + 1) → ℕ), mergeBlocks t mult ≠ []
  | 0, _, _ => by simp [mergeBlocks]
  | _ + 1, _, _ => by simp [mergeBlocks]

private theorem mergeBlocks_getLast {α : Type*} :
    ∀ {m : ℕ} (t : Fin (m + 1) → α) (mult : Fin (m + 1) → ℕ),
      (mergeBlocks t mult).getLast (mergeBlocks_ne_nil t mult) = t (Fin.last m)
  | 0, t, mult => getLast_replicate_succ (mult 0) (t 0)
  | m + 1, t, mult => by
    simp only [mergeBlocks]
    rw [List.getLast_append_of_ne_nil _ (by simp)]
    exact getLast_replicate_succ (mult (Fin.last (m + 1))) (t (Fin.last (m + 1)))

private theorem mergeBlocks_length {α : Type*} :
    ∀ {m : ℕ} (t : Fin (m + 1) → α) (mult : Fin (m + 1) → ℕ),
      (mergeBlocks t mult).length = (∑ j : Fin (m + 1), mult j) + (m + 1)
  | 0, _, _ => by simp [mergeBlocks]
  | m + 1, t, mult => by
    simp only [mergeBlocks, List.length_append, List.length_replicate,
      mergeBlocks_length, Fin.sum_univ_castSucc]
    omega

private theorem mergeBlocks_zip_tail_multiset {α : Type*} :
    ∀ {m : ℕ} (t : Fin (m + 1) → α) (mult : Fin (m + 1) → ℕ),
      (((mergeBlocks t mult).zip (mergeBlocks t mult).tail : List (α × α)) : Multiset (α × α)) =
        (∑ j : Fin (m + 1), Multiset.replicate (mult j) (t j, t j)) +
          Finset.univ.val.map (fun j : Fin m => (t j.castSucc, t j.succ))
  | 0, _, _ => by
    simp only [mergeBlocks, zip_tail_replicate_succ, Finset.univ_eq_empty,
      Finset.empty_val, Multiset.map_zero, add_zero]
    rw [Fin.sum_univ_one]
    rfl
  | m + 1, t, mult => by
    let t' : Fin (m + 1) → α := fun j => t j.castSucc
    let mult' : Fin (m + 1) → ℕ := fun j => mult j.castSucc
    let tailBlk := List.replicate (mult (Fin.last (m + 1)) + 1) (t (Fin.last (m + 1)))
    have hu : mergeBlocks t' mult' ≠ [] := mergeBlocks_ne_nil t' mult'
    have hv : tailBlk ≠ [] := by simp [tailBlk]
    have hzip := zip_tail_append (mergeBlocks t' mult') tailBlk hu hv
    have hlast : (mergeBlocks t' mult').getLast hu = t (Fin.last m).castSucc :=
      mergeBlocks_getLast t' mult'
    have hhead : tailBlk.head hv = t (Fin.last (m + 1)) := by simp [tailBlk, List.replicate_succ]
    have hrep := zip_tail_replicate_succ (mult (Fin.last (m + 1))) (t (Fin.last (m + 1)))
    have ih := mergeBlocks_zip_tail_multiset t' mult'
    change (((mergeBlocks t' mult' ++ tailBlk).zip (mergeBlocks t' mult' ++ tailBlk).tail :
        List (α × α)) : Multiset (α × α)) = _
    rw [hzip, hlast, hhead, hrep]
    have hcoe :
        (((mergeBlocks t' mult').zip (mergeBlocks t' mult').tail ++
            [(t (Fin.last m).castSucc, t (Fin.last (m + 1)))] ++
            List.replicate (mult (Fin.last (m + 1)))
              (t (Fin.last (m + 1)), t (Fin.last (m + 1))) : List (α × α)) :
          Multiset (α × α)) =
        (((mergeBlocks t' mult').zip (mergeBlocks t' mult').tail : List (α × α)) :
            Multiset (α × α)) +
          {(t (Fin.last m).castSucc, t (Fin.last (m + 1)))} +
          Multiset.replicate (mult (Fin.last (m + 1)))
            (t (Fin.last (m + 1)), t (Fin.last (m + 1))) := by
      rw [← Multiset.coe_add, ← Multiset.coe_add]
      rfl
    rw [hcoe, ih]
    have hsum := Fin.sum_univ_castSucc
      (fun j : Fin (m + 2) => Multiset.replicate (mult j) (t j, t j))
    have htrans : (Finset.univ.val.map fun j : Fin (m + 1) => (t j.castSucc, t j.succ)) =
        (Finset.univ.val.map fun j : Fin m => (t' j.castSucc, t' j.succ)) +
          {(t (Fin.last m).castSucc, t (Fin.last (m + 1)))} := by
      have hu' : (Finset.univ : Finset (Fin (m + 1))) =
          insert (Fin.last m) (Finset.univ.map Fin.castSuccEmb) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb,
          true_and, true_iff]
        exact Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j
      rw [hu', Finset.insert_val_of_notMem (by simp [Fin.castSucc_ne_last]), Multiset.map_cons,
        Finset.map_val, Multiset.map_map, ← Multiset.singleton_add]
      exact (add_comm _ _).trans rfl
    rw [hsum, htrans]
    abel

private theorem list_zip_tail_eq_map_fin {α : Type*} {M : ℕ} (L : List α)
    (hlen : L.length = M + 1) :
    ((L.zip L.tail : List (α × α)) : Multiset (α × α)) =
      Finset.univ.val.map (fun k : Fin M => (L.get (k.castSucc.cast hlen.symm),
        L.get (k.succ.cast hlen.symm))) := by
  have hlen_zip : (L.zip L.tail).length = M := by simp [List.length_zip, hlen]
  have h1 : (L.zip L.tail) = (List.finRange M).map (fun k : Fin M =>
      (L.get (k.castSucc.cast hlen.symm), L.get (k.succ.cast hlen.symm))) := by
    apply List.ext_getElem (by simp [hlen_zip])
    intro i hi₁ _
    have hiM : i < M := by simpa [hlen_zip] using hi₁
    have htail : L.tail[i]'(by simp [hlen]; omega) = L[i + 1]'(by omega) := by
      cases L with
      | nil => simp at hlen
      | cons a l' => simp
    simp [List.getElem_zip, htail]
  rw [h1]
  change ((List.finRange M : Multiset (Fin M)).map _) = _
  rfl

private theorem diag_multiset_eq_sum_replicate {α : Type*} {n m : ℕ}
    (f : Fin n → α) (t : Fin m → α) (idx : Fin n → Fin m) (hidx : ∀ i, t (idx i) = f i) :
    (∑ j : Fin m, Multiset.replicate
        (Finset.univ.filter fun i : Fin n => idx i = j).card (t j, t j)) =
      Finset.univ.val.map (fun i : Fin n => (f i, f i)) := by
  classical
  ext p
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate]
  have hpart : Multiset.count p (Finset.univ.val.map fun i : Fin n => (f i, f i)) =
      (Finset.univ.filter fun i : Fin n => (f i, f i) = p).card := by
    rw [Multiset.count_map]
    simp [Finset.card_def, eq_comm]
  rw [hpart, Finset.card_eq_sum_card_fiberwise (f := idx)
    (s := Finset.univ.filter fun i : Fin n => (f i, f i) = p)
    (t := (Finset.univ : Finset (Fin m))) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hp
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hj => ⟨by rw [← hidx i, hj, hp], hj⟩, fun h => h.2⟩
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hp (by rw [← hj, hidx i, hi])

/-- Constructive existence of a merged sorted vector `s : Fin (n + d + 2) → F` realizing the
Plookup bivariate polynomial identity whenever every entry of `f` lies in `Set.range t`. -/
theorem exists_plookup_polyIdentity_of_subset {n d : ℕ} {f : Fin n → F} {t : Fin (d + 2) → F}
    (hf : ∀ i : Fin n, f i ∈ Set.range t) :
    ∃ s : Fin (n + d + 2) → F, plookupLHS f t = plookupRHS s := by
  classical
  let idx : Fin n → Fin (d + 2) := fun i => Classical.choose (hf i)
  have hidx : ∀ i : Fin n, t (idx i) = f i := fun i => Classical.choose_spec (hf i)
  let mult : Fin (d + 2) → ℕ := fun j => (Finset.univ.filter fun i : Fin n => idx i = j).card
  have hsum_mult : ∑ j : Fin (d + 2), mult j = n := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := idx)
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin (d + 2))))
      (fun _ _ => Finset.mem_univ _)
    simpa [mult] using hcard.symm
  let L : List F := mergeBlocks t mult
  have hlen : L.length = n + d + 2 := by
    have h := mergeBlocks_length t mult
    rw [hsum_mult] at h
    omega
  let s : Fin (n + d + 2) → F := fun k => L.get (k.cast hlen.symm)
  refine ⟨s, ?_⟩
  have hmset :
      (Finset.univ.val.map fun i : Fin n => (f i, f i)) +
        (Finset.univ.val.map fun j : Fin (d + 1) => (t j.castSucc, t j.succ)) =
      Finset.univ.val.map fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ) := by
    have hz1 := mergeBlocks_zip_tail_multiset t mult
    have hz2 := list_zip_tail_eq_map_fin L (M := n + d + 1) (by omega)
    rw [diag_multiset_eq_sum_replicate f t idx hidx] at hz1
    exact hz1.symm.trans hz2
  rw [plookupLHS_eq_prod_pairPoly, plookupRHS]
  have hlhs :
      (∏ i : Fin n, plookupPairPoly (f i) (f i)) *
        (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ)) =
      (((Finset.univ.val.map fun i : Fin n => (f i, f i)) +
        (Finset.univ.val.map fun j : Fin (d + 1) => (t j.castSucc, t j.succ))).map
        fun p : F × F => plookupPairPoly p.1 p.2).prod := by
    simp [Finset.prod_eq_multiset_prod, Function.comp_def]
  have hrhs :
      (∏ k : Fin (n + d + 1), plookupPairPoly (s k.castSucc) (s k.succ)) =
      ((Finset.univ.val.map fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ)).map
        fun p : F × F => plookupPairPoly p.1 p.2).prod := by
    simp [Finset.prod_eq_multiset_prod, Function.comp_def]
  rw [hlhs, hrhs, hmset]

/-! ### Reverse Direction: Fraction-Field Root Multiset Equality & Chain-Walking -/

section Domain

variable [IsDomain F]

private theorem one_add_X_ne_zero : (1 + X : F[X]) ≠ 0 := fun h => by
  have h0 := congrArg (eval (0 : F)) h
  simp at h0

private theorem algebraMap_one_add_X_ne_zero :
    algebraMap F[X] (FractionRing F[X]) (1 + X) ≠ 0 := fun hu0 =>
  one_add_X_ne_zero (IsFractionRing.injective F[X] _ (hu0.trans (map_zero _).symm))

private noncomputable def plookupPairRoot (a b : F) : FractionRing F[X] :=
  let φ := algebraMap F[X] (FractionRing F[X])
  (-(φ (C a + X * C b))) / φ (1 + X)

private theorem plookupPairRoot_injective :
    Function.Injective (fun p : F × F => plookupPairRoot (F := F) p.1 p.2) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  dsimp only [plookupPairRoot] at h
  set φ := algebraMap F[X] (FractionRing F[X])
  have hu : φ (1 + X) ≠ 0 := algebraMap_one_add_X_ne_zero
  have hneg : -(φ (C a₁ + X * C b₁)) = -(φ (C a₂ + X * C b₂)) := by
    have hm := congrArg (· * φ (1 + X)) h
    rw [div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu] at hm
    exact hm
  have hpoly : C a₁ + X * C b₁ = C a₂ + X * C b₂ :=
    IsFractionRing.injective F[X] _ (neg_injective hneg)
  exact Prod.ext
    (by simpa [coeff_C, coeff_X_mul] using congrArg (fun p : F[X] => p.coeff 0) hpoly)
    (by simpa [coeff_C, coeff_X_mul] using congrArg (fun p : F[X] => p.coeff 1) hpoly)

private theorem map_plookupPairPoly_eq (a b : F) :
    (plookupPairPoly a b).map (algebraMap F[X] (FractionRing F[X])) =
      C (algebraMap F[X] (FractionRing F[X]) (1 + X)) * (X - C (plookupPairRoot a b)) := by
  set φ := algebraMap F[X] (FractionRing F[X])
  unfold plookupPairPoly plookupPairRoot
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
  have hcancel : φ (1 + X) * (-(φ (C a + X * C b)) / φ (1 + X)) = -(φ (C a + X * C b)) :=
    mul_div_cancel₀ _ algebraMap_one_add_X_ne_zero
  rw [mul_sub, mul_comm (C (φ (1 + X))) X]
  change _ = X * C (φ (1 + X)) - C (φ (1 + X)) * C (-(φ (C a + X * C b)) / φ (1 + X))
  conv_rhs => rw [← C_mul, hcancel]
  simp only [map_neg, map_add, map_mul]
  ring

private theorem map_plookupPairPoly_ne_zero (a b : F) :
    (plookupPairPoly a b).map (algebraMap F[X] (FractionRing F[X])) ≠ 0 := by
  rw [map_plookupPairPoly_eq]
  exact mul_ne_zero (C_ne_zero.mpr algebraMap_one_add_X_ne_zero) (X_sub_C_ne_zero _)

private theorem roots_map_prod_plookupPairPoly {ι : Type*} (S : Finset ι) (p : ι → F × F) :
    ((∏ i ∈ S, plookupPairPoly (p i).1 (p i).2).map
        (algebraMap F[X] (FractionRing F[X]))).roots =
      S.val.map (fun i => plookupPairRoot (p i).1 (p i).2) := by
  classical
  set φ := algebraMap F[X] (FractionRing F[X])
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.map_mul]
    have hs_ne : (∏ i ∈ s, plookupPairPoly (p i).1 (p i).2).map φ ≠ 0 := by
      rw [Polynomial.map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => map_plookupPairPoly_ne_zero _ _
    rw [roots_mul (mul_ne_zero (map_plookupPairPoly_ne_zero _ _) hs_ne), ih,
      map_plookupPairPoly_eq,
      roots_mul (mul_ne_zero (C_ne_zero.mpr (algebraMap_one_add_X_ne_zero (F := F)))
        (X_sub_C_ne_zero _)),
      roots_C, zero_add, roots_X_sub_C, Finset.insert_val_of_notMem ha,
      Multiset.map_cons, Multiset.singleton_add]

/-- Exact multiset equality of ordered pairs: if `plookupLHS f t = plookupRHS s` in `F[X][X]`,
then the multiset of diagonal witness pairs `(f i, f i)` plus consecutive table pairs
`(t j, t (j + 1))` equals the multiset of consecutive merged pairs `(s k, s (k + 1))`. -/
theorem plookup_pairMultiset_eq_of_polyIdentity {n d : ℕ} {f : Fin n → F}
    {t : Fin (d + 2) → F} {s : Fin (n + d + 2) → F}
    (h : plookupLHS f t = plookupRHS s) :
    (Finset.univ.val.map fun i : Fin n => (f i, f i)) +
        (Finset.univ.val.map fun j : Fin (d + 1) => (t j.castSucc, t j.succ)) =
      Finset.univ.val.map fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ) := by
  classical
  set φ := algebraMap F[X] (FractionRing F[X])
  have hroots := congrArg (fun P => (P.map φ).roots) h
  rw [plookupLHS_eq_prod_pairPoly, plookupRHS, Polynomial.map_mul] at hroots
  have hne₁ : (∏ i : Fin n, plookupPairPoly (f i) (f i)).map φ ≠ 0 := by
    rw [Polynomial.map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => map_plookupPairPoly_ne_zero _ _
  have hne₂ : (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ)).map φ ≠ 0 := by
    rw [Polynomial.map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => map_plookupPairPoly_ne_zero _ _
  rw [roots_mul (mul_ne_zero hne₁ hne₂),
    roots_map_prod_plookupPairPoly Finset.univ (fun i : Fin n => (f i, f i)),
    roots_map_prod_plookupPairPoly Finset.univ
      (fun j : Fin (d + 1) => (t j.castSucc, t j.succ)),
    roots_map_prod_plookupPairPoly Finset.univ
      (fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ))] at hroots
  have hmap :
      (((Finset.univ.val.map fun i : Fin n => (f i, f i)) +
        (Finset.univ.val.map fun j : Fin (d + 1) => (t j.castSucc, t j.succ))).map
        fun p : F × F => plookupPairRoot p.1 p.2) =
      ((Finset.univ.val.map fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ)).map
        fun p : F × F => plookupPairRoot p.1 p.2) := by
    simpa [Multiset.map_add, Multiset.map_map, Function.comp_def] using hroots
  exact Multiset.map_injective plookupPairRoot_injective hmap

private theorem exists_boundary_step_of_eq_and_ne {α : Type*} {M : ℕ} (s : Fin (M + 1) → α)
    {x : α} {m₀ m₁ : Fin (M + 1)} (h₀ : s m₀ = x) (h₁ : s m₁ ≠ x) :
    ∃ k : Fin M, (s k.castSucc = x ∧ s k.succ ≠ x) ∨ (s k.castSucc ≠ x ∧ s k.succ = x) := by
  by_contra h
  push Not at h
  have hconst : ∀ j : ℕ, (hj : j < M + 1) → (s ⟨j, hj⟩ = x ↔ s 0 = x) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hstep := h ⟨j, by omega⟩
      exact ⟨fun hx => (ih (by omega)).mp (by by_contra hne; exact hstep.2 hne hx),
        fun hx => hstep.1 ((ih (by omega)).mpr hx)⟩
  exact h₁ ((hconst m₁.val m₁.isLt).mpr ((hconst m₀.val m₀.isLt).mp h₀))

/-- **Plookup bivariate polynomial equivalence**: over any integral domain `F`, for any witness
`f : Fin n → F` and lookup table `t : Fin (d + 2) → F` of length `≥ 2`, every entry of `f` appears
in `t` if and only if there exists a merged vector `s : Fin (n + d + 2) → F` with
`plookupLHS f t = plookupRHS s`. -/
theorem plookup_polyIdentity_iff {n d : ℕ} (f : Fin n → F) (t : Fin (d + 2) → F) :
    (∀ i : Fin n, f i ∈ Set.range t) ↔
      ∃ s : Fin (n + d + 2) → F, plookupLHS f t = plookupRHS s := by
  refine ⟨exists_plookup_polyIdentity_of_subset, ?_⟩
  rintro ⟨s, hs⟩ i₀
  have hmset := plookup_pairMultiset_eq_of_polyIdentity hs
  have hmem_f : (f i₀, f i₀) ∈
      Finset.univ.val.map (fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ)) := by
    rw [← hmset, Multiset.mem_add]
    exact Or.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ i₀))
  obtain ⟨k₀, _, hk₀⟩ := Multiset.mem_map.mp hmem_f
  have hsk₀ : s k₀.castSucc = f i₀ := congrArg Prod.fst hk₀
  by_cases hall : ∀ m : Fin (n + d + 2), s m = f i₀
  · have hmem_t : (t (0 : Fin (d + 1)).castSucc, t (0 : Fin (d + 1)).succ) ∈
        Finset.univ.val.map (fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ)) := by
      rw [← hmset, Multiset.mem_add]
      exact Or.inr (Multiset.mem_map_of_mem _ (Finset.mem_univ (0 : Fin (d + 1))))
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hmem_t
    exact ⟨(0 : Fin (d + 1)).castSucc, (congrArg Prod.fst hk).symm.trans (hall k.castSucc)⟩
  · push Not at hall
    obtain ⟨m₁, hm₁⟩ := hall
    obtain ⟨k, hk⟩ := exists_boundary_step_of_eq_and_ne s hsk₀ hm₁
    have hstep_ne : s k.castSucc ≠ s k.succ := by
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fun h => h2 (h.symm.trans h1)
      · exact fun h => h1 (h.trans h2)
    have hmem_s : (s k.castSucc, s k.succ) ∈
        (Finset.univ.val.map fun i : Fin n => (f i, f i)) +
          (Finset.univ.val.map fun j : Fin (d + 1) => (t j.castSucc, t j.succ)) := by
      rw [hmset]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    rcases Multiset.mem_add.mp hmem_s with hdiag | htable
    · obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hdiag
      exact (hstep_ne ((congrArg Prod.fst hi).symm.trans (congrArg Prod.snd hi))).elim
    · obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp htable
      rcases hk with ⟨hleft, _⟩ | ⟨_, hright⟩
      · exact ⟨j.castSucc, (congrArg Prod.fst hj).trans hleft⟩
      · exact ⟨j.succ, (congrArg Prod.snd hj).trans hright⟩

end Domain

end BivariateCore

section Soundness

variable {F : Type*} [CommRing F]

/-- Direct evaluation of `plookupLHS f t` at challenges `(β, γ) : F × F`. -/
@[expose] def plookupEvalLHS {n d : ℕ} (f : Fin n → F) (t : Fin (d + 2) → F) (β γ : F) : F :=
  (1 + β) ^ n * (∏ i : Fin n, (γ + f i)) *
    (∏ j : Fin (d + 1), (γ * (1 + β) + t j.castSucc + β * t j.succ))

/-- Direct evaluation of `plookupRHS s` at challenges `(β, γ) : F × F`. -/
@[expose] def plookupEvalRHS {n d : ℕ} (s : Fin (n + d + 2) → F) (β γ : F) : F :=
  ∏ k : Fin (n + d + 1), (γ * (1 + β) + s k.castSucc + β * s k.succ)

/-- Evaluating `plookupPairPoly a b` at `(β, γ)` yields `γ (1 + β) + a + β b`. -/
theorem eval₂_plookupPairPoly (a b β γ : F) :
    (plookupPairPoly a b).eval₂ (evalRingHom β) γ = γ * (1 + β) + a + β * b := by
  unfold plookupPairPoly
  simp

/-- Evaluating `plookupLHS f t` at `(β, γ)` equals `plookupEvalLHS f t β γ`. -/
theorem eval₂_plookupLHS {n d : ℕ} (f : Fin n → F) (t : Fin (d + 2) → F) (β γ : F) :
    (plookupLHS f t).eval₂ (evalRingHom β) γ = plookupEvalLHS f t β γ := by
  unfold plookupLHS plookupEvalLHS
  change (eval₂RingHom (evalRingHom β) γ) _ = _
  simp only [map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · simp
    · exact Finset.prod_congr rfl fun _ _ => by simp
  · exact Finset.prod_congr rfl fun _ _ => eval₂_plookupPairPoly _ _ β γ

/-- Evaluating `plookupRHS s` at `(β, γ)` equals `plookupEvalRHS s β γ`. -/
theorem eval₂_plookupRHS {n d : ℕ} (s : Fin (n + d + 2) → F) (β γ : F) :
    (plookupRHS s).eval₂ (evalRingHom β) γ = plookupEvalRHS s β γ := by
  unfold plookupRHS plookupEvalRHS
  change (eval₂RingHom (evalRingHom β) γ) _ = _
  simp only [map_prod]
  exact Finset.prod_congr rfl fun _ _ => eval₂_plookupPairPoly _ _ β γ

private theorem natDegree_plookupPairPoly_le (a b : F) :
    (plookupPairPoly a b).natDegree ≤ 1 := by
  unfold plookupPairPoly
  nat_degree

private theorem coeff_natDegree_plookupPairPoly_le (a b : F) (k : ℕ) :
    ((plookupPairPoly a b).coeff k).natDegree ≤ 1 := by
  unfold plookupPairPoly
  cases k with
  | zero =>
    simp only [coeff_add, coeff_X_mul_zero, zero_add, coeff_C_zero, ← C_mul]
    nat_degree
  | succ k =>
    simp only [coeff_add, coeff_X_mul, ← C_mul, coeff_C_succ, add_zero, coeff_C]
    split_ifs
    · nat_degree
    · simp

private theorem coeff_natDegree_mul_le {P Q : F[X][X]} {a b : ℕ}
    (hP : ∀ k, (P.coeff k).natDegree ≤ a) (hQ : ∀ k, (Q.coeff k).natDegree ≤ b) (k : ℕ) :
    ((P * Q).coeff k).natDegree ≤ a + b := by
  rw [coeff_mul]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun x _ => ?_)
  exact natDegree_mul_le.trans (Nat.add_le_add (hP x.1) (hQ x.2))

private theorem degree_prod_plookupPairPoly_le {ι : Type*} (S : Finset ι) (p : ι → F × F) :
    (∏ i ∈ S, plookupPairPoly (p i).1 (p i).2).natDegree ≤ S.card ∧
      ∀ k, ((∏ i ∈ S, plookupPairPoly (p i).1 (p i).2).coeff k).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun k => ?_⟩
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨natDegree_mul_le.trans (by
        have := natDegree_plookupPairPoly_le (p a).1 (p a).2
        have := ih.1
        omega),
      fun k => ?_⟩
    have h := coeff_natDegree_mul_le
      (coeff_natDegree_plookupPairPoly_le (p a).1 (p a).2) ih.2 k
    omega

/-- Degree bounds for the Plookup mismatch polynomial `plookupLHS f t - plookupRHS s`: both the
outer (`γ`) degree and every inner (`β`) coefficient degree are at most `n + d + 1`. -/
theorem natDegree_plookupLHS_sub_plookupRHS_le {n d : ℕ}
    (f : Fin n → F) (t : Fin (d + 2) → F) (s : Fin (n + d + 2) → F) :
    (plookupLHS f t - plookupRHS s).natDegree ≤ n + d + 1 ∧
      ∀ k, ((plookupLHS f t - plookupRHS s).coeff k).natDegree ≤ n + d + 1 := by
  have hdegF := degree_prod_plookupPairPoly_le Finset.univ (fun i : Fin n => (f i, f i))
  have hdegT := degree_prod_plookupPairPoly_le Finset.univ
    (fun j : Fin (d + 1) => (t j.castSucc, t j.succ))
  have hdegS := degree_prod_plookupPairPoly_le Finset.univ
    (fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ))
  simp only [Finset.card_univ, Fintype.card_fin] at hdegF hdegT hdegS
  refine ⟨?_, fun k => ?_⟩
  · rw [plookupLHS_eq_prod_pairPoly, plookupRHS]
    have := hdegF.1
    have := hdegT.1
    have := hdegS.1
    nat_degree
  · rw [coeff_sub]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (hdegS.2 k))
    rw [plookupLHS_eq_prod_pairPoly]
    exact (coeff_natDegree_mul_le hdegF.2 hdegT.2 k).trans (by omega)

/-- **Plookup bivariate Schwartz–Zippel soundness**: if any witness entry `f i` fails to lie in
`Set.range t` (for any table `t : Fin (d + 2) → F` of length `≥ 2`), then for every candidate merged
vector `s : Fin (n + d + 2) → F` fixed independently of `(β, γ)`, the Plookup evaluation check
passes on uniform `(β, γ) : F × F` with probability at most `2 * (n + d + 1) / |F|`. -/
theorem toOuterMeasure_plookupEval_eq_le [IsDomain F] [Fintype F] {n d : ℕ}
    {f : Fin n → F} {t : Fin (d + 2) → F} (hbad : ∃ i : Fin n, f i ∉ Set.range t)
    (s : Fin (n + d + 2) → F) :
    (PMF.uniformOfFintype (F × F)).toOuterMeasure
        {p : F × F | plookupEvalLHS f t p.1 p.2 = plookupEvalRHS s p.1 p.2} ≤
      ((2 * (n + d + 1) : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have hne : plookupLHS f t - plookupRHS s ≠ 0 := fun h0 => by
    obtain ⟨i, hi⟩ := hbad
    exact hi ((plookup_polyIdentity_iff f t).mpr ⟨s, sub_eq_zero.mp h0⟩ i)
  obtain ⟨hγ, hβ⟩ := natDegree_plookupLHS_sub_plookupRHS_le f t s
  have hbound := PMF.toOuterMeasure_uniformOfFintype_prod_eval₂_eq_zero_le
    (P := plookupLHS f t - plookupRHS s) hne hγ (hβ _)
    (S := {p : F × F | plookupEvalLHS f t p.1 p.2 = plookupEvalRHS s p.1 p.2})
    fun p hp => by
      simp only [Set.mem_ofPred_eq] at hp
      rw [eval₂_sub, eval₂_plookupLHS, eval₂_plookupRHS, sub_eq_zero]
      exact hp
  simpa [two_mul] using hbound

end Soundness

end Cslib.Crypto.Protocols.Plookup
