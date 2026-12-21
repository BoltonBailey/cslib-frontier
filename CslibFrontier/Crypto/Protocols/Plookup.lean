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

private theorem plookupLHS_eq_prod_pairPoly {n d : ℕ} (f : Fin n → F) (t : Fin (d + 2) → F) :
    plookupLHS f t =
      (∏ i : Fin n, plookupPairPoly (f i) (f i)) *
        (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ)) := by
  rw [plookupLHS,
    show (C (1 + X) : F[X][X]) ^ n = ∏ _ : Fin n, (C (1 + X) : F[X][X]) by simp,
    ← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
  simp only [plookupPairPoly, map_add, map_one]
  ring

/-! ### Forward Direction: Merging Witness Entries into the Table -/

/-- Constructive existence of a merged sorted vector `s : Fin (n + d + 2) → F` realizing the
Plookup bivariate polynomial identity whenever every entry of `f` lies in `Set.range t`. -/
theorem exists_plookup_polyIdentity_of_subset {n d : ℕ} {f : Fin n → F} {t : Fin (d + 2) → F}
    (hf : ∀ i : Fin n, f i ∈ Set.range t) :
    ∃ s : Fin (n + d + 2) → F, plookupLHS f t = plookupRHS s := by
  suffices h : ∀ {m : ℕ} (g : Fin m → F), (∀ i, g i ∈ Set.range t) →
      ∃ s : Fin (d + 1 + m + 1) → F, (∀ a, t a ∈ Set.range s) ∧
        (∏ i : Fin m, plookupPairPoly (g i) (g i)) *
          (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ)) =
        ∏ k : Fin (d + 1 + m), plookupPairPoly (s k.castSucc) (s k.succ) by
    obtain ⟨s, _, hs⟩ := h f hf
    refine ⟨fun k => s (k.cast (by omega)), ?_⟩
    rw [plookupLHS_eq_prod_pairPoly, hs, plookupRHS]
    exact Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ => rfl
  intro m
  induction m with
  | zero => exact fun _ _ => ⟨t, fun a => ⟨a, rfl⟩, by simp⟩
  | succ m ih =>
    intro g hg
    obtain ⟨s, hrange, hprod⟩ := ih (fun i => g i.castSucc) (fun i => hg i.castSucc)
    obtain ⟨a, ha⟩ := hg (Fin.last m)
    obtain ⟨r, hr⟩ := hrange a
    refine ⟨s ∘ r.predAbove, fun b => (r.predAbove_surjective.range_comp s).symm ▸ hrange b, ?_⟩
    rw [Fin.prod_univ_castSucc, mul_right_comm, hprod, mul_comm]
    refine Eq.trans ?_ (Fin.prod_univ_succAbove
      (fun k : Fin (d + 1 + m + 1) =>
        plookupPairPoly ((s ∘ r.predAbove) k.castSucc) ((s ∘ r.predAbove) k.succ)) r).symm
    refine congrArg₂ (· * ·) (by simp [hr, ha]) (Finset.prod_congr rfl fun j _ => ?_)
    dsimp only [Function.comp_apply]
    rcases lt_or_ge j.castSucc r with hlt | hle
    · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.predAbove_castSucc_of_le _ _ hlt.le,
        ← Fin.castSucc_succ, Fin.predAbove_castSucc_of_le _ _ hlt]
    · rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.castSucc_succ,
        Fin.predAbove_succ_of_le _ _ hle,
        Fin.predAbove_succ_of_le _ _ (hle.trans j.castSucc_le_succ)]

/-! ### Reverse Direction: Fraction-Field Root Multiset Equality & Chain-Walking -/

section Domain

variable [IsDomain F]

private theorem algebraMap_one_add_X_ne_zero :
    algebraMap F[X] (FractionRing F[X]) (1 + X) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective F[X] _)).mpr
    (by simpa [add_comm] using X_add_C_ne_zero (1 : F))

private noncomputable def plookupPairRoot (a b : F) : FractionRing F[X] :=
  let φ := algebraMap F[X] (FractionRing F[X])
  (-(φ (C a + X * C b))) / φ (1 + X)

private theorem plookupPairRoot_injective :
    Function.Injective (fun p : F × F => plookupPairRoot (F := F) p.1 p.2) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hpoly : C a₁ + X * C b₁ = C a₂ + X * C b₂ :=
    IsFractionRing.injective F[X] _ <| neg_injective <|
      (div_left_inj₀ algebraMap_one_add_X_ne_zero).mp h
  exact Prod.ext
    (by simpa [coeff_C, coeff_X_mul] using congrArg (·.coeff 0) hpoly)
    (by simpa [coeff_C, coeff_X_mul] using congrArg (·.coeff 1) hpoly)

private theorem map_plookupPairPoly_eq (a b : F) :
    (plookupPairPoly a b).map (algebraMap F[X] (FractionRing F[X])) =
      C (algebraMap F[X] (FractionRing F[X]) (1 + X)) * (X - C (plookupPairRoot a b)) := by
  have hcancel : algebraMap F[X] (FractionRing F[X]) (1 + X) * plookupPairRoot a b =
      -(algebraMap F[X] (FractionRing F[X]) (C a + X * C b)) :=
    mul_div_cancel₀ _ algebraMap_one_add_X_ne_zero
  rw [plookupPairPoly]
  conv_rhs => rw [mul_sub, ← C_mul, hcancel]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
    map_neg, map_add, map_mul]
  ring

/-- Exact multiset equality of ordered pairs: if `plookupLHS f t = plookupRHS s` in `F[X][X]`,
then the multiset of diagonal witness pairs `(f i, f i)` plus consecutive table pairs
`(t j, t (j + 1))` equals the multiset of consecutive merged pairs `(s k, s (k + 1))`. -/
theorem plookup_pairMultiset_eq_of_polyIdentity {n d : ℕ} {f : Fin n → F}
    {t : Fin (d + 2) → F} {s : Fin (n + d + 2) → F}
    (h : plookupLHS f t = plookupRHS s) :
    (Finset.univ.val.map fun i : Fin n => (f i, f i)) +
        (Finset.univ.val.map fun j : Fin (d + 1) => (t j.castSucc, t j.succ)) =
      Finset.univ.val.map fun k : Fin (n + d + 1) => (s k.castSucc, s k.succ) := by
  have hmap {m : ℕ} (a b : Fin m → F) :
      (∏ i : Fin m, plookupPairPoly (a i) (b i)).map (algebraMap F[X] (FractionRing F[X])) =
        C (algebraMap F[X] (FractionRing F[X]) (1 + X) ^ m) *
          ((Finset.univ.val.map fun i : Fin m => plookupPairRoot (a i) (b i)).map
            (X - C ·)).prod := by
    rw [Polynomial.map_prod]
    simp only [map_plookupPairPoly_eq, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← map_pow, Multiset.map_map, Function.comp_def]
    rfl
  have hroots := congrArg (fun P => (P.map (algebraMap F[X] (FractionRing F[X]))).roots) h
  rw [plookupLHS_eq_prod_pairPoly, plookupRHS, Polynomial.map_mul,
    hmap f f, hmap (fun j : Fin (d + 1) => t j.castSucc) (fun j => t j.succ),
    hmap (fun k : Fin (n + d + 1) => s k.castSucc) (fun k => s k.succ),
    mul_mul_mul_comm, ← C_mul, ← pow_add, ← Multiset.prod_add, ← Multiset.map_add,
    roots_C_mul _ (pow_ne_zero _ (algebraMap_one_add_X_ne_zero (F := F))),
    roots_C_mul _ (pow_ne_zero _ (algebraMap_one_add_X_ne_zero (F := F))),
    roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at hroots
  exact Multiset.map_injective plookupPairRoot_injective
    (by simpa [Multiset.map_add, Multiset.map_map, Function.comp_def] using hroots)

/-- **Plookup bivariate polynomial equivalence**: over any integral domain `F`, for any witness
`f : Fin n → F` and lookup table `t : Fin (d + 2) → F` of length `≥ 2`, every entry of `f` appears
in `t` if and only if there exists a merged vector `s : Fin (n + d + 2) → F` with
`plookupLHS f t = plookupRHS s`. -/
theorem plookup_polyIdentity_iff {n d : ℕ} (f : Fin n → F) (t : Fin (d + 2) → F) :
    (∀ i : Fin n, f i ∈ Set.range t) ↔
      ∃ s : Fin (n + d + 2) → F, plookupLHS f t = plookupRHS s := by
  refine ⟨exists_plookup_polyIdentity_of_subset, ?_⟩
  rintro ⟨s, hs⟩ i₀
  by_contra hnot
  have hmset := plookup_pairMultiset_eq_of_polyIdentity hs
  have hstep (k : Fin (n + d + 1)) : s k.castSucc = f i₀ ↔ s k.succ = f i₀ := by
    have hmem : (s k.castSucc, s k.succ) ∈
        (Finset.univ.val.map fun i : Fin n => (f i, f i)) +
          (Finset.univ.val.map fun j : Fin (d + 1) => (t j.castSucc, t j.succ)) :=
      hmset ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    simp only [Multiset.mem_add, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨i, h1, h2⟩ | ⟨j, h1, h2⟩
    · rw [← h1, ← h2]
    · exact iff_of_false (fun h => hnot ⟨j.castSucc, h1.trans h⟩)
        (fun h => hnot ⟨j.succ, h2.trans h⟩)
  have hconst : ∀ m : Fin (n + d + 2), s m = f i₀ ↔ s 0 = f i₀ :=
    Fin.induction Iff.rfl fun k ih => (hstep k).symm.trans ih
  obtain ⟨k₀, _, hk₀⟩ := Multiset.mem_map.mp <| hmset ▸ Multiset.mem_add.mpr <|
    Or.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ i₀))
  obtain ⟨k₁, _, hk₁⟩ := Multiset.mem_map.mp <| hmset ▸ Multiset.mem_add.mpr <|
    Or.inr (Multiset.mem_map_of_mem _ (Finset.mem_univ (0 : Fin (d + 1))))
  exact hnot ⟨(0 : Fin (d + 1)).castSucc, (Prod.mk.inj hk₁).1.symm.trans <|
    (hconst k₁.castSucc).mpr ((hconst k₀.castSucc).mp (Prod.mk.inj hk₀).1)⟩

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
  simp [plookupPairPoly]

/-- Evaluating `plookupLHS f t` at `(β, γ)` equals `plookupEvalLHS f t β γ`. -/
theorem eval₂_plookupLHS {n d : ℕ} (f : Fin n → F) (t : Fin (d + 2) → F) (β γ : F) :
    (plookupLHS f t).eval₂ (evalRingHom β) γ = plookupEvalLHS f t β γ := by
  change eval₂RingHom (evalRingHom β) γ (plookupLHS f t) = _
  simp only [plookupLHS, plookupEvalLHS, map_mul, map_pow, map_prod]
  simp [eval₂_plookupPairPoly]

/-- Evaluating `plookupRHS s` at `(β, γ)` equals `plookupEvalRHS s β γ`. -/
theorem eval₂_plookupRHS {n d : ℕ} (s : Fin (n + d + 2) → F) (β γ : F) :
    (plookupRHS s).eval₂ (evalRingHom β) γ = plookupEvalRHS s β γ := by
  change eval₂RingHom (evalRingHom β) γ (plookupRHS s) = _
  simp only [plookupRHS, plookupEvalRHS, map_prod]
  simp [eval₂_plookupPairPoly]

private theorem coeff_natDegree_prod_plookupPairPoly_le {ι : Type*} (S : Finset ι)
    (p : ι → F × F) (k : ℕ) :
    ((∏ i ∈ S, plookupPairPoly (p i).1 (p i).2).coeff k).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, coeff_one, Finset.card_empty]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, coeff_mul]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun x _ => ?_)
    have ha1 : ((plookupPairPoly (p a).1 (p a).2).coeff x.1).natDegree ≤ 1 := by
      have hrew : plookupPairPoly (p a).1 (p a).2 =
          C (1 + X) * X ^ 1 + C (C (p a).1 + X * C (p a).2) := by
        simp only [plookupPairPoly, map_add, map_mul, pow_one]
        ring
      simp only [hrew, coeff_add, coeff_C_mul_X_pow, coeff_C]
      split_ifs <;> nat_degree
    exact natDegree_mul_le.trans ((Nat.add_le_add ha1 (ih x.2)).trans (by omega))

/-- Degree bounds for the Plookup mismatch polynomial `plookupLHS f t - plookupRHS s`: both the
outer (`γ`) degree and every inner (`β`) coefficient degree are at most `n + d + 1`. -/
theorem natDegree_plookupLHS_sub_plookupRHS_le {n d : ℕ}
    (f : Fin n → F) (t : Fin (d + 2) → F) (s : Fin (n + d + 2) → F) :
    (plookupLHS f t - plookupRHS s).natDegree ≤ n + d + 1 ∧
      ∀ k, ((plookupLHS f t - plookupRHS s).coeff k).natDegree ≤ n + d + 1 := by
  refine ⟨by nat_degree [plookupLHS, plookupRHS, plookupPairPoly], fun k => ?_⟩
  let p : Fin n ⊕ Fin (d + 1) → F × F :=
    Sum.elim (fun i => (f i, f i)) (fun j => (t j.castSucc, t j.succ))
  have hlhs : plookupLHS f t = ∏ x : Fin n ⊕ Fin (d + 1), plookupPairPoly (p x).1 (p x).2 := by
    rw [plookupLHS_eq_prod_pairPoly, Fintype.prod_sum_type]
    rfl
  rw [coeff_sub, hlhs, plookupRHS]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · simpa [add_assoc] using coeff_natDegree_prod_plookupPairPoly_le Finset.univ p k
  · simpa using coeff_natDegree_prod_plookupPairPoly_le Finset.univ
      (fun j : Fin (n + d + 1) => (s j.castSucc, s j.succ)) k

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
  obtain ⟨hγ, hβ⟩ := natDegree_plookupLHS_sub_plookupRHS_le f t s
  simpa [two_mul] using PMF.toOuterMeasure_uniformOfFintype_prod_eval₂_eq_zero_le
    (P := plookupLHS f t - plookupRHS s)
    (fun h0 => hbad.elim fun i hi =>
      hi ((plookup_polyIdentity_iff f t).mpr ⟨s, sub_eq_zero.mp h0⟩ i))
    hγ (hβ _) fun p hp => by
      simpa [eval₂_plookupLHS, eval₂_plookupRHS, sub_eq_zero] using hp

end Soundness

end Cslib.Crypto.Protocols.Plookup
