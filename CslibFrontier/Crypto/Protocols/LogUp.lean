/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Tactic.NatDegree

/-!
# Grand-Product Multiset Check and LogUp Lookup Argument: Standalone Univariate Core

This module is a standalone univariate algebraic and information-theoretic building block for two
polynomial IOP / SNARK primitives:

1. **Grand-product multiset check** (`grandProdPoly`), following the univariate multiset-product
   technique of Bayer and Groth (EUROCRYPT 2012): encoding a list `a` as `∏ x ∈ a, (X + C x)`
   characterizes **multiset equality** (`Multiset.ofList a = Multiset.ofList b`, equivalently
   `a.Perm b`, checking existence of *some* permutation rather than PLONK's two-challenge `(β, γ)`
   prescribed wiring-permutation check). Evaluation at a uniformly random challenge `γ` over a
   finite integral domain rejects distinct multisets except with probability at most
   `max a.length b.length / |F|` (`toOuterMeasure_grandProd_eval_eq_le`).

2. **LogUp logarithmic-derivative lookup argument**, following Ulrich Haböck (*Multivariate lookups
   based on logarithmic derivatives*, IACR ePrint 2022/1530): for a witness list `f`, a
   duplicate-free table `t`, and `ℕ`-valued multiplicities `m : Fin t.length → ℕ`, the lookup
   relation (`∀ x ∈ f, x ∈ t` and `∀ j, m j = f.count t[j]`) reduces to
   `∑ x ∈ f, (X + C x)⁻¹ = ∑ j, m j * (X + C t[j])⁻¹` in `RatFunc F` (`logUp_complete_ratFunc`,
   `logUp_complete_eval`). Over any field `F` of characteristic `p` (`CharP F p`), clearing
   denominators yields soundness in `RatFunc F` once `f.length < p` and `∀ j, m j < p` prevent
   characteristic-`p` wraparound (`logUp_sound_of_charP`, specialized to `ZMod q` in
   `logUp_sound_zmod`). Over a finite field `F`, a uniformly random pole-avoiding challenge `β : F`
   falsely accepts with probability at most `((f.toFinset ∪ t.toFinset).card - 1) / |F|` whenever
   some residue `logUpCoeff f t m a₀` is nonzero
   (`toOuterMeasure_logUp_eval_eq_le_of_coeff_ne_zero`) or an invalid witness fails under
   `CharP F p` (`toOuterMeasure_logUp_eval_eq_le_of_charP`, specialized to `ZMod q` in
   `toOuterMeasure_logUp_eval_eq_le`).

## Scope

This module is a standalone univariate algebraic and information-theoretic building block; no
primary-source section or page locators or `register_result` entry are claimed. Key model
boundaries:

* `grandProdPoly` formalizes multiset equality (`a.Perm b`, existence of *some* permutation as in
  Bayer–Groth), not PLONK's two-challenge `(β, γ)` prescribed wiring-permutation check; when
  `a.length = b.length = n`, monic leading terms cancel to give degree `≤ n - 1`, whereas
  `toOuterMeasure_grandProd_eval_eq_le` states the general `max a.length b.length / |F|` bound.
* `logUpTableRat` and `logUpTableEval` take `ℕ`-typed multiplicities `m : Fin t.length → ℕ`: over
  `ZMod q`, `m j < q` covers all field elements, whereas over general extension fields `F`,
  `logUp_sound_ratFunc` and `logUp_sound_of_charP` restrict multiplicities to prime-subfield images
  `(m j : F)`; moreover, `toOuterMeasure_logUp_eval_eq_le_of_charP` and
  `toOuterMeasure_logUp_eval_eq_le` require `t.Nodup` and `∀ j, m j < p` even in the out-of-table
  branch `∃ x ∈ f, x ∉ t`, while `toOuterMeasure_logUp_eval_eq_le_of_coeff_ne_zero` drops `t.Nodup`
  and `CharP` in favor of an explicit nonzero residue `logUpCoeff f t m a₀ ≠ 0`.
* `logUp_complete_eval` and `logUp_complete_eval_map` hold at poles `β = -x` only via Lean's
  `0⁻¹ = 0` convention, whereas `toOuterMeasure_logUp_eval_eq_le`,
  `toOuterMeasure_logUp_eval_eq_le_of_charP`, and
  `toOuterMeasure_logUp_eval_eq_le_of_coeff_ne_zero` explicitly exclude poles
  `(∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0)` (since `0⁻¹ = 0` lets invalid witnesses agree at
  poles) and assume `(f, t, m)` are fixed independently before `β` is sampled.
* Polynomial commitment schemes, IOP compilation, sumcheck over the boolean hypercube
  (cf. `Cslib.Interactive.Sumcheck`), and zero-knowledge blinding are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.LogUp.grandProdPoly`: the grand-product polynomial `∏ x ∈ a, (X + C x)`.
* `Cslib.Crypto.Protocols.LogUp.logUpWitnessRat`,
  `Cslib.Crypto.Protocols.LogUp.logUpTableRat`: the witness and multiplicity-weighted table sums
  in `RatFunc F`.
* `Cslib.Crypto.Protocols.LogUp.logUpWitnessEval`,
  `Cslib.Crypto.Protocols.LogUp.logUpTableEval`: the corresponding field evaluations at a random
  challenge `β : F`.
* `Cslib.Crypto.Protocols.LogUp.logUpCoeff`: the rational-function residue
  `(f.count a : F) - ∑ j, if t[j] = a then (m j : F) else 0` at pole `-a`.

## Main results

* `Cslib.Crypto.Protocols.LogUp.grandProdPoly_eval`: evaluation equation
  `(grandProdPoly a).eval γ = (a.map (fun x => γ + x)).prod`.
* `Cslib.Crypto.Protocols.LogUp.grandProdPoly_eq_iff`: exact characterization of multiset
  equality via `grandProdPoly`.
* `Cslib.Crypto.Protocols.LogUp.toOuterMeasure_grandProd_eval_eq_le`: Schwartz–Zippel soundness
  bound `max a.length b.length / |F|` for the grand-product check.
* `Cslib.Crypto.Protocols.LogUp.logUp_complete_ratFunc`,
  `Cslib.Crypto.Protocols.LogUp.logUp_complete_eval`,
  `Cslib.Crypto.Protocols.LogUp.logUp_complete_eval_map`,
  `Cslib.Crypto.Protocols.LogUp.logUp_eval_eq_of_ratFunc_eq`: completeness in `RatFunc F` and at
  any challenge `β : F` (including under arbitrary projections `fp : α → F`), plus unconditional
  `RatFunc`-to-evaluation agreement.
* `Cslib.Crypto.Protocols.LogUp.logUp_sound_ratFunc`,
  `Cslib.Crypto.Protocols.LogUp.logUp_sound_of_charP`,
  `Cslib.Crypto.Protocols.LogUp.logUp_sound_zmod`: rational-function soundness and full membership
  plus multiplicity recovery over arbitrary `CharP F p` fields and `ZMod q` under `f.length < p`
  and `∀ j, m j < p`.
* `Cslib.Crypto.Protocols.LogUp.toOuterMeasure_logUp_eval_eq_le_of_coeff_ne_zero`,
  `Cslib.Crypto.Protocols.LogUp.toOuterMeasure_logUp_eval_eq_le_of_charP`,
  `Cslib.Crypto.Protocols.LogUp.toOuterMeasure_logUp_eval_eq_le`: concrete challenge-soundness
  bounds `((f.toFinset ∪ t.toFinset).card - 1) / |F|` over finite fields and `ZMod q`.
-/

public section

namespace Cslib.Crypto.Protocols.LogUp

open Polynomial Probability
open scoped BigOperators ENNReal

section GrandProduct

variable {F : Type*}

/-- The grand-product polynomial `∏ x ∈ a, (X + C x)` encoding the multiset of entries of `a`. -/
@[expose]
noncomputable def grandProdPoly [CommRing F] (a : List F) : F[X] :=
  (a.map (fun x => X + C x)).prod

/-- Evaluating `grandProdPoly a` at `γ` computes the shifted grand product `∏ x ∈ a, (γ + x)`. -/
theorem grandProdPoly_eval [CommRing F] (a : List F) (γ : F) :
    (grandProdPoly a).eval γ = (a.map (fun x => γ + x)).prod := by
  rw [grandProdPoly, eval_list_prod]
  simp [List.map_map, Function.comp_def]

private theorem grandProdPoly_eq_multiset_prod [CommRing F] (a : List F) :
    grandProdPoly a = (((Multiset.ofList a).map Neg.neg).map fun c => X - C c).prod := by
  rw [grandProdPoly, Multiset.map_coe, Multiset.map_coe, Multiset.prod_coe, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => by simp [sub_eq_add_neg]

private theorem grandProdPoly_natDegree [CommRing F] [Nontrivial F] (a : List F) :
    (grandProdPoly a).natDegree = a.length := by
  rw [grandProdPoly_eq_multiset_prod, natDegree_multiset_prod_X_sub_C_eq_card,
    Multiset.card_map, Multiset.coe_card]

/-- Two lists define the same grand-product polynomial over an integral domain if and only if they
have the same multiset of entries. -/
theorem grandProdPoly_eq_iff [CommRing F] [IsDomain F] (a b : List F) :
    grandProdPoly a = grandProdPoly b ↔ Multiset.ofList a = Multiset.ofList b := by
  constructor
  · intro h
    have hroots := congrArg roots h
    rw [grandProdPoly_eq_multiset_prod, grandProdPoly_eq_multiset_prod,
      roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at hroots
    exact Multiset.map_injective neg_injective hroots
  · intro h
    exact ((Multiset.coe_eq_coe.mp h).map (fun x => X + C x)).prod_eq

/-- **Grand-product soundness:** for distinct multisets `a` and `b` over a finite integral domain
`F`, a uniformly random challenge `γ : F` equates their shifted grand products with probability
at most `max a.length b.length / |F|`. -/
theorem toOuterMeasure_grandProd_eval_eq_le [CommRing F] [IsDomain F] [Fintype F]
    {a b : List F} (hne : Multiset.ofList a ≠ Multiset.ofList b) :
    (PMF.uniformOfFintype F).toOuterMeasure
      {γ | (a.map (fun x => γ + x)).prod = (b.map (fun x => γ + x)).prod} ≤
      ((max a.length b.length : ℕ) : ℝ≥0∞) / Fintype.card F := by
  exact PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq (R := F)
    (p := grandProdPoly a) (q := grandProdPoly b) (d := max a.length b.length)
    ((grandProdPoly_eq_iff a b).not.mpr hne)
    (by rw [grandProdPoly_natDegree]; exact le_max_left _ _)
    (by rw [grandProdPoly_natDegree]; exact le_max_right _ _)
    (S := {γ | (a.map (fun x => γ + x)).prod = (b.map (fun x => γ + x)).prod})
    (fun γ hγ => by
      rw [grandProdPoly_eval, grandProdPoly_eval]
      exact hγ)

end GrandProduct

section LogUp

/-- The witness logarithmic-derivative sum `∑ x ∈ f, (X + C x)⁻¹` in `RatFunc F`. -/
@[expose]
noncomputable def logUpWitnessRat {F : Type*} [Field F] (f : List F) : RatFunc F :=
  (f.map (fun x => (RatFunc.X + RatFunc.C x)⁻¹)).sum

/-- The multiplicity-weighted table logarithmic-derivative sum `∑ j, m j * (X + C t[j])⁻¹` in
`RatFunc F`. -/
@[expose]
noncomputable def logUpTableRat {F : Type*} [Field F] (t : List F) (m : Fin t.length → ℕ) :
    RatFunc F :=
  ∑ j : Fin t.length, ((m j : ℕ) : RatFunc F) * (RatFunc.X + RatFunc.C t[j])⁻¹

/-- Evaluating the witness logarithmic-derivative sum at challenge `β : F`. -/
@[expose]
def logUpWitnessEval {F : Type*} [Field F] (f : List F) (β : F) : F :=
  (f.map (fun x => (β + x)⁻¹)).sum

/-- Evaluating the multiplicity-weighted table logarithmic-derivative sum at challenge `β : F`. -/
@[expose]
def logUpTableEval {F : Type*} [Field F] (t : List F) (m : Fin t.length → ℕ) (β : F) : F :=
  ∑ j : Fin t.length, (m j : F) * (β + t[j])⁻¹

private theorem list_map_sum_eq_finset_count {F R : Type*} [Semiring R] [DecidableEq F]
    (l : List F) (S : Finset F) (hl : ∀ x ∈ l, x ∈ S) (φ : F → R) :
    (l.map φ).sum = ∑ a ∈ S, (l.count a : R) * φ a := by
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  have hsub : l.toFinset ⊆ S := fun x hx => hl x (List.mem_toFinset.mp hx)
  have hzero : ∀ a ∈ S, a ∉ l.toFinset → (l.count a : R) * φ a = 0 := fun a _ ha => by
    rw [List.count_eq_zero.mpr (mt List.mem_toFinset.mpr ha), Nat.cast_zero, zero_mul]
  exact Finset.sum_subset hsub hzero

private theorem list_map_sum_eq_sum_count {F R : Type*} [Semiring R] [DecidableEq F]
    (f t : List F) (ht : t.Nodup) (hf : ∀ x ∈ f, x ∈ t) (φ : F → R) :
    (f.map φ).sum = ∑ j : Fin t.length, (f.count t[j] : R) * φ t[j] := by
  rw [list_map_sum_eq_finset_count f t.toFinset (fun x hx => List.mem_toFinset.mpr (hf x hx)) φ,
    List.sum_toFinset _ ht, ← Fin.sum_univ_getElem]
  exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by simp

/-- **LogUp completeness (`RatFunc`):** if `t` is duplicate-free, every witness element lies in
`t`, and `m j = f.count t[j]` for every `j`, then the witness and table sums are identically equal
in `RatFunc F`. -/
theorem logUp_complete_ratFunc {F : Type*} [Field F] [DecidableEq F] {f t : List F}
    {m : Fin t.length → ℕ} (ht : t.Nodup) (hmem : ∀ x ∈ f, x ∈ t)
    (hm : ∀ j : Fin t.length, m j = f.count t[j]) :
    logUpWitnessRat f = logUpTableRat t m := by
  unfold logUpWitnessRat logUpTableRat
  rw [list_map_sum_eq_sum_count f t ht hmem (fun x => (RatFunc.X + RatFunc.C x)⁻¹)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hm j]

/-- **LogUp completeness (field evaluation):** under the same hypotheses, the witness and table
sums agree at every challenge `β : F`. -/
theorem logUp_complete_eval {F : Type*} [Field F] [DecidableEq F] {f t : List F}
    {m : Fin t.length → ℕ} (ht : t.Nodup) (hmem : ∀ x ∈ f, x ∈ t)
    (hm : ∀ j : Fin t.length, m j = f.count t[j]) (β : F) :
    logUpWitnessEval f β = logUpTableEval t m β := by
  unfold logUpWitnessEval logUpTableEval
  rw [list_map_sum_eq_sum_count f t ht hmem (fun x => (β + x)⁻¹)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hm j]

/-- **LogUp completeness under projection (field evaluation):** mapping every entry of a valid
lookup `(f, t, m)` through any function `fp : α → F` preserves evaluation equality at every
challenge `β : F`, even when `fp` collides distinct entries of `t`. -/
theorem logUp_complete_eval_map {α F : Type*} [Field F] [DecidableEq α] {f t : List α}
    {m : Fin t.length → ℕ} (ht : t.Nodup) (hmem : ∀ x ∈ f, x ∈ t)
    (hm : ∀ j : Fin t.length, m j = f.count t[j]) (fp : α → F) (β : F) :
    logUpWitnessEval (f.map fp) β =
      logUpTableEval (t.map fp) (fun j => m (j.cast (List.length_map _))) β := by
  unfold logUpWitnessEval logUpTableEval
  rw [List.map_map, list_map_sum_eq_sum_count f t ht hmem]
  refine Fintype.sum_equiv (finCongr (List.length_map fp).symm) _ _ fun j => ?_
  simp only [Function.comp_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, hm j,
    Fin.getElem_fin, List.getElem_map, Fin.val_cast]

section Soundness

/-- The rational-function residue `(f.count a : F) - ∑ j, if t[j] = a then (m j : F) else 0` of
`logUpWitnessRat f - logUpTableRat t m` at the pole `-a`. -/
@[expose]
def logUpCoeff {F : Type*} [Field F] [DecidableEq F]
    (f t : List F) (m : Fin t.length → ℕ) (a : F) : F :=
  (f.count a : F) - ∑ j : Fin t.length, if t[j] = a then (m j : F) else 0

private noncomputable def logUpClearedPoly {F : Type*} [Field F] [DecidableEq F]
    (f t : List F) (m : Fin t.length → ℕ) : F[X] :=
  let S : Finset F := f.toFinset ∪ t.toFinset
  ∑ a ∈ S, C (logUpCoeff f t m a) * ∏ b ∈ S.erase a, (X + C b)

private theorem sum_fin_eq_finset_sum_ite {F R : Type*} [CommRing R] [DecidableEq F]
    (t : List F) (m : Fin t.length → ℕ) (S : Finset F) (ht : ∀ y ∈ t, y ∈ S) (φ : F → R) :
    (∑ j : Fin t.length, (m j : R) * φ t[j]) =
      ∑ a ∈ S, (∑ j : Fin t.length, if t[j] = a then (m j : R) else 0) * φ a := by
  have hrewrite :
      (∑ a ∈ S, (∑ j : Fin t.length, if t[j] = a then (m j : R) else 0) * φ a) =
        ∑ a ∈ S, ∑ j : Fin t.length, if a = t[j] then (m j : R) * φ a else 0 :=
    Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp [@eq_comm _ a, apply_ite (· * φ a)]
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq']
  exact (ite_eq_left_iff.mpr fun h => False.elim (h (ht _ (List.getElem_mem _)))).symm

private lemma logUpClearedPoly_eval_neg {F : Type*} [Field F] [DecidableEq F]
    (f t : List F) (m : Fin t.length → ℕ) {a₀ : F} (ha₀ : a₀ ∈ f.toFinset ∪ t.toFinset) :
    (logUpClearedPoly f t m).eval (-a₀) =
      logUpCoeff f t m a₀ * ∏ b ∈ (f.toFinset ∪ t.toFinset).erase a₀, (-a₀ + b) := by
  let S : Finset F := f.toFinset ∪ t.toFinset
  change (evalRingHom (-a₀))
      (∑ a ∈ S, C (logUpCoeff f t m a) * ∏ b ∈ S.erase a, (X + C b)) = _
  rw [map_sum]
  rw [Finset.sum_eq_single a₀]
  · simp [coe_evalRingHom, eval_prod, S]
  · intro a _ hne
    have ha₀_mem : a₀ ∈ S.erase a := Finset.mem_erase.mpr ⟨hne.symm, ha₀⟩
    have hprod : (∏ b ∈ S.erase a, (X + C b)).eval (-a₀) = 0 := by
      rw [eval_prod]
      refine Finset.prod_eq_zero ha₀_mem ?_
      simp
    simp [coe_evalRingHom, hprod]
  · intro h
    exact False.elim (h ha₀)

private lemma logUpClearedPoly_natDegree_le {F : Type*} [Field F] [DecidableEq F]
    (f t : List F) (m : Fin t.length → ℕ) :
    (logUpClearedPoly f t m).natDegree ≤ (f.toFinset ∪ t.toFinset).card - 1 := by
  nat_degree [logUpClearedPoly]
  rw [Finset.card_erase_of_mem ‹_›]

private theorem logUpClearedPoly_aeval_eq {F K : Type*} [Field F] [DecidableEq F]
    [Field K] [Algebra F K] (f t : List F) (m : Fin t.length → ℕ) (z : K)
    (hz : ∀ a ∈ f.toFinset ∪ t.toFinset, z + algebraMap F K a ≠ 0) :
    ((f.map (fun x => (z + algebraMap F K x)⁻¹)).sum -
        ∑ j : Fin t.length, ((m j : ℕ) : K) * (z + algebraMap F K t[j])⁻¹) *
      ∏ b ∈ f.toFinset ∪ t.toFinset, (z + algebraMap F K b) =
    aeval z (logUpClearedPoly f t m) := by
  let S : Finset F := f.toFinset ∪ t.toFinset
  have hfS : ∀ x ∈ f, x ∈ S := fun x hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
  have htS : ∀ y ∈ t, y ∈ S := fun y hy => Finset.mem_union_right _ (List.mem_toFinset.mpr hy)
  rw [list_map_sum_eq_finset_count f S hfS (fun x => (z + algebraMap F K x)⁻¹),
    sum_fin_eq_finset_sum_ite t m S htS (fun x => (z + algebraMap F K x)⁻¹),
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  change (∑ a ∈ S, _ * ∏ b ∈ S, (z + algebraMap F K b)) =
    aeval z (∑ a ∈ S, C (logUpCoeff f t m a) * ∏ b ∈ S.erase a, (X + C b))
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hdiff : ((f.count a : K) - ∑ j : Fin t.length, if t[j] = a then (m j : K) else 0) =
      algebraMap F K (logUpCoeff f t m a) := by
    simp [logUpCoeff, map_sub, map_sum, apply_ite (algebraMap F K)]
  rw [← sub_mul, hdiff, ← Finset.mul_prod_erase S (fun b => z + algebraMap F K b) ha,
    mul_assoc, ← mul_assoc (z + algebraMap F K a)⁻¹ (z + algebraMap F K a),
    inv_mul_cancel₀ (hz a ha), one_mul]
  simp [map_mul, map_prod]

private theorem logUpClearedPoly_ratFunc_eq {F : Type*} [Field F] [DecidableEq F]
    (f t : List F) (m : Fin t.length → ℕ) :
    (logUpWitnessRat f - logUpTableRat t m) *
        algebraMap F[X] (RatFunc F) (∏ b ∈ f.toFinset ∪ t.toFinset, (X + C b)) =
      algebraMap F[X] (RatFunc F) (logUpClearedPoly f t m) := by
  have hz : ∀ a ∈ f.toFinset ∪ t.toFinset,
      (RatFunc.X + algebraMap F (RatFunc F) a : RatFunc F) ≠ 0 := by
    intro a _
    have halg : algebraMap F[X] (RatFunc F) (X + C a) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr (X_add_C_ne_zero a)
    simpa [map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using halg
  have hprod : algebraMap F[X] (RatFunc F) (∏ b ∈ f.toFinset ∪ t.toFinset, (X + C b)) =
      ∏ b ∈ f.toFinset ∪ t.toFinset, (RatFunc.X + algebraMap F (RatFunc F) b) := by
    simp [map_prod, map_add, RatFunc.algebraMap_X]
  rw [hprod, ← RatFunc.aeval_X_left_eq_algebraMap]
  exact logUpClearedPoly_aeval_eq (K := RatFunc F) f t m RatFunc.X hz

private theorem logUpClearedPoly_eval_eq {F : Type*} [Field F] [DecidableEq F]
    (f t : List F) (m : Fin t.length → ℕ) (β : F)
    (hβ : ∀ a ∈ f.toFinset ∪ t.toFinset, β + a ≠ 0) :
    (logUpWitnessEval f β - logUpTableEval t m β) *
        (∏ b ∈ f.toFinset ∪ t.toFinset, (β + b)) =
      (logUpClearedPoly f t m).eval β :=
  logUpClearedPoly_aeval_eq (K := F) f t m β hβ

private lemma logUpCoeff_eq_zero_of_clearedPoly_eq_zero {F : Type*} [Field F] [DecidableEq F]
    {f t : List F} {m : Fin t.length → ℕ} (hzero : logUpClearedPoly f t m = 0) :
    ∀ a ∈ f.toFinset ∪ t.toFinset, logUpCoeff f t m a = 0 := by
  intro a ha
  have heval : (logUpClearedPoly f t m).eval (-a) = 0 := by rw [hzero, eval_zero]
  rw [logUpClearedPoly_eval_neg f t m ha] at heval
  rcases mul_eq_zero.mp heval with hc | hprod
  · exact hc
  · rw [Finset.prod_eq_zero_iff] at hprod
    rcases hprod with ⟨b, hb, hba⟩
    have hne : b ≠ a := (Finset.mem_erase.mp hb).left
    exact False.elim (hne (by linear_combination hba))

private theorem logUpCoeff_eq_zero_of_nodup {F : Type*} [Field F] [DecidableEq F]
    {f t : List F} {m : Fin t.length → ℕ} (ht : t.Nodup)
    (hzero : ∀ a ∈ f.toFinset ∪ t.toFinset, logUpCoeff f t m a = 0) :
    (∀ j : Fin t.length, (m j : F) = (f.count t[j] : F)) ∧
      (∀ x ∈ f, x ∉ t → (f.count x : F) = 0) := by
  constructor
  · intro j
    have hc := hzero t[j] (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)))
    have hsum : (∑ k : Fin t.length, if t[k] = t[j] then (m k : F) else 0) = (m j : F) := by
      have hcond : (∑ k : Fin t.length, if t[k] = t[j] then (m k : F) else 0) =
          ∑ k : Fin t.length, if k = j then (m k : F) else 0 :=
        Finset.sum_congr rfl fun k _ =>
          if_congr (by simp only [Fin.getElem_fin, ht.getElem_inj_iff, Fin.ext_iff]) rfl rfl
      rw [hcond, Finset.sum_ite_eq']
      simp
    rw [logUpCoeff, hsum, sub_eq_zero] at hc
    exact hc.symm
  · intro x hx hnt
    have hc := hzero x (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
    have hsum : (∑ j : Fin t.length, if t[j] = x then (m j : F) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hne : t[(j : ℕ)] ≠ x := fun h => hnt (h ▸ List.getElem_mem _)
        simp [hne]
    rw [logUpCoeff, hsum, sub_zero] at hc
    exact hc

/-- If `logUpWitnessRat f = logUpTableRat t m` in `RatFunc F` (without requiring `t.Nodup`), then
the field evaluations `logUpWitnessEval f β` and `logUpTableEval t m β` agree at every challenge
`β : F` (including poles under Lean's `0⁻¹ = 0` convention). -/
theorem logUp_eval_eq_of_ratFunc_eq {F : Type*} [Field F] {f t : List F}
    {m : Fin t.length → ℕ} (heq : logUpWitnessRat f = logUpTableRat t m) (β : F) :
    logUpWitnessEval f β = logUpTableEval t m β := by
  classical
  have hpoly : logUpClearedPoly f t m = 0 := by
    apply RatFunc.algebraMap_injective F
    rw [← logUpClearedPoly_ratFunc_eq, heq, sub_self, zero_mul, map_zero]
  have hzero := logUpCoeff_eq_zero_of_clearedPoly_eq_zero hpoly
  let S : Finset F := f.toFinset ∪ t.toFinset
  have hfS : ∀ x ∈ f, x ∈ S := fun x hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
  have htS : ∀ y ∈ t, y ∈ S := fun y hy => Finset.mem_union_right _ (List.mem_toFinset.mpr hy)
  rw [← sub_eq_zero, logUpWitnessEval, logUpTableEval,
    list_map_sum_eq_finset_count f S hfS (fun x => (β + x)⁻¹),
    sum_fin_eq_finset_sum_ite t m S htS (fun x => (β + x)⁻¹), ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [← sub_mul, show (f.count a : F) - _ = logUpCoeff f t m a from rfl, hzero a ha, zero_mul]

/-- **LogUp rational-function soundness:** over any field `F` and duplicate-free table `t`, if
the LogUp identity holds in `RatFunc F`, then every table entry's multiplicity agrees modulo
`char F` with its witness count and every out-of-table witness entry has zero multiplicity modulo
`char F`. -/
theorem logUp_sound_ratFunc {F : Type*} [Field F] [DecidableEq F] {f t : List F}
    {m : Fin t.length → ℕ} (ht : t.Nodup) (heq : logUpWitnessRat f = logUpTableRat t m) :
    (∀ j : Fin t.length, (m j : F) = (f.count t[j] : F)) ∧
      (∀ x ∈ f, x ∉ t → (f.count x : F) = 0) := by
  have hpoly : logUpClearedPoly f t m = 0 := by
    apply RatFunc.algebraMap_injective F
    rw [← logUpClearedPoly_ratFunc_eq, heq, sub_self, zero_mul, map_zero]
  exact logUpCoeff_eq_zero_of_nodup ht (logUpCoeff_eq_zero_of_clearedPoly_eq_zero hpoly)

private theorem logUp_lookup_of_mod_eq {F : Type*} [Field F] [DecidableEq F] {p : ℕ} [CharP F p]
    {f t : List F} {m : Fin t.length → ℕ} (hf : f.length < p) (hm : ∀ j : Fin t.length, m j < p)
    (hmod : (∀ j : Fin t.length, (m j : F) = (f.count t[j] : F)) ∧
      (∀ x ∈ f, x ∉ t → (f.count x : F) = 0)) :
    (∀ x ∈ f, x ∈ t) ∧ (∀ j : Fin t.length, m j = f.count t[j]) := by
  refine ⟨fun x hx => by_contra fun hnt => ?_, fun j => ?_⟩
  · have hcast : ((f.count x : ℕ) : F) = ((0 : ℕ) : F) :=
      (hmod.right x hx hnt).trans Nat.cast_zero.symm
    have hlt : f.count x < p := lt_of_le_of_lt List.count_le_length hf
    have hmod0 : f.count x ≡ 0 [MOD p] := (CharP.natCast_eq_natCast F p).mp hcast
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.zero_mod] at hmod0
    exact Nat.ne_of_gt (List.count_pos_iff.mpr hx) hmod0
  · have hlt : f.count t[j] < p := lt_of_le_of_lt List.count_le_length hf
    have hmodj : m j ≡ f.count t[j] [MOD p] := (CharP.natCast_eq_natCast F p).mp (hmod.left j)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (hm j), Nat.mod_eq_of_lt hlt] at hmodj

/-- **LogUp characteristic-guarded soundness (`CharP F p`):** over any field `F` of characteristic
`p`, if `t` is duplicate-free, `f.length < p`, `∀ j, m j < p`, and the LogUp identity holds in
`RatFunc F`, then every witness element lies in `t` and every multiplicity equals `f.count t[j]`.
-/
theorem logUp_sound_of_charP {F : Type*} [Field F] [DecidableEq F] {p : ℕ} [CharP F p]
    {f t : List F} {m : Fin t.length → ℕ} (ht : t.Nodup) (hf : f.length < p)
    (hm : ∀ j : Fin t.length, m j < p) (heq : logUpWitnessRat f = logUpTableRat t m) :
    (∀ x ∈ f, x ∈ t) ∧ (∀ j : Fin t.length, m j = f.count t[j]) :=
  logUp_lookup_of_mod_eq (p := p) hf hm (logUp_sound_ratFunc ht heq)

/-- **LogUp characteristic-guarded soundness (`ZMod q`):** over a prime field `ZMod q`, if `t` is
duplicate-free, `f.length < q`, `∀ j, m j < q`, and the LogUp identity holds in `RatFunc (ZMod q)`,
then every witness element lies in `t` and every multiplicity equals `f.count t[j]`. -/
theorem logUp_sound_zmod {q : ℕ} [Fact (Nat.Prime q)] {f t : List (ZMod q)}
    {m : Fin t.length → ℕ} (ht : t.Nodup) (hf : f.length < q) (hm : ∀ j : Fin t.length, m j < q)
    (heq : logUpWitnessRat f = logUpTableRat t m) :
    (∀ x ∈ f, x ∈ t) ∧ (∀ j : Fin t.length, m j = f.count t[j]) :=
  logUp_sound_of_charP (p := q) ht hf hm heq

private theorem toOuterMeasure_logUp_eval_eq_le_of_clearedPoly_ne_zero {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {f t : List F} {m : Fin t.length → ℕ}
    (hpoly_ne : logUpClearedPoly f t m ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure
      {β : F | (∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
        logUpWitnessEval f β = logUpTableEval t m β} ≤
      (((f.toFinset ∪ t.toFinset).card - 1 : ℕ) : ℝ≥0∞) / Fintype.card F :=
  PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq (R := F)
    (p := logUpClearedPoly f t m) (q := 0) hpoly_ne
    (logUpClearedPoly_natDegree_le f t m) (by simp)
    (S := {β : F | (∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
      logUpWitnessEval f β = logUpTableEval t m β})
    (fun β hβ => by
      rcases hβ with ⟨hβf, hβt, heq⟩
      have hβS : ∀ a ∈ f.toFinset ∪ t.toFinset, β + a ≠ 0 := by
        intro a ha
        rcases Finset.mem_union.mp ha with haf | hat
        · exact hβf a (List.mem_toFinset.mp haf)
        · exact hβt a (List.mem_toFinset.mp hat)
      rw [← logUpClearedPoly_eval_eq f t m β hβS, heq, sub_self, zero_mul, eval_zero])

private lemma logUpCoeff_eq_zero_of_notMem {F : Type*} [Field F] [DecidableEq F]
    {f t : List F} {m : Fin t.length → ℕ} {a₀ : F}
    (ha₀ : a₀ ∉ f.toFinset ∪ t.toFinset) :
    logUpCoeff f t m a₀ = 0 := by
  have hnf : a₀ ∉ f := fun h => ha₀ (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
  have hnt : a₀ ∉ t := fun h => ha₀ (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
  have hsum : (∑ j : Fin t.length, if t[j] = a₀ then (m j : F) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun (h : t[j] = a₀) => hnt (h ▸ List.getElem_mem j.isLt)
  rw [logUpCoeff, List.count_eq_zero.mpr hnf, Nat.cast_zero, hsum, sub_zero]

/-- **LogUp random-challenge soundness from a nonzero residue:** over any finite field `F`,
whenever some `a₀ : F` has nonzero residue `logUpCoeff f t m a₀ ≠ 0` (without requiring
`t.Nodup`), a uniformly random pole-avoiding challenge `β : F` equates `logUpWitnessEval f β` and
`logUpTableEval t m β` with probability at most `((f.toFinset ∪ t.toFinset).card - 1) / |F|`. -/
-- game-spelling: exempt[ennreal-in-signature] (matches sibling toOuterMeasure_logUp_eval_eq_le)
theorem toOuterMeasure_logUp_eval_eq_le_of_coeff_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {f t : List F} {m : Fin t.length → ℕ} {a₀ : F}
    (hc : logUpCoeff f t m a₀ ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure
      {β : F | (∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
        logUpWitnessEval f β = logUpTableEval t m β} ≤
      (((f.toFinset ∪ t.toFinset).card - 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have ha₀ : a₀ ∈ f.toFinset ∪ t.toFinset := by_contra fun h => hc (logUpCoeff_eq_zero_of_notMem h)
  exact toOuterMeasure_logUp_eval_eq_le_of_clearedPoly_ne_zero
    (fun hzero => hc (logUpCoeff_eq_zero_of_clearedPoly_eq_zero hzero a₀ ha₀))

/-- **LogUp concrete random-challenge soundness (`CharP F p`):** over any finite field `F` of
characteristic `p`, for a duplicate-free table `t` with characteristic guards `f.length < p` and
`∀ j, m j < p`, if the lookup witness is invalid (either an out-of-table entry exists or a
multiplicity disagrees), then a uniformly random challenge `β : F` avoiding all witness and table
poles falsely accepts with probability at most `((f.toFinset ∪ t.toFinset).card - 1) / |F|`. -/
-- game-spelling: exempt[ennreal-in-signature] (matches sibling toOuterMeasure_logUp_eval_eq_le)
theorem toOuterMeasure_logUp_eval_eq_le_of_charP {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p : ℕ} [CharP F p] {f t : List F} {m : Fin t.length → ℕ}
    (ht : t.Nodup) (hf : f.length < p) (hm : ∀ j : Fin t.length, m j < p)
    (hinvalid : (∃ x ∈ f, x ∉ t) ∨ (∃ j : Fin t.length, m j ≠ f.count t[j])) :
    (PMF.uniformOfFintype F).toOuterMeasure
      {β : F | (∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
        logUpWitnessEval f β = logUpTableEval t m β} ≤
      (((f.toFinset ∪ t.toFinset).card - 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  refine toOuterMeasure_logUp_eval_eq_le_of_clearedPoly_ne_zero fun hzero => ?_
  obtain ⟨hmem, hmult⟩ := logUp_lookup_of_mod_eq (p := p) hf hm
    (logUpCoeff_eq_zero_of_nodup ht (logUpCoeff_eq_zero_of_clearedPoly_eq_zero hzero))
  rcases hinvalid with ⟨x, hx, hnt⟩ | ⟨j, hj⟩
  · exact hnt (hmem x hx)
  · exact hj (hmult j)

/-- **LogUp concrete random-challenge soundness:** for a duplicate-free table `t` over `ZMod q`
with characteristic guards `f.length < q` and `∀ j, m j < q`, if the lookup witness is invalid
(either an out-of-table entry exists or a multiplicity disagrees), then a uniformly random
challenge `β : ZMod q` avoiding all witness and table poles falsely accepts with probability at most
`((f.toFinset ∪ t.toFinset).card - 1) / q`. -/
theorem toOuterMeasure_logUp_eval_eq_le {q : ℕ} [Fact (Nat.Prime q)] {f t : List (ZMod q)}
    {m : Fin t.length → ℕ} (ht : t.Nodup) (hf : f.length < q) (hm : ∀ j : Fin t.length, m j < q)
    (hinvalid : (∃ x ∈ f, x ∉ t) ∨ (∃ j : Fin t.length, m j ≠ f.count t[j])) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
      {β : ZMod q | (∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
        logUpWitnessEval f β = logUpTableEval t m β} ≤
      (((f.toFinset ∪ t.toFinset).card - 1 : ℕ) : ℝ≥0∞) / q := by
  simpa only [ZMod.card] using toOuterMeasure_logUp_eval_eq_le_of_charP (p := q) ht hf hm hinvalid

end Soundness

end LogUp

end Cslib.Crypto.Protocols.LogUp
