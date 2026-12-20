/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireExponent
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Laurent
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Foundations.Analysis.SpecificLimits.TensorPower
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covers up to `ε`, and sums with few terms

`t.BorderCoveredBy D b`: the tensor `t` is a sum of restrictions of the `b k` up to `ε`, with
denominators at most `ε ^ D`. The local maps have entries in `K[ε]`, and the sum of the
`(L k).eval (C ∘ (b k).entry)` is `ε ^ D • t` plus higher powers of `ε`. For `D = 0` this is
the exact relation `t.CoveredBy b` (`Cslib.PartyTensor.borderCoveredBy_zero_iff`).

Lemma N.3 of *VP ≠ VNP over every field* [AnthropicVPVNP2026] bounds a spectral point at such a
sum with few terms: `F t ≤ |κ| ^ g · max_k F (b k)`, where `g` is the unit exponent of the parties
that hold legs of `t` (`Cslib.PartyTensor.SpectralPoint.apply_le_of_borderCoveredBy`). The proof
takes tensor powers `t^N`, sorts the words of `N` terms by their types, extracts the coefficient
of `ε ^ (N D)` at the cost of a factor polynomial in `N`, and takes `N`-th roots.

## Main definitions

* `Cslib.PartyTensor.BorderCoveredBy`: covers up to `ε`.

## Main results

* `Cslib.PartyTensor.borderCoveredBy_zero_iff`, `Cslib.PartyTensor.CoveredBy.borderCoveredBy`,
  `Cslib.PartyTensor.exists_borderCoveredBy_of_coveredBy_laurentPolynomial`.
* `Cslib.PartyTensor.SpectralPoint.apply_le_of_borderCoveredBy`: Lemma N.3.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Lemma N.3 (§N.2) of the paper; modules `Nc.Rate.Defs` (`BSum`), `Nc.Price.BorderSum` and
  `Nc.Price.BorderFew` (`few`)
-/

public section

namespace Cslib.PartyTensor

open Finset Polynomial
open scoped LaurentPolynomial

section CommSemiring

variable {K : Type*} [CommSemiring K] {I : Type} [Fintype I] [DecidableEq I] {κ : Type} [Fintype κ]

/-- `t` is a sum of restrictions of the `b k` up to `ε`, with denominators at most `ε ^ D`: with
local maps that are polynomials in `ε`, the sum is `ε ^ D • t + ε ^ (D + 1) • (anything)`. The
coefficients of `ε ^ i`, `i ≤ D`, of `∑ k, (L k).eval (C ∘ (b k).entry) x` are `0` for
`i < D` and `t.entry x` for `i = D`. -/
@[expose] def BorderCoveredBy (t : PartyTensor K I) (D : ℕ)
    (b : κ → PartyTensor K I) : Prop :=
  ∃ L : ∀ k, LocalMap K[X] (b k).Index t.Index, ∀ x, ∀ i ≤ D,
    (∑ k, (L k).eval (fun y => C ((b k).entry y)) x).coeff i = if i = D then t.entry x else 0

/-- An exact cover is a cover up to `ε` with `D = 0`, by constant local maps. -/
theorem CoveredBy.borderCoveredBy {t : PartyTensor K I} {b : κ → PartyTensor K I}
    (h : t.CoveredBy b) : t.BorderCoveredBy 0 b := by
  obtain ⟨L, hL⟩ := h
  refine ⟨fun k => (L k).map C, fun x i hi => ?_⟩
  obtain rfl : i = 0 := Nat.le_zero.1 hi
  simp [hL x, ← map_sum]

/-- A cover up to `ε` with `D = 0` is an exact cover: evaluate the local maps at `ε = 0`. -/
theorem borderCoveredBy_zero_iff {t : PartyTensor K I} {b : κ → PartyTensor K I} :
    t.BorderCoveredBy 0 b ↔ t.CoveredBy b := by
  refine ⟨fun ⟨L, hL⟩ => ⟨fun k => (L k).map (Polynomial.evalRingHom 0), fun x => ?_⟩,
    CoveredBy.borderCoveredBy⟩
  have h := (hL x 0 le_rfl).symm
  rw [ite_eq_left rfl, Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, map_sum]
    at h
  exact h.trans <| Finset.sum_congr rfl fun k _ => by
    simpa using ((L k).eval_map (Polynomial.evalRingHom 0) (fun y => C ((b k).entry y)) x).symm

/-- **Clearing denominators in a Laurent-polynomial cover** (Appendix N of [AnthropicVPVNP2026],
step in the proof of Lemma N.3). If a tensor over `K[ε, ε⁻¹]` with the same indices as
`t` approximates `t` (no negative powers of `ε` and constant term `t.entry`), and is covered over
`K[ε, ε⁻¹]` by the base-changed tensors `b k`, then `t` is border-covered by `b` for some
denominator degree `D`. -/
theorem exists_borderCoveredBy_of_coveredBy_laurentPolynomial
    {t : PartyTensor K I} {b : κ → PartyTensor K I} {v : (∀ p, t.Index p) → K[T;T⁻¹]}
    (hv : ∀ x (i : ℤ), i ≤ 0 → (v x).coeff i = if i = 0 then t.entry x else 0)
    (hcov : ((t.mapEntries LaurentPolynomial.C).withEntry v).CoveredBy
      fun k => (b k).mapEntries LaurentPolynomial.C) :
    ∃ D : ℕ, t.BorderCoveredBy D b := by
  classical
  obtain ⟨L, hL⟩ := hcov
  choose e g hg using fun z : Σ (k : κ) (p : I), t.Index p × (b k).Index p =>
    LaurentPolynomial.exists_T_pow ((L z.1).matrix z.2.1 z.2.2.1 z.2.2.2)
  let Δ : ℕ := univ.sup e
  let P (k : κ) : LocalMap K[X] (b k).Index t.Index :=
    ⟨fun p a c => g ⟨k, p, a, c⟩ * X ^ (Δ - e ⟨k, p, a, c⟩)⟩
  have hP (k p a c) : Polynomial.toLaurent ((P k).matrix p a c) =
      (L k).matrix p a c * LaurentPolynomial.T (Δ : ℤ) := by
    simp only [P, map_mul, Polynomial.toLaurent_X_pow, hg, LaurentPolynomial.mul_T_assoc,
      ← Nat.cast_add]
    rw [Nat.add_sub_of_le (Finset.le_sup (f := e) (mem_univ ⟨k, p, a, c⟩))]
  refine ⟨Fintype.card I * Δ, P, fun x i hi => ?_⟩
  have hsum : Polynomial.toLaurent (∑ k, (P k).eval (fun y => C ((b k).entry y)) x) =
      v x * LaurentPolynomial.T ((Fintype.card I * Δ : ℕ) : ℤ) := by
    rw [show v x = ∑ k, (L k).eval (fun y => LaurentPolynomial.C ((b k).entry y)) x from hL x]
    simp only [LocalMap.eval, map_sum, map_mul, map_prod, Polynomial.toLaurent_C, hP,
      Finset.prod_mul_distrib, Finset.prod_const, card_univ, LaurentPolynomial.T_pow,
      Finset.sum_mul, Nat.cast_mul, mul_right_comm _ (LaurentPolynomial.T _)]
    rfl
  rw [show (∑ k, (P k).eval (fun y => C ((b k).entry y)) x).coeff i =
        (Polynomial.toLaurent (∑ k, (P k).eval (fun y => C ((b k).entry y)) x)).coeff (i : ℤ) from
      (Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ i).symm,
    hsum, LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg,
    hv x _ (sub_nonpos.mpr (Nat.cast_le.mpr hi))]
  exact if_congr (sub_eq_zero.trans Nat.cast_inj) rfl rfl

end CommSemiring

variable {K : Type*} [Field K] {I : Type} [Fintype I] [DecidableEq I]


/-- The array over `K[ε]` that local maps with polynomial entries make of a tensor. -/
private noncomputable def polyApp {α : I → Type} (z : PartyTensor K I)
    (Φ : LocalMap K[X] z.Index α)
    (x : ∀ p, α p) : Polynomial K :=
  Φ.eval (fun y => C (z.entry y)) x

/-- Proof of Lemma N.3, extraction of a coefficient: the coefficient of `ε ^ D` of the image of a
tensor `z` under local maps with polynomial entries is a sum of at most `(D + 1) ^ |I|` restrictions
of `z`, so a spectral point is at most that many times its value at `z`. -/
private theorem le_coeff (F : SpectralPoint K I)
    {s z : PartyTensor K I} {D : ℕ} (Φ : LocalMap K[X] z.Index s.Index)
    (h : ∀ x, s.entry x = (polyApp z Φ x).coeff D) :
    F s ≤ ((D : ℝ) + 1) ^ Fintype.card I * F z := by
  classical
  have hs : s.CoveredBy fun _ : (univ : Finset I).finsuppAntidiag D => z := by
    refine ⟨fun l => ⟨fun p => Matrix.of fun a c => (Φ.matrix p a c).coeff (l.val p)⟩, fun x => ?_⟩
    simp only [h, polyApp, LocalMap.eval, Polynomial.finsetSum_coeff, coeff_mul_C]
    have hprod (y : ∀ p, z.Index p) : (∏ p, Φ.matrix p (x p) (y p)).coeff D =
        ∑ l ∈ univ.finsuppAntidiag D, ∏ p, (Φ.matrix p (x p) (y p)).coeff (l p) := by
      rw [← Polynomial.coeff_coe,
        show ((∏ p, Φ.matrix p (x p) (y p) : K[X]) : PowerSeries K) =
          ∏ p, (Φ.matrix p (x p) (y p) : PowerSeries K) from
          map_prod Polynomial.coeToPowerSeries.ringHom _ univ, PowerSeries.coeff_prod]
      simp only [Polynomial.coeff_coe]
    simp only [hprod, Finset.sum_mul, Matrix.of_apply]
    rw [Finset.sum_comm, ← Finset.sum_coe_sort]
  refine (F.le_sum _ _ hs).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (F.nonneg z)
  norm_cast
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective
    (fun (l : (univ : Finset I).finsuppAntidiag D) (p : I) =>
      (⟨l.val p, Nat.lt_succ_of_le <|
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p)).trans_eq
          (Finset.mem_finsuppAntidiag.1 l.property).1⟩ : Fin (D + 1)))
    fun _ _ h => Subtype.ext <| Finsupp.ext fun p => congrArg Fin.val (congrFun h p)



variable {A κ : Type} [Fintype A] [DecidableEq A] [Fintype κ]

/-- The number of times a word uses each letter. -/
private noncomputable def wordType {N : ℕ} (w : Fin N → κ) : κ → Fin (N + 1) :=
  open Classical in fun k =>
      ⟨#{i | w i = k}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin N))⟩

/-- For r orders ρ m of the places, the sum over m of the images of a
product, with the places in the order ρ m, is one image of the product times the unit tensor of
size r on the
parties that hold legs. So a spectral point is at most (E + 1) ^ #parties · r ^ g · ∏ at the
coefficient of ε ^ E. -/
private theorem le_type_bound (F : SpectralPoint K I) [Nonempty A] (π : A → I) (t : PartyTensor K I)
    (ht : ∀ q, q ∉ Set.range π → Subsingleton (t.Index q)) {N E r : ℕ} (hr : 1 ≤ r)
    (c : Fin N → PartyTensor K I)
    (L : ∀ j, LocalMap K[X] (c j).Index t.Index) (ρ : Fin r → Equiv.Perm (Fin N))
    (v : (∀ p, Fin N → t.Index p) → K)
    (hv : ∀ x, v x = (∑ m, ∏ j, polyApp (c j) (L j) fun p => x p (ρ m j)).coeff E) :
    F (((t ^ N)).withEntry v) ≤
      ((E : ℝ) + 1) ^ Fintype.card I * ((r : ℝ) ^ F.unitExponent π * ∏ j, F (c j)) := by
  classical
  let pick : ∀ q, ({a : A // π a = q} → Fin r) → Equiv.Perm (Fin N) := fun q u =>
    if h : q ∈ Set.range π then ρ (u ⟨h.choose, h.choose_spec⟩) else 1
  let z : PartyTensor K I := push π (unit K A r) * prod c
  let Φ : LocalMap K[X] z.Index (fun q => Fin N → t.Index q) :=
    ⟨fun q => Matrix.of fun a y => ∏ j, (L j).matrix q (a (pick q y.1 j)) (y.2 j)⟩
  have key (x) : ∑ m, ∏ j, polyApp (c j) (L j) (fun p => x p (ρ m j)) = polyApp z Φ x := by
    have hsplit : polyApp z Φ x =
        ∑ y₁ : ∀ q, (push π (unit K A r)).Index q, C ((push π (unit K A r)).entry y₁) *
          ∏ j, polyApp (c j) (L j) (fun q => x q (pick q (y₁ q) j)) := by
      rw [polyApp, LocalMap.eval]
      refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _
        (fun p => (∏ q, Φ.matrix q (x q) (p.1 q, p.2 q)) *
          C ((push π (unit K A r)).entry p.1 * (prod c).entry p.2)) fun _ => rfl).trans ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      dsimp only [polyApp, Φ, Matrix.of_apply]
      rw [← LocalMap.eval_prod L (fun j y => C ((c j).entry y))]
      simp only [LocalMap.eval, LocalMap.prod, Matrix.of_apply, Finset.mul_sum, map_mul,
        prod_entry, map_prod]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [hsplit]
    let a₀ : A := Classical.arbitrary A
    refine Finset.sum_of_injOn
      (fun m => (fun _ _ => m : ∀ q, (push π (unit K A r)).Index q))
      (fun _ _ _ _ h => congrFun (congrFun h (π a₀)) ⟨a₀, rfl⟩)
      (fun _ _ => mem_univ _) (fun y₁ _ hy => ?_) fun m _ => ?_
    · have hne : ¬ ∀ a b : A, (y₁ (π a) ⟨a, rfl⟩ : Fin r) = y₁ (π b) ⟨b, rfl⟩ := fun h =>
        hy ⟨y₁ (π a₀) ⟨a₀, rfl⟩, mem_univ _, funext fun q => funext fun ⟨a, ha⟩ => by
          subst ha
          exact h a₀ a⟩
      exact mul_eq_zero_of_left ((congrArg C (unit_entry_of_not hne)).trans (map_zero C)) _
    · change _ = C ((unit K A r).entry fun _ => m) * _
      rw [unit_entry_of fun _ _ => rfl, map_one, one_mul]
      refine Finset.prod_congr rfl fun j _ => congrArg _ (funext fun q => ?_)
      by_cases hq : q ∈ Set.range π
      · simp only [pick, dite_eq_left hq]
      · exact (ht q hq).elim _ _
  refine (le_coeff F (s := (t ^ N).withEntry v) (D := E) Φ fun x =>
    (hv x).trans (congrArg (·.coeff E) (key x))).trans_eq ?_
  rw [F.map_mul, F.map_prod, F.apply_push_unit π hr]

/-- The N-th power of the value at t is at most the number of types times the
factor of the extraction times (|κ| ^ g · M) ^ N. -/
private theorem pow_le_few (F : SpectralPoint K I) [Nonempty A] [Nonempty κ] (π : A → I)
    (t : PartyTensor K I)
    (ht : ∀ q, q ∉ Set.range π → Subsingleton (t.Index q))
    {b : κ → PartyTensor K I} {D : ℕ} (h : t.BorderCoveredBy D b) {M : ℝ}
    (hM : ∀ k, F (b k) ≤ M) (N : ℕ) :
    F t ^ N ≤ ((N : ℝ) + 1) ^ Fintype.card κ * (((N * D : ℕ) : ℝ) + 1) ^ Fintype.card I *
      ((Fintype.card κ : ℝ) ^ F.unitExponent π * M) ^ N := by
  classical
  have hM0 : 0 ≤ M := (F.nonneg _).trans (hM (Classical.arbitrary κ))
  obtain ⟨L₁, hL₁⟩ := h
  set B := (Fintype.card κ : ℝ) ^ F.unitExponent π * M with hB
  let G : (Fin N → κ) → (∀ p, Fin N → t.Index p) → Polynomial K := fun w x =>
    ∏ i, polyApp (b (w i)) (L₁ (w i)) fun p => x p i
  let v : (κ → Fin (N + 1)) → (∀ p, Fin N → t.Index p) → K := fun τ x =>
    (∑ w : {w : Fin N → κ // wordType w = τ}, G w x).coeff (N * D)
  have hsum (x) : (t ^ N).entry x = ∑ τ, v τ x := by
    choose Q hQ using fun i : Fin N =>
      X_pow_dvd_iff.2 fun d hd => (hL₁ (fun p => x p i) d hd.le).trans (ite_eq_right hd.ne)
    simp only [v, ← Polynomial.finsetSum_coeff,
      Fintype.sum_fiberwise (wordType (N := N) (κ := κ)) fun w => G w x]
    rw [show ∑ w : Fin N → κ, G w x = ∏ i : Fin N, ∑ k, polyApp (b k) (L₁ k) fun p => x p i from
      (Fintype.prod_sum (f := fun (i : Fin N) k => polyApp (b k) (L₁ k) fun p => x p i)).symm]
    simp only [polyApp, hQ, Finset.prod_mul_distrib, Finset.prod_const, card_univ,
      Fintype.card_fin, ← pow_mul, mul_comm D N, coeff_X_pow_mul', le_refl, ↓reduceIte,
      Nat.sub_self, coeff_zero_prod]
    change (∏ i, t.entry fun p => x p i) = _
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := (hL₁ (fun p => x p i) D le_rfl).trans (ite_eq_left rfl)
    rw [hQ i, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at hi
    exact hi.symm
  refine (F.map_pow t N ▸ F.le_sum_entry _ v hsum).trans <|
    (Finset.sum_le_card_nsmul _ _ ((((N * D : ℕ) : ℝ) + 1) ^ Fintype.card I * B ^ N) fun
      τ _ => ?_).trans_eq ?_
  · rcases isEmpty_or_nonempty {w : Fin N → κ // wordType w = τ} with he | ⟨⟨w₀, hw₀⟩⟩
    · rw [F.eq_zero fun x => (by
        simp only [v, Finset.univ_eq_empty, Finset.sum_empty, coeff_zero] : v τ x = 0)]
      positivity
    let W := {w : Fin N → κ // wordType w = τ}
    let num := Fintype.equivFin W
    let σ (m : Fin (Fintype.card W)) : Equiv.Perm (Fin N) :=
      Equiv.ofFiberEquiv (f := (num.symm m).val) (g := w₀) fun k => Fintype.equivOfCardEq <| by
        simpa only [Fintype.card_subtype, wordType] using
          congrArg (fun f => (f k).val) ((num.symm m).property.trans hw₀.symm)
    have hv (x) : v τ x =
        (∑ m, ∏ j, polyApp (b (w₀ j)) (L₁ (w₀ j)) fun p => x p ((σ m).symm j)).coeff (N * D) :=
      congrArg (fun P : K[X] => P.coeff (N * D)) <| Fintype.sum_equiv num _ _ fun w =>
        Fintype.prod_equiv (σ (num w)) _ _ fun i => by
          have h : w₀ (σ (num w) i) = w.val i :=
            (Equiv.ofFiberEquiv_map _ i).trans
              (congrFun (congrArg Subtype.val (num.symm_apply_apply w)) i)
          simp only [Equiv.symm_apply_apply]
          rw [h]
    refine (le_type_bound F π t ht (Fintype.card_pos_iff.2 ⟨⟨w₀, hw₀⟩⟩) (fun j => b (w₀ j))
      (fun j => L₁ (w₀ j)) (fun m => (σ m).symm) _ hv).trans ?_
    rw [hB, mul_pow, ← Real.rpow_mul_natCast (by positivity), mul_comm (F.unitExponent π),
      Real.rpow_natCast_mul (by positivity)]
    have := F.unitExponent_nonneg π
    gcongr
    · exact Finset.prod_nonneg fun _ _ => F.nonneg _
    · exact_mod_cast (Fintype.card_subtype_le _).trans_eq (by simp)
    · exact (Finset.prod_le_prod₀ (fun _ _ => F.nonneg _) fun j _ => hM _).trans (by simp)
  · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring

/-- **Paper: Lemma N.3** (sums with few terms, approximate version). If `t` is a sum of
restrictions of the `b k` up to `ε`, every `b k` has value at most `M`, and the legs of `t` outside
the range of `π` are trivial, then `F t ≤ |κ| ^ g · M`, where `g = F.unitExponent π` is the exponent
of the unit tensor on the parties that hold legs. The choice among the terms costs only this
exponent. -/
theorem SpectralPoint.apply_le_of_borderCoveredBy (F : SpectralPoint K I)
    [Nonempty I] [Nonempty κ] (π : A → I) (t : PartyTensor K I)
    (ht : ∀ q, q ∉ Set.range π → Subsingleton (t.Index q))
    {b : κ → PartyTensor K I} {D : ℕ} (h : t.BorderCoveredBy D b) {M : ℝ} (hM : ∀ k, F (b k) ≤ M) :
    F t ≤ (Fintype.card κ : ℝ) ^ F.unitExponent π * M := by
  have hM0 : 0 ≤ M := (F.nonneg _).trans (hM (Classical.arbitrary κ))
  rcases isEmpty_or_nonempty A with hA | hA
  · by_cases h0 : ∀ x, t.entry x = 0
    · rw [F.eq_zero h0]
      positivity
    obtain ⟨x, hx⟩ := not_forall.1 h0
    obtain ⟨L, hL⟩ := h
    obtain ⟨k, y, hy⟩ : ∃ k y, (b k).entry y ≠ 0 := by
      by_contra! hne
      exact hx (by simpa [hne, LocalMap.eval] using (hL x D le_rfl).symm)
    have hsub : Subsingleton (∀ q, t.Index q) :=
      @Pi.instSubsingleton I t.Index fun q => ht q (by simp [Set.range_eq_empty])
    have h1 : F t ≤ 1 :=
      (F.le_card t).trans (by exact_mod_cast Fintype.card_le_one_iff_subsingleton.2 hsub)
    exact h1.trans <| one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by exact_mod_cast Fintype.card_pos) (F.unitExponent_nonneg π))
      ((F.one_le hy).trans (hM k))
  · refine le_of_forall_pow_le_poly_mul_pow (C := ((D : ℝ) + 1) ^ Fintype.card I)
      (Fintype.card κ + Fintype.card I) fun N => (pow_le_few F π t ht h hM N).trans ?_
    have h2 : ((N * D : ℕ) : ℝ) + 1 ≤ ((D : ℝ) + 1) * ((N : ℝ) + 1) := by cast_nlinarith
    rw [pow_add, mul_left_comm (((D : ℝ) + 1) ^ _), ← mul_pow]
    gcongr

end Cslib.PartyTensor
