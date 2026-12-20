/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Weighted

/-!
# Monotonicity and additivity of the weighted price

**[OpenAI2026HamiltonianPermanent, Lemma 11.1, monotonicity].** If `s` is a restriction of
`t` by legwise maps that send each letter to a combination of letters of the same weight, each
sector of a power of `s` is a restriction of the corresponding sector of `t`
(`Cslib.PartyTensor.sector_le_sector`), so the weighted price of `s` is at most that of `t`
(`Cslib.PartyTensor.PricedSpace.weightedPrice_mono`).

**[OpenAI2026HamiltonianPermanent, Lemma 11.1, additivity].** On the product `A B` of two
tensors with letter weights, give the pair of letters `(u, v)` the weight `wt_A(u) + wt_B(v)`
(`Cslib.PartyTensor.mulWt`). The sum of the two weighted prices is a lower bound for
the product price. Conversely, any two real upper bounds on the factors give a real upper
bound on the product by addition. In particular, the product price is the sum when both
factor prices are finite.

* The product of two sectors of the `ℓ`-th powers is a restriction of the sector of the
  `ℓ`-th power of `A B` with the summed weights (`Cslib.PartyTensor.sector_mul_le`); sectors of
  different powers are first brought to a common power by
  `Cslib.PartyTensor.PricedSpace.sector_value_le`
  (`Cslib.PartyTensor.PricedSpace.add_le_weightedPrice_mul`).
* A sector of the `ℓ`-th power of `A B` is covered by the products of a sector of `A` and a
  sector of `B`, one for each weight vector of the `A`-letters
  (`Cslib.PartyTensor.sector_mul_coveredBy`). The weights of words of length `ℓ` over an alphabet
  of size `m` take at most `(ℓ + 1)^m` values (`Cslib.PartyTensor.card_image_wordWeight_le`), so
  the sum rule costs `O(log (ℓ + 1))`, which vanishes per copy
  (`Cslib.PartyTensor.PricedSpace.weightedPrice_mul_le`).

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma 11.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.PartyTensor

variable {K : Type*} {I : Type}

/-- Letter weights on a product: the weights of the two letters add. -/
@[expose] def mulWt [CommSemiring K] (A B : PartyTensor K I) (wtA : ∀ p, A.Index p → ℝ)
    (wtB : ∀ p, B.Index p → ℝ) : ∀ p, (A * B).Index p → ℝ :=
  fun p (u : A.Index p × B.Index p) => wtA p u.fst + wtB p u.snd

open scoped Classical in
/-- A finite superset of word weights for words of length at most `ℓ`. -/
noncomputable def wordWeights {α : Type*} [Fintype α] (f : α → ℝ) (ℓ : ℕ) :
    Finset ℝ :=
  univ.image fun c : α → Fin (ℓ + 1) => ∑ v, ((c v : ℕ) : ℝ) * f v

theorem card_wordWeights_le {α : Type*} [Fintype α] (f : α → ℝ) (ℓ : ℕ) :
    (wordWeights f ℓ).card ≤ (ℓ + 1) ^ Fintype.card α :=
  card_image_le.trans (by simp)

/-- The weight of a word of length at most `ℓ` is one of the `wordWeights`. -/
theorem sum_mem_wordWeights {α : Type*} [Fintype α] (f : α → ℝ) {ℓ : ℕ} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ ℓ) (x : ι → α) : ∑ e, f (x e) ∈ wordWeights f ℓ := by
  classical
  refine mem_image.2 ⟨fun v => ⟨(univ.filter fun e => x e = v).card,
    Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simpa using hι))⟩, mem_univ _, ?_⟩
  simpa only [sum_const, nsmul_eq_mul] using Finset.sum_fiberwise' univ x f

/-- **The weights of words take polynomially many values:** at most `(ℓ + 1)^m` over an alphabet
of size `m`. -/
theorem card_image_wordWeight_le {α : Type*} [Fintype α] (f : α → ℝ) (ℓ : ℕ) :
    ((univ : Finset (Fin ℓ → α)).image fun u => ∑ e, f (u e)).card ≤ (ℓ + 1) ^ Fintype.card α := by
  classical
  exact (card_le_card <| image_subset_iff.2 fun x _ =>
    sum_mem_wordWeights f (by simp) x).trans (card_wordWeights_le f ℓ)

section Semiring

variable [CommSemiring K] [Fintype I] [DecidableEq I]

/-- **Products of sectors** are restrictions of the sector of the product with the summed
weights. -/
theorem sector_mul_le (A B : PartyTensor K I) (wtA : ∀ p, A.Index p → ℝ)
    (wtB : ∀ p, B.Index p → ℝ) (ℓ : ℕ) (a b : I → ℝ) :
    A.sector wtA ℓ a * B.sector wtB ℓ b ≤ (A * B).sector (mulWt A B wtA wtB) ℓ (a + b) := by
  classical
  refine le_of_map (fun p (u : (Fin ℓ → A.Index p) × (Fin ℓ → B.Index p)) =>
      if ∑ e, wtA p (u.1 e) = a p ∧ ∑ e, wtB p (u.2 e) = b p then 1 else 0)
    (fun p (u : (Fin ℓ → A.Index p) × (Fin ℓ → B.Index p)) =>
      (fun e => (u.1 e, u.2 e) : Fin ℓ → A.Index p × B.Index p))
    fun (x : ∀ p, (Fin ℓ → A.Index p) × (Fin ℓ → B.Index p)) => ?_
  change (A.sector wtA ℓ a).entry (fun p => (x p).1) * (B.sector wtB ℓ b).entry (fun p => (x p).2) =
    _ * ((A * B).sector (mulWt A B wtA wtB) ℓ (a + b)).entry _
  simp only [sector, withEntry_entry, Fintype.prod_boole, forall_and]
  by_cases hA : ∀ p, ∑ e, wtA p ((x p).1 e) = a p
  · by_cases hB : ∀ p, ∑ e, wtB p ((x p).2 e) = b p
    · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left ⟨hA, hB⟩, one_mul,
        ite_eq_left fun p => by simp [mulWt, sum_add_distrib, hA p, hB p]]
      change (∏ e, A.entry fun p => (x p).1 e) * (∏ e, B.entry fun p => (x p).2 e) =
        ∏ e, (A.entry fun p => (x p).1 e) * B.entry fun p => (x p).2 e
      rw [prod_mul_distrib]
    · simp [hA, hB]
  · simp [hA]

/-- **Covering a sector of the product.** A sector of the `ℓ`-th power of `A B` is covered by the
products of the sectors of weight `k` of `A` and `c - k` of `B`, over the weight vectors `k` of
the words of `A`. -/
theorem sector_mul_coveredBy (A B : PartyTensor K I) (wtA : ∀ p, A.Index p → ℝ)
    (wtB : ∀ p, B.Index p → ℝ) (ℓ : ℕ) (c : I → ℝ) :
    ((A * B).sector (mulWt A B wtA wtB) ℓ c).CoveredBy
      fun k : Fintype.piFinset (fun p => (univ : Finset (Fin ℓ → A.Index p)).image
        fun u => ∑ e, wtA p (u e)) =>
        A.sector wtA ℓ k.val * B.sector wtB ℓ (c - k.val) := by
  classical
  set R := Fintype.piFinset fun p => (univ : Finset (Fin ℓ → A.Index p)).image
    fun u => ∑ e, wtA p (u e)
  set S := (A * B).sector (mulWt A B wtA wtB) ℓ c
  let ax : (∀ p, S.Index p) → I → ℝ := fun x p =>
    ∑ e, wtA p ((x p : Fin ℓ → A.Index p × B.Index p) e).1
  refine coveredBy_iff.2 ⟨fun k x => if ax x = k.val then S.entry x else 0, fun x => ?_,
    fun k => le_of_entry_eq (fun p (x : Fin ℓ → A.Index p × B.Index p) =>
      ((fun e => (x e).1, fun e => (x e).2) :
        (Fin ℓ → A.Index p) × (Fin ℓ → B.Index p)))
      fun (x : ∀ p, Fin ℓ → A.Index p × B.Index p) => ?_⟩
  · rw [Finset.sum_coe_sort R (fun k => if ax x = k then S.entry x else 0), sum_ite_eq,
      ite_eq_left (Fintype.mem_piFinset.2 fun p => mem_image.2 ⟨_, mem_univ _, rfl⟩)]
  · change (if ax x = k.val then S.entry x else 0) =
      (A.sector wtA ℓ k.val).entry (fun p e => (x p e).1) *
        (B.sector wtB ℓ (c - k.val)).entry (fun p e => (x p e).2)
    simp only [S, sector, withEntry_entry]
    by_cases hk : ax x = k.val
    · have hk' : ∀ p, ∑ e, wtA p (x p e).1 = k.val p := congrFun hk
      have hiff : (∀ p, ∑ e, mulWt A B wtA wtB p (x p e) = c p) ↔
          ∀ p, ∑ e, wtB p (x p e).2 = (c - k.val) p := by
        simp [mulWt, sum_add_distrib, hk', eq_sub_iff_add_eq']
      rw [ite_eq_left hk, ite_eq_left hk', hiff, mul_ite, mul_zero]
      by_cases hB : ∀ p, ∑ e, wtB p (x p e).2 = (c - k.val) p
      · rw [ite_eq_left hB, ite_eq_left hB]
        change (∏ e, (A.entry fun p => (x p e).1) * B.entry fun p => (x p e).2) =
          (∏ e, A.entry fun p => (x p e).1) * ∏ e, B.entry fun p => (x p e).2
        rw [prod_mul_distrib]
      · rw [ite_eq_right hB, ite_eq_right hB]
    · rw [ite_eq_right hk, ite_eq_right fun h => hk (funext h), zero_mul]

/-- **Weight-preserving restrictions of sectors.** If `s` is a restriction of `t` by local maps
sending letters of each weight to combinations of letters of the same weight, each sector of a
power of `s` is a restriction of the sector of the same weight of `t`. -/
theorem sector_le_sector {s t : PartyTensor K I} (wtS : ∀ p, s.Index p → ℝ)
    (wtT : ∀ p, t.Index p → ℝ) (L : LocalMap K t.Index s.Index)
    (hL : L.Computes t.entry s.entry)
    (hw : ∀ p u v, L.matrix p u v ≠ 0 → wtS p u = wtT p v) (ℓ : ℕ) (a : I → ℝ) :
    s.sector wtS ℓ a ≤ t.sector wtT ℓ a := by
  classical
  refine ⟨LocalMap.prod (fun _ : Fin ℓ => L), funext fun (x : ∀ p, Fin ℓ → s.Index p) => ?_⟩
  have hpow := LocalMap.eval_prod (fun _ : Fin ℓ => L) (fun _ => t.entry) x
  rw [hL] at hpow
  simp only [sector, withEntry_entry, LocalMap.eval, LocalMap.prod, Matrix.of_apply,
    HPow.hPow, Pow.pow, prod_entry] at hpow ⊢
  trans ∑ y : ∀ p, Fin ℓ → t.Index p, if ∀ p, ∑ e, wtS p (x p e) = a p then
      (∏ p, ∏ e, L.matrix p (x p e) (y p e)) * ∏ e, t.entry fun p => y p e else 0
  · refine sum_congr rfl fun y _ => ?_
    change (∏ p, ∏ e, L.matrix p (x p e) (y p e)) * _ = _
    by_cases h0 : ∏ p, ∏ e, L.matrix p (x p e) (y p e) = 0
    · simp [h0]
    · have heq (p : I) : ∑ e, wtS p (x p e) = ∑ e, wtT p (y p e) :=
        sum_congr rfl fun e _ => hw p _ _ fun hz =>
          h0 (prod_eq_zero (mem_univ p) (prod_eq_zero (mem_univ e) hz))
      simp [heq]
  · split_ifs <;> simp [hpow]

end Semiring

namespace PricedSpace

variable [Field K] [Fintype I] [DecidableEq I] {X : Type*} [PseudoMetricSpace X]
  (P : PricedSpace K X)

/-- A nonzero sector bounds the price by the weighted price. -/
theorem price_sector_le (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ) {β : ℝ}
    (hβ : P.weightedPrice z t wt ≤ β) {ℓ : ℕ} (a : I → ℝ)
    {x : ∀ p, (t.sector wt ℓ a).Index p} (hx : (t.sector wt ℓ a).entry x ≠ 0) :
    P.price z (t.sector wt ℓ a) ≤ ℓ * β - ∑ p, a p := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have ha : ∀ p, a p = 0 := fun p => by_contra fun hp =>
      hx (by simp [sector, show ¬ ∀ q, (0 : ℝ) = a q from fun h => hp (h p).symm])
    have hle : t.sector wt 0 a ≤ t ^ (0 : ℕ) :=
      le_of_entry_eq (fun _ y => y) fun y => by simp [sector, ha]
    simpa [ha, P.price_pow] using P.price_le_of_le z hle hx
  · have h := EReal.coe_le_coe_iff.1 ((P.le_weightedPrice z t wt hℓ a hx).trans hβ)
    rw [div_le_iff₀ (by exact_mod_cast hℓ : (0 : ℝ) < ℓ)] at h
    linarith

/-- **Additivity of the weighted price, lower bound** [OpenAI2026HamiltonianPermanent,
Lemma 11.1]. -/
theorem add_le_weightedPrice_mul (z : I → X) (A B : PartyTensor K I) (wtA : ∀ p, A.Index p → ℝ)
    (wtB : ∀ p, B.Index p → ℝ) :
    P.weightedPrice z A wtA + P.weightedPrice z B wtB ≤
      P.weightedPrice z (A * B) (mulWt A B wtA wtB) := by
  refine EReal.add_le_of_forall_lt fun α hα β hβ => ?_
  rw [lt_iff_not_ge, P.weightedPrice_le_iff] at hα hβ
  push Not at hα hβ
  obtain ⟨ℓ₁, hℓ₁, a, ⟨x, hx⟩, hα⟩ := hα
  obtain ⟨ℓ₂, hℓ₂, b, ⟨y, hy⟩, hβ⟩ := hβ
  set ℓ := ℓ₂ * ℓ₁
  set a' : I → ℝ := fun p => ℓ₂ * a p
  set b' : I → ℝ := fun p => ℓ₁ * b p
  obtain ⟨⟨x', hx'⟩, hvA⟩ := P.sector_value_le z A wtA hℓ₁ a hx hℓ₂ rfl
  obtain ⟨⟨y', hy'⟩, hvB⟩ := P.sector_value_le z B wtB hℓ₂ b hy hℓ₁ (mul_comm ℓ₁ ℓ₂)
  have hle := sector_mul_le A B wtA wtB ℓ a' b'
  have hprod : (A.sector wtA ℓ a' * B.sector wtB ℓ b').entry (fun p => (x' p, y' p)) ≠ 0 :=
    mul_ne_zero hx' hy'
  obtain ⟨_, w, hw⟩ := (CoveredBy.single hle).exists_entry_ne_zero hprod
  refine (add_le_add (hα.le.trans (EReal.coe_le_coe_iff.2 hvA))
    (hβ.le.trans (EReal.coe_le_coe_iff.2 hvB))).trans ?_
  rw [← EReal.coe_add]
  refine (EReal.coe_le_coe_iff.2 ?_).trans
    (P.le_weightedPrice z (A * B) _ (one_le_mul hℓ₂ hℓ₁) (a' + b') hw)
  have hp := (P.price_mul z hx' hy').symm.trans_le (P.price_le_of_le z hle hprod)
  rw [← add_div, div_le_div_iff_of_pos_right (by exact_mod_cast one_le_mul hℓ₂ hℓ₁ : (0 : ℝ) < ℓ)]
  simp only [Pi.add_apply, sum_add_distrib]
  linarith

/-- **Additivity of the weighted price, upper bound** [OpenAI2026HamiltonianPermanent,
Lemma 11.1]. -/
theorem weightedPrice_mul_le (z : I → X) (A B : PartyTensor K I) (wtA : ∀ p, A.Index p → ℝ)
    (wtB : ∀ p, B.Index p → ℝ) {βA βB : ℝ} (hA : P.weightedPrice z A wtA ≤ βA)
    (hB : P.weightedPrice z B wtB ≤ βB) :
    P.weightedPrice z (A * B) (mulWt A B wtA wtB) ≤ ((βA + βB : ℝ) : EReal) := by
  classical
  refine P.weightedPrice_le_of_forall z _ _ (C := P.scale z * ∑ p, Fintype.card (A.Index p))
    fun ℓ hℓ c ⟨w, hw⟩ => ?_
  set R := Fintype.piFinset fun p => (univ : Finset (Fin ℓ → A.Index p)).image
    fun u => ∑ e, wtA p (u e)
  have hcov := (sector_mul_coveredBy A B wtA wtB ℓ c).reindex (Fintype.equivFin R).symm
  have hprice := P.price_le_of_coveredBy z hcov hw (c := ℓ * (βA + βB) - ∑ p, c p) fun k =>
    or_iff_not_imp_left.2 fun hne => by
      obtain ⟨x, hx⟩ := not_forall.mp hne
      have h1 := P.price_sector_le z A wtA hA _ (left_ne_zero_of_mul hx)
      have h2 := P.price_sector_le z B wtB hB _ (right_ne_zero_of_mul hx)
      rw [P.price_mul z (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)]
      simp only [Pi.sub_apply, sum_sub_distrib] at h2
      linarith
  have hlog : Real.log (Fintype.card R) ≤
      (∑ p, Fintype.card (A.Index p) : ℕ) * Real.log ((ℓ : ℝ) + 1) := by
    obtain ⟨k, -, -⟩ := hcov.exists_entry_ne_zero hw
    rw [← Real.log_pow]
    refine Real.log_le_log (by exact_mod_cast k.pos) ?_
    rw [Fintype.card_coe, Fintype.card_piFinset, ← prod_pow_eq_pow_sum]
    push_cast
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
      exact_mod_cast card_image_wordWeight_le (wtA p) ℓ
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hD := mul_le_mul_of_nonneg_left hlog (P.scale_nonneg z)
  rw [div_le_iff₀ hℓ', add_mul, div_mul_cancel₀ _ hℓ'.ne']
  push_cast at hD ⊢
  nlinarith

/-- **Monotonicity of the weighted price** [OpenAI2026HamiltonianPermanent, Lemma 11.1]: under
legwise maps preserving the weights of letters. -/
theorem weightedPrice_mono (z : I → X) {s t : PartyTensor K I} (wtS : ∀ p, s.Index p → ℝ)
    (wtT : ∀ p, t.Index p → ℝ) (L : LocalMap K t.Index s.Index)
    (hL : L.Computes t.entry s.entry)
    (hw : ∀ p u v, L.matrix p u v ≠ 0 → wtS p u = wtT p v) :
    P.weightedPrice z s wtS ≤ P.weightedPrice z t wtT := by
  refine (P.weightedPrice_le_iff ..).mpr fun ℓ hℓ a ⟨x, hx⟩ => ?_
  have hle := sector_le_sector wtS wtT L hL hw ℓ a
  obtain ⟨_, y, hy⟩ := (CoveredBy.single hle).exists_entry_ne_zero hx
  exact (EReal.coe_le_coe_iff.2 <| div_le_div_of_nonneg_right
    (add_le_add (P.price_le_of_le z hle hx) le_rfl) (Nat.cast_nonneg _)).trans
    (P.le_weightedPrice z t wtT hℓ a hy)

end PricedSpace

end Cslib.PartyTensor
