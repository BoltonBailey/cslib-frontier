/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.EntryChoices
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.PolynomialBranch

/-!
# Local evaluation for Cartier matrix-entry choices

This step of Section 18 of [OpenAI2026HamiltonianPermanent] replaces the Laurent
support sum in one torus summand by one evaluation of each ordinary equation.
After the box check, the Laurent shift and inverse character combine into
nonnegative exponents bounded by the number of units of the auxiliary field.

## Main definitions

* `EntryInBox` checks the shifted support box.
* `polynomialEntryThreshold` computes the threshold for `PolynomialEntryChoices`.

## Main results

* `entryInBox_iff` expresses the box test as coordinate bounds.
* `polynomialEntryThreshold_eq` identifies the ordinary and Laurent thresholds.
* `polynomialEntryChoicesEquiv` preserves the torus point and digit in both directions.
-/

public section

namespace Cslib.CartierRow

open AddMonoidAlgebra Finset MvPolynomial Cslib.ForMathlib.FiniteField
open Cslib.ForMathlib.FiniteField.Laurent

variable {k F σ : Type*} [Field k] [Field F] [Fintype σ]

private def torusCharacter (z : σ → Fˣ) : Multiplicative (σ → ℤ) →* F where
  toFun a := torusMonomial z a.toAdd
  map_one' := by simp [torusMonomial]
  map_mul' a b := torusMonomial_add z a.toAdd b.toAdd

private noncomputable def evaluateTorus (φ : k →+* F) (z : σ → Fˣ) :
    AddMonoidAlgebra k (σ → ℤ) →+* F :=
  AddMonoidAlgebra.liftNCRingHom φ (torusCharacter z) (fun _ _ => Commute.all _ _)

private theorem evaluateTorus_single (φ : k →+* F) (z : σ → Fˣ) (m : σ → ℤ) (a : k) :
    evaluateTorus φ z (single m a) = φ a * torusMonomial z m :=
  AddMonoidAlgebra.liftNCRingHom_single ..

private theorem evaluateTorus_eq (φ : k →+* F) (z : σ → Fˣ)
    (V : AddMonoidAlgebra k (σ → ℤ)) :
    evaluateTorus φ z V =
      torusEval (V.coeff.mapRange φ (map_zero φ)) z := by
  change evaluateTorus φ z V =
    (V.coeff.mapRange φ (map_zero φ)).sum (fun m c => c * torusMonomial z m)
  rw [Finsupp.sum_mapRange_index (fun m => zero_mul (torusMonomial z m))]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single V]
  simp only [map_finsuppSum, evaluateTorus_single]

private theorem evaluateTorus_polynomialAmbient (φ : k →+* F) (z : σ → Fˣ)
    (g : MvPolynomial σ k) :
    evaluateTorus φ z (polynomialAmbient g) = eval₂Hom φ (fun i => (z i : F)) g := by
  classical
  refine DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := (evaluateTorus φ z).comp polynomialAmbient)
    (g := eval₂Hom φ (fun i => (z i : F))) ?_ ?_) g
  · intro a
    rw [RingHom.comp_apply, eval₂Hom_C, ← monomial_zero', polynomialAmbient_monomial,
      evaluateTorus_single]
    simp [torusMonomial]
  · intro i
    rw [RingHom.comp_apply, eval₂Hom_X']
    rw [MvPolynomial.X, polynomialAmbient_monomial, evaluateTorus_single]
    simp only [torusMonomial, map_one, one_mul]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Finsupp.single_eq_of_ne hji]
    · simp

private theorem torusMonomial_sub_eq_prod_pow
    (z : σ → Fˣ) (a j : σ → ℤ) (h : ∀ l,
      0 ≤ j l - a l ∧ (j l - a l).toNat ≤ Nat.card Fˣ) :
    torusMonomial z (a - j) =
      ∏ l, (z l : F) ^ (Nat.card Fˣ - (j l - a l).toNat) := by
  apply Finset.prod_congr rfl
  intro l _
  obtain ⟨hpos, hle⟩ := h l
  have hj : ((j l - a l).toNat : ℤ) = j l - a l := Int.toNat_of_nonneg hpos
  have hN : (z l : Fˣ) ^ Nat.card Fˣ = 1 := pow_card_eq_one'
  have hw : ((Nat.card Fˣ - (j l - a l).toNat : ℕ) : ℤ) =
      (Nat.card Fˣ : ℤ) + (a l - j l) := by rw [Int.ofNat_sub hle, hj]; ring
  change ((z l ^ (a l - j l) : Fˣ) : F) = _
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hw, zpow_add, zpow_natCast, hN, one_mul]

variable [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- The integer Fourier query belongs to the shifted support box. -/
def EntryInBox (q S : ℕ) (f μ : Option ι → ℤ) (target : Option ι → ℤ) : Prop :=
  InTranslatedBox ((q - 1) * S) f (readExponent q (target - μ))

omit [Fintype ι] [DecidableEq ι] in
/-- The support box is checked independently along each exponent coordinate. -/
theorem entryInBox_iff (q S : ℕ) (f μ target : Option ι → ℤ) :
    EntryInBox q S f μ target ↔
      ∀ l, f l ≤ readExponent q (target - μ) l ∧
        readExponent q (target - μ) l ≤ f l + ((q - 1) * S : ℕ) :=
  Iff.rfl

instance (q S : ℕ) (f μ target : Option ι → ℤ) : Decidable (EntryInBox q S f μ target) :=
  inferInstanceAs (Decidable (InTranslatedBox ((q - 1) * S) f (readExponent q (target - μ))))

/-- One accepted summand threshold, computed from the ordinary equations,
their product, and a product of powers of the supplied torus point. -/
@[expose] noncomputable def polynomialEntryThreshold (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (g : ι → MvPolynomial (Option ι) k) (μ : Option ι → ℤ) (i j : Index ι β H)
    (z : Option ι → (EvaluationField k p ((p ^ u - 1) * S))ˣ) : ℕ :=
  let q := p ^ u
  let W := (q - 1) * S
  let F := EvaluationField k p W
  let N := Nat.card Fˣ
  let query := readExponent q (j.1.val - μ)
  if EntryInBox q S i.1.val μ j.1.val then
    (extendCoordinate W (B.coord j.2)
      (((N : F)⁻¹ ^ Fintype.card (Option ι)) *
        (algebraMap k F (B i.2) *
          (∏ l, eval₂Hom (algebraMap k F) (fun l => (z l : F)) (g l)) ^ (q - 1) *
          (∏ l, (z l : F) ^ (N - (query l - i.1.val l).toNat))))).val
  else 0

/-- Each Laurent-support summand used by the original entry-choice construction
agrees with the threshold computed by evaluating the ordinary equations. -/
theorem polynomialEntryThreshold_eq (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (g : ι → MvPolynomial (Option ι) k) (μ : Option ι → ℤ) (i j : Index ι β H)
    (z : Option ι → (EvaluationField k p ((p ^ u - 1) * S))ˣ) :
    polynomialEntryThreshold B u S H g μ i j z =
      let W := (p ^ u - 1) * S
      let G := polynomialAmbient (∏ l, g l)
      if EntryInBox (p ^ u) S i.1.val μ j.1.val then
        (FiniteField.torusWeight p (extendCoordinate W (B.coord j.2)) (algebraMap k _ 1)
          (extendCoeffs W (single i.1.val (B i.2) * G ^ (p ^ u - 1)).coeff)
          (readExponent (p ^ u) (j.1.val - μ)) z).val else 0 := by
  classical
  let q := p ^ u
  let W := (q - 1) * S
  let F := EvaluationField k p W
  let N := Nat.card Fˣ
  let θ := readExponent q (j.1.val - μ)
  let G := polynomialAmbient (∏ l, g l)
  let V := single i.1.val (B i.2) * G ^ (q - 1)
  change _ = if EntryInBox q S i.1.val μ j.1.val then
    (FiniteField.torusWeight p (extendCoordinate W (B.coord j.2)) (algebraMap k F 1)
      (extendCoeffs W V.coeff) θ z).val else 0
  by_cases h : EntryInBox q S i.1.val μ j.1.val
  · rw [polynomialEntryThreshold, ite_eq_left h, ite_eq_left h]
    have hpow : torusMonomial z (i.1.val - θ) =
        ∏ l, (z l : F) ^ (N - (θ l - i.1.val l).toNat) := by
      apply torusMonomial_sub_eq_prod_pow
      intro l
      have hW : W < N := by
        rw [show N = _ from Nat.card_units F]
        exact (evaluationField_card_bounds k p W).1
      obtain ⟨hl, hu⟩ := h l
      change i.1.val l ≤ θ l at hl
      change θ l ≤ i.1.val l + (W : ℤ) at hu
      change 0 ≤ θ l - i.1.val l ∧ (θ l - i.1.val l).toNat ≤ N
      exact ⟨by omega, by omega⟩
    have hmore : torusEval (extendCoeffs W V.coeff) z =
        (algebraMap k F (B i.2) * torusMonomial z i.1.val) *
          (∏ l, eval₂Hom (algebraMap k F) (fun l => (z l : F)) (g l)) ^ (q - 1) := by
      rw [show extendCoeffs W V.coeff = V.coeff.mapRange (algebraMap k F) (map_zero _) by rfl,
        ← evaluateTorus_eq, show V = single i.1.val (B i.2) * G ^ (q - 1) from rfl,
        map_mul, map_pow, evaluateTorus_single, show G = polynomialAmbient (∏ l, g l) from rfl,
        evaluateTorus_polynomialAmbient, map_prod]
    rw [FiniteField.torusWeight, map_one, one_mul, hmore]
    congr 2
    have hn : (N : F) = -1 := by
      let := Fintype.ofFinite F
      simp [N, Nat.card_eq_fintype_card, Fintype.card_units, Nat.cast_sub Fintype.card_pos]
    rw [← hpow, sub_eq_add_neg, torusMonomial_add, hn, inv_neg, inv_one]
    ring
  · rw [polynomialEntryThreshold, ite_eq_right h, ite_eq_right h]

/-- One accepted entry path with an ordinary-polynomial evaluation in its threshold. -/
abbrev PolynomialEntryChoices (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (g : ι → MvPolynomial (Option ι) k) (μ : Option ι → ℤ) (i j : Index ι β H) :=
  Σ z : Option ι → (EvaluationField k p ((p ^ u - 1) * S))ˣ,
    {r : Fin (2 ^ Nat.clog 2 p) // r.val < polynomialEntryThreshold B u S H g μ i j z}

/-- The ordinary-polynomial evaluator preserves each accepting torus and comparison
choice of the original matrix entry. -/
@[expose] noncomputable def polynomialEntryChoicesEquiv
    (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (g : ι → MvPolynomial (Option ι) k) (μ : Option ι → ℤ) (i j : Index ι β H) :
    MatrixEntryChoices B u S H (polynomialAmbient (∏ l, g l)) μ i j ≃
      PolynomialEntryChoices B u S H g μ i j :=
  Equiv.sigmaCongrRight fun z => Equiv.subtypeEquivRight fun r => by
    rw [polynomialEntryThreshold_eq]
    rfl

end Cslib.CartierRow
