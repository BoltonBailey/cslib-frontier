/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AdjoinRoot

/-!
# All-Alphabet MacWilliams Duality and Krawtchouk Weight Transforms

This module defines zero-`Real` Hamming weight and distance, dot-product orthogonal dual codes,
weight counts, homogeneous bivariate weight enumerators in `ℤ[X, Y]`, and integer `q`-ary
Krawtchouk polynomial values, and establishes MacWilliams duality over arbitrary finite fields
`F` (prime or extension).

## Main definitions

* `Cslib.Code.MacWilliamsGleason.vecHammingWeight`: computable Hamming weight on `Fin n → α`.
* `Cslib.Code.MacWilliamsGleason.vecHammingDist`: computable Hamming distance on `Fin n → α`.
* `Cslib.Code.MacWilliamsGleason.orthoDualCode`: dot-product orthogonal dual `C^⊥` of a linear code.
* `Cslib.Code.MacWilliamsGleason.weightCount`: number `A_w(C)` of codewords of weight `w`.
* `Cslib.Code.MacWilliamsGleason.homWeightEnum`: homogeneous weight enumerator in `ℤ[X, Y]`.
* `Cslib.Code.MacWilliamsGleason.krawtchoukInt`: integer `q`-ary Krawtchouk polynomial value.

## Main results

* `Cslib.Code.MacWilliamsGleason.finrank_add_finrank_orthoDualCode_and_bidual`: dimension
  complementarity `finrank F C + finrank F (orthoDualCode C) = n` and biduality
  `orthoDualCode (orthoDualCode C) = C`.
* `Cslib.Code.MacWilliamsGleason.macwilliams_homWeightEnum`: all-finite-field homogeneous
  MacWilliams identity `|C| · W_{C^⊥}(X, Y) = W_C(X + (q - 1)Y, X - Y)` in `ℤ[X, Y]`.
* `Cslib.Code.MacWilliamsGleason.macwilliams_weightCount_krawtchouk`: coefficientwise Krawtchouk
  duality `|C| · A_k(C^⊥) = ∑_{w=0}^n A_w(C) K_k(w; n, q)` in `ℤ`.

## Implementation notes

To avoid importing `Real` or `Complex` (enforced by `assert_not_exists Real`), the Fourier transform
over a finite field `F` of characteristic `p` is carried out algebraically in the quotient ring
`AdjoinRoot (∑_{a < p} X^a : ℤ[X])`, where the canonical root `ζ` has order `p`, satisfies
`∑_{a : ZMod p} ζ^a = 0`, and admits an injective `algebraMap ℤ _` back to `ℤ[X, Y]`.

## References

* [F. J. MacWilliams, *A theorem on the distribution of weights in a systematic code*]
  [MacWilliams1963].
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977].
-/

assert_not_exists Real

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset

universe u

/-! ### Zero-`Real` Hamming weight, distance, dual codes, Krawtchouk, & weight enumerator -/

/-- Computable Hamming weight of a word in `Fin n → α`. -/
@[expose] def vecHammingWeight {α : Type u} [Zero α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) : ℕ :=
  (univ.filter fun i : Fin n => x i ≠ 0).card

/-- Computable Hamming distance between two words in `Fin n → α`. -/
@[expose] def vecHammingDist {α : Type u} [DecidableEq α] {n : ℕ} (x y : Fin n → α) : ℕ :=
  (univ.filter fun i : Fin n => x i ≠ y i).card

/-- Dot-product orthogonal dual `C^⊥ = {y | ∀ c ∈ C, c ⬝ᵥ y = 0}` of a linear code `C`. -/
@[expose] def orthoDualCode {F : Type u} [CommRing F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {y | ∀ c ∈ C, dotProduct c y = 0}
  zero_mem' c _ := dotProduct_zero c
  add_mem' ha hb c hc := by rw [dotProduct_add, ha c hc, hb c hc, add_zero]
  smul_mem' r _ ha c hc := by rw [dotProduct_smul, ha c hc, smul_zero]

/-- Number `A_w(C)` of codewords of Hamming weight `w` in a finite linear code `C`. -/
@[expose] def weightCount {F : Type u} [CommRing F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] (w : ℕ) : ℕ :=
  (univ.filter fun c : Fin n → F => c ∈ C ∧ vecHammingWeight c = w).card

/-- Homogeneous bivariate weight enumerator `W_C(X, Y) = ∑_{w=0}^n A_w(C) X^{n - w} Y^w ∈ ℤ[X, Y]`
(`X = MvPolynomial.X 0`, `Y = MvPolynomial.X 1`). -/
@[expose] noncomputable def homWeightEnum {F : Type u} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] : MvPolynomial (Fin 2) ℤ :=
  ∑ w ∈ range (n + 1),
    MvPolynomial.C (weightCount C w : ℤ) *
      MvPolynomial.X 0 ^ (n - w) * MvPolynomial.X 1 ^ w

/-- Integer `q`-ary Krawtchouk value
`K_k(w; n, q) = ∑_{j=0}^k (-1)^j (q - 1)^{k - j} C(w, j) C(n - w, k - j)`. -/
@[expose] def krawtchoukInt (q n k w : ℕ) : ℤ :=
  ∑ j ∈ range (k + 1),
    (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (k - j) *
      (w.choose j : ℤ) * ((n - w).choose (k - j) : ℤ)

/-- A word has Hamming weight `0` if and only if it is the zero word. -/
theorem vecHammingWeight_eq_zero_iff {α : Type*} [Zero α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) : vecHammingWeight x = 0 ↔ x = 0 := by
  simp [vecHammingWeight, Finset.filter_eq_empty_iff, funext_iff]

/-- The Hamming weight of a word of length `n` is at most `n`. -/
private theorem vecHammingWeight_le {α : Type*} [Zero α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) : vecHammingWeight x ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

section WeightCountLemmas

variable {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- Every linear code contains exactly one codeword of Hamming weight `0` (namely `0`). -/
theorem weightCount_zero (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    weightCount C 0 = 1 :=
  Finset.card_eq_one.mpr ⟨0, Finset.ext fun c => by
    simp only [mem_filter, mem_univ, true_and, mem_singleton, vecHammingWeight_eq_zero_iff]
    exact ⟨And.right, fun h => ⟨h ▸ C.zero_mem, h⟩⟩⟩

/-- No codeword in a length-`n` code has Hamming weight strictly exceeding `n`. -/
theorem weightCount_eq_zero_of_gt (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    {w : ℕ} (hw : n < w) : weightCount C w = 0 :=
  card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun c _ ⟨_, hcw⟩ =>
    (vecHammingWeight_le c).not_gt (hcw ▸ hw)

/-- Equal linear codes have identical homogeneous weight enumerators regardless of
`DecidablePred` instances. -/
theorem homWeightEnum_congr {C D : Submodule F (Fin n → F)}
    [DecidablePred (· ∈ C)] [DecidablePred (· ∈ D)] (hCD : C = D) :
    homWeightEnum C = homWeightEnum D := by
  subst hCD
  congr!

end WeightCountLemmas

/-! ### Biduality and dimension complementarity -/

section DualPairing

variable {F : Type u} [Field F] {n : ℕ}

private def dotDual : (Fin n → F) →ₗ[F] Module.Dual F (Fin n → F) where
  toFun y :=
    { toFun := fun x => dotProduct x y
      map_add' := fun a b => add_dotProduct a b y
      map_smul' := fun r a => by simp [smul_dotProduct] }
  map_add' y₁ y₂ := LinearMap.ext fun x => dotProduct_add x y₁ y₂
  map_smul' r y := LinearMap.ext fun x => by simp [dotProduct_smul]

private def dualPairing (C : Submodule F (Fin n → F)) : (Fin n → F) →ₗ[F] Module.Dual F C :=
  (LinearMap.dualMap C.subtype).comp dotDual

private theorem ker_dualPairing (C : Submodule F (Fin n → F)) :
    LinearMap.ker (dualPairing C) = orthoDualCode C :=
  Submodule.ext fun _ => ⟨fun hy c hc => LinearMap.congr_fun hy ⟨c, hc⟩,
    fun hy => LinearMap.ext fun c => hy c.val c.property⟩

private theorem surjective_dualPairing (C : Submodule F (Fin n → F)) :
    Function.Surjective (dualPairing C) := fun f => by
  classical
  obtain ⟨g, hg⟩ := f.exists_extend
  refine ⟨fun i => g (Pi.single i 1), hg ▸ congr_arg (LinearMap.dualMap C.subtype) ?_⟩
  exact LinearMap.pi_ext fun i x => by
    rw [← mul_one x, ← smul_eq_mul, Pi.single_smul, map_smul, smul_eq_mul]
    simp [dotDual, single_dotProduct]

private theorem finrank_add_orthoDualCode (C : Submodule F (Fin n → F)) :
    Module.finrank F C + Module.finrank F (orthoDualCode C) = n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (dualPairing C)
  rw [LinearMap.range_eq_top.mpr (surjective_dualPairing C), ker_dualPairing, finrank_top,
    Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrn
  exact hrn

/-- Dimension complementarity and biduality for orthogonal dual codes over every field `F`. -/
theorem finrank_add_finrank_orthoDualCode_and_bidual (C : Submodule F (Fin n → F)) :
    Module.finrank F C + Module.finrank F (orthoDualCode C) = n ∧
    orthoDualCode (orthoDualCode C) = C := by
  have h1 := finrank_add_orthoDualCode C
  have h2 := finrank_add_orthoDualCode (orthoDualCode C)
  exact ⟨h1, (Submodule.eq_of_le_of_finrank_eq
    (fun c hc y hy => dotProduct_comm c y ▸ hy c hc) (by omega)).symm⟩

end DualPairing

/-! ### MacWilliams (1963) exact duality over every finite field `F` (`|F| = q = p^f`) -/

private noncomputable def cycPoly (p : ℕ) : Polynomial ℤ :=
  ∑ a ∈ range p, Polynomial.X ^ a

private noncomputable abbrev cycRing (p : ℕ) : Type :=
  AdjoinRoot (cycPoly p)

private noncomputable abbrev cycRoot (p : ℕ) : cycRing p :=
  AdjoinRoot.root (cycPoly p)

private theorem cycRoot_sum_zero (p : ℕ) :
    ∑ a ∈ range p, (cycRoot p) ^ a = 0 := by
  have hr : Polynomial.eval₂ (AdjoinRoot.of (cycPoly p)) (cycRoot p)
      (∑ a ∈ range p, Polynomial.X ^ a) = 0 := AdjoinRoot.eval₂_root (cycPoly p)
  simpa only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow] using hr

private theorem cycRoot_pow_eq_one (p : ℕ) :
    (cycRoot p) ^ p = 1 :=
  sub_eq_zero.mp <| (mul_geom_sum (cycRoot p) p).symm.trans (by rw [cycRoot_sum_zero, mul_zero])

private theorem cycRoot_pow_mod (p m : ℕ) :
    (cycRoot p) ^ (m % p) = (cycRoot p) ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m p]
  rw [pow_add, pow_mul, cycRoot_pow_eq_one p, one_pow, one_mul]

private theorem cycRoot_zmod_sum {p : ℕ} [NeZero p] :
    ∑ a : ZMod p, (cycRoot p) ^ a.val = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  change ∑ a : Fin (k + 1), (cycRoot (k + 1)) ^ a.val = 0
  rw [Fin.sum_univ_eq_sum_range, cycRoot_sum_zero]

private theorem cycAdjoin_intCast_injective {p : ℕ} (hp : 2 ≤ p) :
    Function.Injective (algebraMap ℤ (cycRing p)) := by
  have hc1 : (cycPoly p).coeff 1 ≠ 0 := by
    simp [cycPoly, Polynomial.coeff_X_pow, show 1 < p by omega]
  have hdeg : 1 ≤ (cycPoly p).natDegree := Polynomial.le_natDegree_of_ne_zero hc1
  rw [injective_iff_map_eq_zero]
  intro m hm
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp hm
  rw [Polynomial.algebraMap_eq] at hq
  by_contra hm0
  have hq0 : q ≠ 0 := fun h => hm0 (Polynomial.C_eq_zero.mp (by simpa [h] using hq))
  have := Polynomial.natDegree_mul (p := cycPoly p)
    (fun h => hc1 (by rw [h, Polynomial.coeff_zero])) hq0
  rw [← hq, Polynomial.natDegree_C] at this
  omega

@[instance_reducible]
private def charPrimeAlgebra {F : Type u} [Field F] (p : ℕ) [CharP F p] : Algebra (ZMod p) F :=
  (ZMod.castHom (dvd_refl p) F).toAlgebra

attribute [local instance] charPrimeAlgebra in
private theorem exists_addMonoidHom_one_ne_zero {F : Type u} [Field F] (p : ℕ) [CharP F p]
    [Fact (Nat.Prime p)] : ∃ τ : F →+ ZMod p, τ 1 ≠ 0 := by
  obtain ⟨g, hg⟩ := (Algebra.linearMap (ZMod p) F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap (ZMod p) F).injective)
  have hg1 : g 1 = 1 := by simpa using LinearMap.congr_fun hg 1
  exact ⟨g.toAddMonoidHom, by simp [hg1]⟩

private theorem sum_cycRoot_addMonoidHom_eq_zero {p : ℕ} [Fact (Nat.Prime p)] [NeZero p]
    {V : Type*} [AddCommGroup V] [Fintype V]
    (ψ : V →+ ZMod p) (v₀ : V) (hv₀ : ψ v₀ ≠ 0) :
    ∑ v : V, (cycRoot p) ^ (ψ v).val = 0 := by
  classical
  have hfib (a : ZMod p) :
      (∑ v ∈ univ.filter (ψ · = a), (cycRoot p) ^ (ψ v).val) =
        ((univ.filter (ψ · = 0)).card : cycRing p) * (cycRoot p) ^ a.val := by
    let w : V := (a * (ψ v₀)⁻¹).val • v₀
    have hw : ψ w = a := by simp [w, inv_mul_cancel_right₀ hv₀]
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_nbij (· - w) (fun v hv => by simp_all)
      (sub_left_injective.injOn)
      (fun u hu => ⟨u + w, by simp_all, add_sub_cancel_right u w⟩)
      (fun v hv => by simp [(mem_filter.mp hv).2])
  rw [← sum_fiberwise_of_maps_to (t := univ) (fun _ _ => mem_univ (ψ _)),
    sum_congr rfl fun a _ => hfib a, ← mul_sum, cycRoot_zmod_sum, mul_zero]

private theorem prod_ite_eq_pow_vecHammingWeight {α R : Type*} [Zero α] [DecidableEq α]
    [CommSemiring R] {n : ℕ} (x : Fin n → α) (A B : R) :
    (∏ i : Fin n, if x i = 0 then A else B) =
      A ^ (n - vecHammingWeight x) * B ^ vecHammingWeight x := by
  have hcard := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (x · = 0)
  simp only [card_univ, Fintype.card_fin] at hcard
  rw [Finset.prod_ite, prod_const, prod_const, vecHammingWeight]
  simp only [ne_eq]
  congr 2
  omega

section MacWilliamsTransform

variable {F : Type u} [Field F] [Fintype F] {n : ℕ}

/-- Character orthogonality for a linear code `C`: `∑ c ∈ C, ζ^{τ(c · y)} = |C|` if `y ∈ C^⊥`,
else `0`. -/
private theorem macwilliams_char_dual (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] [DecidablePred (· ∈ orthoDualCode C)] {p : ℕ} [Fact (Nat.Prime p)]
    [NeZero p] (τ : F →+ ZMod p) (hτ1 : τ 1 ≠ 0) (y : Fin n → F) :
    (∑ c : C, (cycRoot p) ^ (τ (dotProduct c.val y)).val) =
      if y ∈ orthoDualCode C then (Fintype.card C : cycRing p) else 0 := by
  by_cases hy : y ∈ orthoDualCode C
  · simp [hy, show ∀ c : C, dotProduct c.val y = 0 from fun c => hy c.val c.property]
  · rw [ite_eq_right hy]
    have ⟨c₀, hc₀⟩ : ∃ c₀ : C, dotProduct c₀.val y ≠ 0 := by
      by_contra! hall
      exact hy fun c hc => hall ⟨c, hc⟩
    exact sum_cycRoot_addMonoidHom_eq_zero
      ⟨⟨fun c : C => τ (dotProduct c.val y), by simp⟩, fun a b => by simp [add_dotProduct]⟩
      ((dotProduct c₀.val y)⁻¹ • c₀) (by simpa [smul_dotProduct, inv_mul_cancel₀ hc₀] using hτ1)

variable [DecidableEq F]

private theorem sum_code_monomials_eq_eval₂ (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    {R : Type*} [CommRing R] [Algebra ℤ R] (a b : MvPolynomial (Fin 2) ℤ) :
    (∑ c : C, MvPolynomial.map (algebraMap ℤ R) a ^ (n - vecHammingWeight c.val) *
        MvPolynomial.map (algebraMap ℤ R) b ^ vecHammingWeight c.val) =
      MvPolynomial.map (algebraMap ℤ R) (MvPolynomial.aeval ![a, b] (homWeightEnum C)) := by
  rw [(Finset.sum_subtype (univ.filter (· ∈ C)) (by simp)
      (fun c => MvPolynomial.map (algebraMap ℤ R) a ^ (n - vecHammingWeight c) *
        MvPolynomial.map (algebraMap ℤ R) b ^ vecHammingWeight c)).symm,
    ← Finset.sum_fiberwise_of_maps_to (g := vecHammingWeight) (t := range (n + 1))
      (fun c _ => mem_range.mpr (Nat.lt_succ_of_le (vecHammingWeight_le c))),
    homWeightEnum, map_sum, map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Finset.filter_filter, sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2.2],
    sum_const, nsmul_eq_mul]
  simp [weightCount, mul_assoc]

/-- Single-coordinate character sum over a finite field `F` in the cyclotomic polynomial ring
`(cycRing p)[X, Y]`. -/
private theorem macwilliams_coord_sum {p : ℕ} [Fact (Nat.Prime p)] [NeZero p]
    (τ : F →+ ZMod p) (hτ1 : τ 1 ≠ 0) (x : F) :
    (∑ b : F, ((cycRoot p) ^ (τ (x * b)).val) •
      (if b = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) (cycRing p))
        else MvPolynomial.X 1)) =
      if x = 0 then
        MvPolynomial.X 0 + MvPolynomial.C ((Fintype.card F : cycRing p) - 1) * MvPolynomial.X 1
      else MvPolynomial.X 0 - MvPolynomial.X 1 := by
  rw [← add_sum_erase univ _ (mem_univ (0 : F)),
    sum_congr rfl fun b hb => by rw [ite_eq_right (mem_erase.mp hb).1], ← sum_smul]
  simp only [mul_zero, map_zero, ZMod.val_zero, pow_zero, one_smul, ↓reduceIte]
  split_ifs with hx
  · simp [hx, card_erase_of_mem, Nat.cast_sub Fintype.card_pos, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]
  · have h0 := sum_cycRoot_addMonoidHom_eq_zero (τ.comp (AddMonoidHom.mulLeft x)) x⁻¹
      (by simpa [mul_inv_cancel₀ hx] using hτ1)
    rw [← add_sum_erase univ _ (mem_univ (0 : F))] at h0
    have hrest : ∑ b ∈ univ.erase (0 : F), (cycRoot p) ^ (τ (x * b)).val = -1 :=
      eq_neg_of_add_eq_zero_right (by simpa using h0)
    rw [hrest, neg_one_smul, sub_eq_add_neg]

/-- Single-codeword Fourier transform in `cycRing p`: summing
`ζ^{τ(c · y)} X^{n - wt(y)} Y^{wt(y)}` over all `y : Fin n → F` factors coordinatewise into
`(X + (q - 1)Y)^{n - wt(c)} (X - Y)^{wt(c)}`. -/
private theorem macwilliams_char_transform {p : ℕ} [Fact (Nat.Prime p)] [NeZero p]
    (τ : F →+ ZMod p) (hτ1 : τ 1 ≠ 0) (c : Fin n → F) :
    (∑ y : Fin n → F, ((cycRoot p) ^ (τ (dotProduct c y)).val) •
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (cycRing p)) ^ (n - vecHammingWeight y) *
        MvPolynomial.X 1 ^ vecHammingWeight y)) =
      (MvPolynomial.X 0 + MvPolynomial.C ((Fintype.card F : cycRing p) - 1) * MvPolynomial.X 1) ^
          (n - vecHammingWeight c) *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ vecHammingWeight c := by
  let R := cycRing p
  let X0 : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  have hdot (y : Fin n → F) :
      (cycRoot p) ^ (τ (dotProduct c y)).val = ∏ i : Fin n, (cycRoot p) ^ (τ (c i * y i)).val := by
    rw [dotProduct, map_sum, Finset.prod_pow_eq_pow_sum,
      ← cycRoot_pow_mod p (∑ i : Fin n, (τ (c i * y i)).val), ← ZMod.val_natCast]
    simp
  calc _ = ∑ y : Fin n → F, ∏ i : Fin n,
          ((cycRoot p) ^ (τ (c i * y i)).val) • (if y i = 0 then X0 else X1) :=
        sum_congr rfl fun y _ => by
          rw [prod_smul, hdot y, prod_ite_eq_pow_vecHammingWeight y X0 X1]
    _ = ∏ i : Fin n, ∑ b : F, ((cycRoot p) ^ (τ (c i * b)).val) • (if b = 0 then X0 else X1) :=
        (Fintype.prod_sum fun (i : Fin n) (b : F) =>
          ((cycRoot p) ^ (τ (c i * b)).val) • (if b = 0 then X0 else X1)).symm
    _ = ∏ i : Fin n, if c i = 0 then X0 + MvPolynomial.C ((Fintype.card F : R) - 1) * X1
          else X0 - X1 :=
        prod_congr rfl fun i _ => macwilliams_coord_sum τ hτ1 (c i)
    _ = _ := prod_ite_eq_pow_vecHammingWeight c _ _

/-- MacWilliams homogeneous weight-enumerator identity (MacWilliams 1963): for every finite field
`F` of cardinality `q = Fintype.card F` and every linear code `C : Submodule F (Fin n → F)`,
`|C| · W_{C^⊥}(X, Y) = W_C(X + (q - 1) Y, X - Y)` in `ℤ[X, Y]`. -/
theorem macwilliams_homWeightEnum (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] [DecidablePred (· ∈ orthoDualCode C)] :
    MvPolynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
        homWeightEnum (orthoDualCode C) =
      MvPolynomial.aeval
        ![MvPolynomial.X 0 + MvPolynomial.C ((Fintype.card F : ℤ) - 1) * MvPolynomial.X 1,
          MvPolynomial.X 0 - MvPolynomial.X 1]
        (homWeightEnum C) := by
  let p := ringChar F
  have : CharP F p := ringChar.charP F
  have hp : Nat.Prime p := CharP.char_is_prime F p
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨τ, hτ1⟩ := exists_addMonoidHom_one_ne_zero (F := F) p
  let R := cycRing p
  let X0 : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  have hswap :
      (∑ c : C,
          (X0 + MvPolynomial.C ((Fintype.card F : R) - 1) * X1) ^ (n - vecHammingWeight c.val) *
            (X0 - X1) ^ vecHammingWeight c.val) =
        MvPolynomial.C (Fintype.card C : R) *
          (∑ d : orthoDualCode C,
            X0 ^ (n - vecHammingWeight d.val) * X1 ^ vecHammingWeight d.val) := by
    calc _ = ∑ y : Fin n → F, (∑ c : C, (cycRoot p) ^ (τ (dotProduct c.val y)).val) •
            (X0 ^ (n - vecHammingWeight y) * X1 ^ vecHammingWeight y) := by
          rw [sum_congr rfl fun c _ => (macwilliams_char_transform τ hτ1 c.val).symm, sum_comm]
          exact sum_congr rfl fun _ _ => sum_smul.symm
      _ = ∑ y ∈ univ.filter (· ∈ orthoDualCode C), (Fintype.card C : R) •
            (X0 ^ (n - vecHammingWeight y) * X1 ^ vecHammingWeight y) := by
          rw [sum_filter]
          refine sum_congr rfl fun y _ => ?_
          rw [macwilliams_char_dual C τ hτ1]
          split_ifs <;> simp
      _ = _ := by
          rw [sum_subtype (p := (· ∈ orthoDualCode C)) (univ.filter (· ∈ orthoDualCode C)) (by simp)
              (fun y => (Fintype.card C : R) •
                (X0 ^ (n - vecHammingWeight y) * X1 ^ vecHammingWeight y)),
            ← smul_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  refine MvPolynomial.map_injective (algebraMap ℤ R) (cycAdjoin_intCast_injective hp.two_le) ?_
  have hid : MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
      (homWeightEnum (orthoDualCode C)) = homWeightEnum (orthoDualCode C) := by
    rw [show ![MvPolynomial.X 0, MvPolynomial.X 1] =
        (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ) from
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩), MvPolynomial.aeval_X_left_apply]
  simp only [map_mul]
  rw [MvPolynomial.map_C, eq_intCast, Int.cast_natCast,
    ← Module.card_eq_pow_finrank (K := F) (V := C), ← hid,
    ← sum_code_monomials_eq_eval₂ (orthoDualCode C), ← sum_code_monomials_eq_eval₂ C]
  simpa [X0, X1] using hswap.symm

end MacWilliamsTransform

/-! ### Krawtchouk coefficient extraction -/

private theorem coeff_one_add_C_mul_X_pow (c : ℤ) (m i : ℕ) :
    ((1 + Polynomial.C c * Polynomial.X : Polynomial ℤ) ^ m).coeff i =
      c ^ i * (m.choose i : ℤ) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  simp only [mul_pow, ← Polynomial.C_pow, one_pow, mul_one, ← Polynomial.C_eq_natCast]
  simp_rw [mul_right_comm _ (Polynomial.X ^ _), ← Polynomial.C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, mem_range, mul_one]
  split_ifs with hi
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

private theorem coeff_pow_mul_pow_eq_krawtchoukInt (q n k w : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ w *
      (1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X) ^ (n - w)).coeff k =
      krawtchoukInt q n k w := by
  rw [show (1 - Polynomial.X : Polynomial ℤ) = 1 + Polynomial.C (-1) * Polynomial.X by
      simp [sub_eq_add_neg],
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, krawtchoukInt]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_one_add_C_mul_X_pow, coeff_one_add_C_mul_X_pow]
  ring

/-- MacWilliams Krawtchouk weight-distribution duality: for every `k : ℕ`,
`|C| · A_k(C^⊥) = ∑_{w=0}^n A_w(C) · K_k(w; n, q)` in `ℤ`. -/
theorem macwilliams_weightCount_krawtchouk {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] (k : ℕ) :
    ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
        (weightCount (orthoDualCode C) k : ℤ) =
      ∑ w ∈ range (n + 1), (weightCount C w : ℤ) * krawtchoukInt (Fintype.card F) n k w := by
  have hm := congrArg (fun P =>
    (MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℤ))
      ![1, (Polynomial.X : Polynomial ℤ)] P).coeff k) (macwilliams_homWeightEnum C)
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, Int.coe_castRingHom,
    ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul, homWeightEnum, map_sum,
    MvPolynomial.eval₂_sum, MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_mul, map_pow, map_sub,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, mul_ite, mul_zero,
    sum_ite_eq, mem_range, MvPolynomial.algebraMap_eq, Int.cast_id] at hm
  rw [show ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
        (weightCount (orthoDualCode C) k : ℤ) =
        if k < n + 1 then ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
          (weightCount (orthoDualCode C) k : ℤ) else 0 by
      split_ifs with hk
      · rfl
      · rw [weightCount_eq_zero_of_gt (orthoDualCode C) (by omega), Nat.cast_zero, mul_zero],
    hm]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_assoc, Polynomial.coeff_C_mul, ← map_sub, mul_comm ((1 + _) ^ _),
    coeff_pow_mul_pow_eq_krawtchoukInt]

end Cslib.Code.MacWilliamsGleason
