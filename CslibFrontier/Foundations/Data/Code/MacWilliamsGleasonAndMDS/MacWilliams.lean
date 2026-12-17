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
import Mathlib.Data.Nat.Totient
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
  rw [vecHammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h => funext fun i => not_not.mp (h (Finset.mem_univ i)), ?_⟩
  rintro rfl i -
  exact not_not.mpr rfl

/-- The Hamming weight of a word of length `n` is at most `n`. -/
private theorem vecHammingWeight_le {α : Type*} [Zero α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) : vecHammingWeight x ≤ n := by
  unfold vecHammingWeight
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

section WeightCountLemmas

variable {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- Every linear code contains exactly one codeword of Hamming weight `0` (namely `0`). -/
theorem weightCount_zero (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    weightCount C 0 = 1 := by
  rw [weightCount]
  have hfilter :
      (univ.filter fun c : Fin n → F => c ∈ C ∧ vecHammingWeight c = 0) = {0} := by
    ext c
    rw [Finset.mem_filter, Finset.mem_singleton, vecHammingWeight_eq_zero_iff]
    exact ⟨fun ⟨_, _, hc⟩ => hc, fun hc => ⟨Finset.mem_univ _, hc ▸ C.zero_mem, hc⟩⟩
  rw [hfilter, Finset.card_singleton]

/-- No codeword in a length-`n` code has Hamming weight strictly exceeding `n`. -/
theorem weightCount_eq_zero_of_gt (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    {w : ℕ} (hw : n < w) : weightCount C w = 0 := by
  rw [weightCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro c - ⟨_, hcw⟩
  have hle := vecHammingWeight_le c
  omega

/-- Equal linear codes have identical homogeneous weight enumerators regardless of
`DecidablePred` instances. -/
theorem homWeightEnum_congr {C D : Submodule F (Fin n → F)}
    [DecidablePred (· ∈ C)] [DecidablePred (· ∈ D)] (hCD : C = D) :
    homWeightEnum C = homWeightEnum D := by
  unfold homWeightEnum weightCount
  refine sum_congr rfl fun w _ => ?_
  have hcard :
      (univ.filter fun c : Fin n → F => c ∈ C ∧ vecHammingWeight c = w) =
        (univ.filter fun c : Fin n → F => c ∈ D ∧ vecHammingWeight c = w) := by
    ext c
    simp [hCD]
  rw [hcard]

end WeightCountLemmas

/-! ### Biduality and dimension complementarity -/

section DualPairing

variable {F : Type u} [Field F] {n : ℕ}

private def dualPairing (C : Submodule F (Fin n → F)) : (Fin n → F) →ₗ[F] Module.Dual F C where
  toFun y :=
    { toFun := fun c => dotProduct c.val y
      map_add' := fun a b => add_dotProduct a.val b.val y
      map_smul' := fun r a => by
        simp only [SetLike.val_smul, smul_dotProduct, RingHom.id_apply, smul_eq_mul] }
  map_add' y₁ y₂ := by
    ext c
    exact dotProduct_add c.val y₁ y₂
  map_smul' r y := by
    ext c
    change dotProduct c.val (r • y) = r * dotProduct c.val y
    rw [dotProduct_smul, smul_eq_mul]

private theorem ker_dualPairing (C : Submodule F (Fin n → F)) :
    LinearMap.ker (dualPairing C) = orthoDualCode C := by
  ext y
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  exact ⟨fun hy c hc => hy ⟨c, hc⟩, fun hy c => hy c.val c.property⟩

private theorem surjective_dualPairing (C : Submodule F (Fin n → F)) :
    Function.Surjective (dualPairing C) := by
  classical
  intro f
  obtain ⟨g, hg⟩ := f.exists_extend
  refine ⟨fun i => g (Pi.single i 1), ?_⟩
  ext c
  have hsum : c.val = ∑ i : Fin n, c.val i • Pi.single i (1 : F) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    dotProduct c.val (fun i => g (Pi.single i 1))
      = ∑ i : Fin n, c.val i * g (Pi.single i 1) := rfl
    _ = g (∑ i : Fin n, c.val i • Pi.single i 1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]
    _ = g (C.subtype c) := by
        rw [← hsum]
        rfl
    _ = f c := LinearMap.congr_fun hg c

private theorem finrank_add_orthoDualCode (C : Submodule F (Fin n → F)) :
    Module.finrank F C + Module.finrank F (orthoDualCode C) = n := by
  have hker := ker_dualPairing C
  have hrange : LinearMap.range (dualPairing C) = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_dualPairing C)
  have hrn := LinearMap.finrank_range_add_finrank_ker (dualPairing C)
  rw [hrange, hker, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrn
  exact hrn

/-- Dimension complementarity and biduality for orthogonal dual codes over every field `F`. -/
theorem finrank_add_finrank_orthoDualCode_and_bidual (C : Submodule F (Fin n → F)) :
    Module.finrank F C + Module.finrank F (orthoDualCode C) = n ∧
    orthoDualCode (orthoDualCode C) = C := by
  refine ⟨finrank_add_orthoDualCode C, ?_⟩
  have h1 := finrank_add_orthoDualCode C
  have h2 := finrank_add_orthoDualCode (orthoDualCode C)
  have hle : C ≤ orthoDualCode (orthoDualCode C) := by
    intro c hc y hy
    rw [dotProduct_comm]
    exact hy c hc
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

end DualPairing

/-! ### MacWilliams (1963) exact duality over every finite field `F` (`|F| = q = p^f`) -/

private noncomputable def cycPoly (p : ℕ) : Polynomial ℤ :=
  ∑ a ∈ range p, Polynomial.X ^ a

private noncomputable abbrev cycRing (p : ℕ) : Type :=
  AdjoinRoot (cycPoly p)

private noncomputable abbrev cycRoot (p : ℕ) : cycRing p :=
  AdjoinRoot.root (cycPoly p)

private theorem cycPoly_coeff (p m : ℕ) :
    (cycPoly p).coeff m = if m < p then 1 else 0 := by
  unfold cycPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq (range p) m (fun _ => (1 : ℤ))]
  simp only [Finset.mem_range]

private theorem cycPoly_monic_and_natDegree {p : ℕ} (hp : 2 ≤ p) :
    (cycPoly p).Monic ∧ (cycPoly p).natDegree = p - 1 := by
  have hle : (cycPoly p).natDegree ≤ p - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [cycPoly_coeff]
    have hnot : ¬ m < p := by omega
    simp only [hnot, ↓reduceIte]
  have hpm1 : (cycPoly p).coeff (p - 1) = 1 := by
    rw [cycPoly_coeff]
    have hlt : p - 1 < p := by omega
    simp only [hlt, ↓reduceIte]
  have hge : p - 1 ≤ (cycPoly p).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hpm1]
    exact one_ne_zero
  have hdeg : (cycPoly p).natDegree = p - 1 := le_antisymm hle hge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg, hpm1]

private theorem cycRoot_sum_zero (p : ℕ) :
    ∑ a ∈ range p, (cycRoot p) ^ a = 0 := by
  have hr := AdjoinRoot.eval₂_root (cycPoly p)
  change Polynomial.eval₂ (AdjoinRoot.of (cycPoly p)) (cycRoot p)
    (∑ a ∈ range p, Polynomial.X ^ a) = 0 at hr
  rw [Polynomial.eval₂_finsetSum] at hr
  simpa only [Polynomial.eval₂_X_pow] using hr

private theorem cycRoot_pow_eq_one (p : ℕ) :
    (cycRoot p) ^ p = 1 := by
  have h := mul_geom_sum (cycRoot p) p
  rw [cycRoot_sum_zero p, mul_zero] at h
  exact sub_eq_zero.mp h.symm

private theorem cycRoot_pow_mod (p m : ℕ) :
    (cycRoot p) ^ (m % p) = (cycRoot p) ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m p]
  rw [pow_add, pow_mul, cycRoot_pow_eq_one p, one_pow, one_mul]

private theorem cycRoot_zmod_add {p : ℕ} [NeZero p] (a b : ZMod p) :
    (cycRoot p) ^ (a + b).val = (cycRoot p) ^ a.val * (cycRoot p) ^ b.val := by
  rw [ZMod.val_add, cycRoot_pow_mod p, pow_add]

private theorem cycRoot_zmod_sum {p : ℕ} [NeZero p] :
    ∑ a : ZMod p, (cycRoot p) ^ a.val = 0 := by
  have hbij : ∑ a : ZMod p, (cycRoot p) ^ a.val = ∑ k ∈ range p, (cycRoot p) ^ k := by
    refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_range.mpr a.val_lt
    · intro a₁ _ a₂ _ h
      exact ZMod.val_injective p h
    · intro k hk
      refine ⟨(k : ZMod p), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
    · intro _ _
      rfl
  rw [hbij, cycRoot_sum_zero p]

private theorem cycAdjoin_intCast_injective {p : ℕ} (hp : 2 ≤ p) :
    Function.Injective (algebraMap ℤ (cycRing p)) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  by_contra hm0
  have hmk : AdjoinRoot.mk (cycPoly p) (Polynomial.C m) = 0 := hm
  rw [AdjoinRoot.mk_eq_zero] at hmk
  obtain ⟨q, hq⟩ := hmk
  obtain ⟨hmon, hdeg⟩ := cycPoly_monic_and_natDegree hp
  have hq0 : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    exact hm0 (Polynomial.C_eq_zero.mp hq)
  have hdeg_mul := Polynomial.natDegree_mul hmon.ne_zero hq0
  rw [← hq, Polynomial.natDegree_C, hdeg] at hdeg_mul
  omega

@[instance_reducible]
private def charPrimeAlgebra {F : Type u} [Field F] (p : ℕ) [CharP F p] : Algebra (ZMod p) F :=
  (ZMod.castHom (dvd_refl p) F).toAlgebra

attribute [local instance] charPrimeAlgebra in
private theorem exists_addMonoidHom_one_ne_zero {F : Type u} [Field F] (p : ℕ) [CharP F p]
    [Fact (Nat.Prime p)] : ∃ τ : F →+ ZMod p, τ 1 ≠ 0 := by
  let u : ZMod p →ₗ[ZMod p] F := LinearMap.toSpanSingleton (ZMod p) F (1 : F)
  have hu_inj : Function.Injective u := by
    intro a b hab
    have hcast : algebraMap (ZMod p) F a = algebraMap (ZMod p) F b := by
      simpa only [u, LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_one] using hab
    exact (RingHom.injective (algebraMap (ZMod p) F)) hcast
  let e := LinearEquiv.ofInjective u hu_inj
  obtain ⟨g, hg⟩ := e.symm.toLinearMap.exists_extend
  refine ⟨g.toAddMonoidHom, ?_⟩
  have he1 : (e 1).val = (1 : F) := by
    change u 1 = 1
    simp [u]
  have hg1 : g 1 = 1 := by
    rw [← he1]
    have hcomp := LinearMap.congr_fun hg (e 1)
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] using hcomp
  change g 1 ≠ 0
  rw [hg1]
  exact one_ne_zero

private theorem sum_cycRoot_addMonoidHom_eq_zero {p : ℕ} [Fact (Nat.Prime p)] [NeZero p]
    {V : Type*} [AddCommGroup V] [Fintype V]
    (ψ : V →+ ZMod p) (v₀ : V) (hv₀ : ψ v₀ ≠ 0) :
    ∑ v : V, (cycRoot p) ^ (ψ v).val = 0 := by
  -- Partition `V` into the fibers `ψ⁻¹(a)` for `a : ZMod p`.
  have hpart : ∑ v : V, (cycRoot p) ^ (ψ v).val =
      ∑ a : ZMod p, ∑ v ∈ (univ : Finset V).filter (fun v : V => ψ v = a),
        (cycRoot p) ^ (ψ v).val := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (ZMod p)))
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  -- Every fiber has the same size as the kernel `ψ⁻¹(0)` via translation by `w`.
  have hcard : ∀ a : ZMod p,
      ((univ : Finset V).filter (fun v : V => ψ v = a)).card =
        ((univ : Finset V).filter (fun v : V => ψ v = 0)).card := by
    intro a
    let w : V := (a * (ψ v₀)⁻¹).val • v₀
    have hψw : ψ w = a := by
      simp only [w, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
      exact inv_mul_cancel_right₀ hv₀ a
    refine Finset.card_bij (fun v _ => v - w) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ _, by rw [map_sub, hv.right, hψw, sub_self]⟩
    · intro v₁ _ v₂ _ h
      exact sub_left_injective h
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨u + w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right u w⟩
      rw [map_add, hu.right, zero_add, hψw]
  -- Pull out the common fiber size and collapse `∑_{a : ZMod p} ζ^a = 0`.
  have hterm : ∀ a : ZMod p,
      (∑ v ∈ (univ : Finset V).filter (fun v : V => ψ v = a), (cycRoot p) ^ (ψ v).val) =
        (((univ : Finset V).filter (fun v : V => ψ v = 0)).card : cycRing p) *
          (cycRoot p) ^ a.val := by
    intro a
    calc
      (∑ v ∈ (univ : Finset V).filter (fun v : V => ψ v = a), (cycRoot p) ^ (ψ v).val)
        = ∑ _v ∈ (univ : Finset V).filter (fun v : V => ψ v = a), (cycRoot p) ^ a.val := by
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [(Finset.mem_filter.mp hv).right]
      _ = (((univ : Finset V).filter (fun v : V => ψ v = a)).card : cycRing p) *
            (cycRoot p) ^ a.val := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((univ : Finset V).filter (fun v : V => ψ v = 0)).card : cycRing p) *
            (cycRoot p) ^ a.val := by
            rw [hcard a]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [cycRoot_zmod_sum, mul_zero]

private theorem prod_ite_eq_pow_vecHammingWeight {α R : Type*} [Zero α] [DecidableEq α]
    [CommSemiring R] {n : ℕ} (x : Fin n → α) (A B : R) :
    (∏ i : Fin n, if x i = 0 then A else B) =
      A ^ (n - vecHammingWeight x) * B ^ vecHammingWeight x := by
  have hsplit := (Finset.prod_filter_mul_prod_filter_not univ (fun i : Fin n => x i ≠ 0)
    (fun i : Fin n => if x i = 0 then A else B)).symm
  rw [hsplit, mul_comm]
  congr 1
  · calc
      (∏ i ∈ univ.filter (fun i : Fin n => ¬ x i ≠ 0), if x i = 0 then A else B)
        = ∏ _i ∈ univ.filter (fun i : Fin n => ¬ x i ≠ 0), A := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have h0 : x i = 0 := not_not.mp (Finset.mem_filter.mp hi).right
            simp only [h0, ↓reduceIte]
      _ = A ^ (univ.filter (fun i : Fin n => ¬ x i ≠ 0)).card := Finset.prod_const A
      _ = A ^ (n - vecHammingWeight x) := by
            have hadd := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
              (fun i : Fin n => x i ≠ 0)
            simp only [Finset.card_univ, Fintype.card_fin] at hadd
            unfold vecHammingWeight
            congr 1
            omega
  · calc
      (∏ i ∈ univ.filter (fun i : Fin n => x i ≠ 0), if x i = 0 then A else B)
        = ∏ _i ∈ univ.filter (fun i : Fin n => x i ≠ 0), B := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : x i ≠ 0 := (Finset.mem_filter.mp hi).right
            simp only [hne, ↓reduceIte]
      _ = B ^ vecHammingWeight x := Finset.prod_const B

section MacWilliamsTransform

variable {F : Type u} [Field F] [Fintype F] {n : ℕ}

/-- Character orthogonality for a linear code `C`: `∑ c ∈ C, ζ^{τ(c · y)} = |C|` if `y ∈ C^⊥`,
else `0`. -/
private theorem macwilliams_char_dual (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] [DecidablePred (· ∈ orthoDualCode C)] {p : ℕ} [Fact (Nat.Prime p)]
    [NeZero p] (τ : F →+ ZMod p) (hτ1 : τ 1 ≠ 0) (y : Fin n → F) :
    (∑ c : C, (cycRoot p) ^ (τ (dotProduct c.val y)).val) =
      if y ∈ orthoDualCode C then (Fintype.card C : cycRing p) else 0 := by
  classical
  by_cases hy : y ∈ orthoDualCode C
  · simp only [hy, ↓reduceIte]
    calc (∑ c : C, (cycRoot p) ^ (τ (dotProduct c.val y)).val)
        = ∑ _c : C, (1 : cycRing p) := Finset.sum_congr rfl fun c _ => by
            rw [hy c.val c.property, map_zero, ZMod.val_zero, pow_zero]
      _ = (Fintype.card C : cycRing p) := by simp
  · simp only [hy, ↓reduceIte]
    have hex : ∃ c₀ : C, dotProduct c₀.val y ≠ 0 := by
      by_contra! hall
      exact hy fun c hc => hall ⟨c, hc⟩
    obtain ⟨c₀, hc₀⟩ := hex
    let ψy : C →+ ZMod p :=
      { toFun := fun c => τ (dotProduct c.val y)
        map_zero' := by simp only [Submodule.coe_zero, zero_dotProduct, map_zero]
        map_add' := fun a b => by simp only [Submodule.coe_add, add_dotProduct, map_add] }
    have hψy : ψy ((dotProduct c₀.val y)⁻¹ • c₀) ≠ 0 := by
      change τ (dotProduct ((dotProduct c₀.val y)⁻¹ • c₀.val) y) ≠ 0
      rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hc₀]
      exact hτ1
    exact sum_cycRoot_addMonoidHom_eq_zero ψy _ hψy

variable [DecidableEq F]

private theorem sum_code_monomials_eq_eval₂ (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    {S : Type*} [CommRing S] (A B : S) :
    (∑ c : C, A ^ (n - vecHammingWeight c.val) * B ^ vecHammingWeight c.val) =
      MvPolynomial.eval₂ (Int.castRingHom S) ![A, B] (homWeightEnum C) := by
  classical
  -- Reindex the sum over the subtype `C` to a filtered finset, then group by Hamming weight.
  rw [(Finset.sum_subtype (univ.filter (fun x : Fin n → F => x ∈ C)) (by simp)
    (fun c => A ^ (n - vecHammingWeight c) * B ^ vecHammingWeight c)).symm]
  have hfib : (∑ c ∈ univ.filter (fun x : Fin n → F => x ∈ C),
        A ^ (n - vecHammingWeight c) * B ^ vecHammingWeight c) =
      ∑ w ∈ range (n + 1),
        ∑ c ∈ (univ.filter (fun x : Fin n → F => x ∈ C)).filter
          (fun c => vecHammingWeight c = w),
          A ^ (n - vecHammingWeight c) * B ^ vecHammingWeight c := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := range (n + 1))]
    intro c _
    rw [Finset.mem_range]
    have hle := vecHammingWeight_le c
    omega
  rw [hfib]
  unfold homWeightEnum
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hfilt : (univ.filter (fun x : Fin n → F => x ∈ C)).filter
      (fun c => vecHammingWeight c = w) =
      univ.filter (fun c : Fin n → F => c ∈ C ∧ vecHammingWeight c = w) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt]
  calc
    (∑ c ∈ univ.filter (fun c : Fin n → F => c ∈ C ∧ vecHammingWeight c = w),
        A ^ (n - vecHammingWeight c) * B ^ vecHammingWeight c)
      = ∑ _c ∈ univ.filter (fun c : Fin n → F => c ∈ C ∧ vecHammingWeight c = w),
          A ^ (n - w) * B ^ w := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [(Finset.mem_filter.mp hc).right.right]
    _ = (weightCount C w : S) * A ^ (n - w) * B ^ w := by
          unfold weightCount
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = MvPolynomial.eval₂ (Int.castRingHom S) ![A, B]
          (MvPolynomial.C (weightCount C w : ℤ) * MvPolynomial.X 0 ^ (n - w) *
            MvPolynomial.X 1 ^ w) := by
          simp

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
  let R := cycRing p
  let ζ : R := cycRoot p
  let X0 : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  -- Split `b = 0` off once; on `univ.erase 0`, the `if` collapses to `X1`.
  have hsplit :
      (∑ b : F, (ζ ^ (τ (x * b)).val) • (if b = 0 then X0 else X1)) =
        X0 + (∑ b ∈ univ.erase (0 : F), ζ ^ (τ (x * b)).val) • X1 := by
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (0 : F)), Finset.sum_smul]
    simp only [mul_zero, map_zero, ZMod.val_zero, pow_zero, one_smul, ↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
  rw [hsplit]
  by_cases hx : x = 0
  · -- When `x = 0`, the character is trivial and the `q - 1` nonzero terms sum to `q - 1`.
    subst hx
    rw [ite_eq_left rfl, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hsum : (∑ b ∈ univ.erase (0 : F), ζ ^ (τ (0 * b)).val) = (Fintype.card F : R) - 1 := by
      simp [Finset.card_erase_of_mem, Nat.cast_sub Fintype.card_pos]
    rw [hsum]
  · -- When `x ≠ 0`, `b ↦ τ (x * b)` is nontrivial so the character sum over `b ≠ 0` equals `-1`.
    rw [ite_eq_right hx]
    let ψx : F →+ ZMod p :=
      { toFun := fun b => τ (x * b)
        map_zero' := by rw [mul_zero, map_zero]
        map_add' := fun b₁ b₂ => by rw [mul_add, map_add] }
    have hψx : ψx x⁻¹ ≠ 0 := by
      change τ (x * x⁻¹) ≠ 0
      rw [mul_inv_cancel₀ hx]
      exact hτ1
    have htot := sum_cycRoot_addMonoidHom_eq_zero ψx x⁻¹ hψx
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (0 : F))] at htot
    have hrest : (∑ b ∈ univ.erase (0 : F), ζ ^ (τ (x * b)).val) = -1 :=
      eq_neg_of_add_eq_zero_right (by simpa [ψx, ζ] using htot)
    rw [hrest, neg_one_smul, sub_eq_add_neg]

/-- `eval₂` of `homWeightEnum C` into `MvPolynomial (Fin 2) R` matches mapping `aeval` along
`algebraMap ℤ R`. -/
private theorem eval₂_homWeightEnum_eq_map_aeval (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] {R : Type*} [CommRing R] [Algebra ℤ R]
    (a b : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) R))
        ![MvPolynomial.map (algebraMap ℤ R) a, MvPolynomial.map (algebraMap ℤ R) b]
        (homWeightEnum C) =
      MvPolynomial.map (algebraMap ℤ R) (MvPolynomial.aeval ![a, b] (homWeightEnum C)) := by
  unfold homWeightEnum
  rw [MvPolynomial.eval₂_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp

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
  let ζ : R := cycRoot p
  let X0 : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  have hdot_pow (y : Fin n → F) :
      ζ ^ (τ (dotProduct c y)).val = ∏ i : Fin n, ζ ^ (τ (c i * y i)).val := by
    unfold dotProduct
    rw [map_sum]
    have hind : ∀ (s : Finset (Fin n)) (g : Fin n → ZMod p),
        ζ ^ (∑ i ∈ s, g i).val = ∏ i ∈ s, ζ ^ (g i).val := fun s g =>
      Finset.induction_on s (by simp) fun i s hi ih => by
        rw [Finset.sum_insert hi, Finset.prod_insert hi, cycRoot_zmod_add, ih]
    exact hind univ (fun i => τ (c i * y i))
  calc (∑ y : Fin n → F, (ζ ^ (τ (dotProduct c y)).val) •
          (X0 ^ (n - vecHammingWeight y) * X1 ^ vecHammingWeight y))
      = ∑ y : Fin n → F, ∏ i : Fin n,
          (ζ ^ (τ (c i * y i)).val) • (if y i = 0 then X0 else X1) :=
        Finset.sum_congr rfl fun y _ => by
          rw [Finset.prod_smul, hdot_pow y, prod_ite_eq_pow_vecHammingWeight y X0 X1]
    _ = ∏ i : Fin n, ∑ b : F,
          (ζ ^ (τ (c i * b)).val) • (if b = 0 then X0 else X1) :=
        (Fintype.prod_sum (fun (i : Fin n) (b : F) =>
          (ζ ^ (τ (c i * b)).val) • (if b = 0 then X0 else X1))).symm
    _ = ∏ i : Fin n,
          if c i = 0 then X0 + MvPolynomial.C ((Fintype.card F : R) - 1) * X1 else X0 - X1 :=
        Finset.prod_congr rfl fun i _ => macwilliams_coord_sum τ hτ1 (c i)
    _ = (X0 + MvPolynomial.C ((Fintype.card F : R) - 1) * X1) ^ (n - vecHammingWeight c) *
          (X0 - X1) ^ vecHammingWeight c :=
        prod_ite_eq_pow_vecHammingWeight c _ _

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
  -- Set up the prime characteristic `p`, additive character `τ`, and cyclotomic ring `R`.
  let p := ringChar F
  have : CharP F p := ringChar.charP F
  have hp : Nat.Prime p := CharP.char_is_prime F p
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨τ, hτ1⟩ := exists_addMonoidHom_one_ne_zero (F := F) p
  let R := cycRing p
  let ζ : R := cycRoot p
  let X0 : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  let q : ℕ := Fintype.card F
  -- Double-count `∑_{c ∈ C} ∑_{y} ζ^{τ(c · y)} X^{n - wt(y)} Y^{wt(y)}` in `R[X, Y]`.
  have hswap :
      (∑ c : C,
          (X0 + MvPolynomial.C ((q : R) - 1) * X1) ^ (n - vecHammingWeight c.val) *
            (X0 - X1) ^ vecHammingWeight c.val) =
        MvPolynomial.C (Fintype.card C : R) *
          (∑ d : orthoDualCode C, X0 ^ (n - vecHammingWeight d.val) *
            X1 ^ vecHammingWeight d.val) := by
    calc (∑ c : C,
            (X0 + MvPolynomial.C ((q : R) - 1) * X1) ^ (n - vecHammingWeight c.val) *
              (X0 - X1) ^ vecHammingWeight c.val)
        = ∑ y : Fin n → F, (∑ c : C, ζ ^ (τ (dotProduct c.val y)).val) •
            (X0 ^ (n - vecHammingWeight y) * X1 ^ vecHammingWeight y) := by
            rw [Finset.sum_congr rfl fun c _ => (macwilliams_char_transform τ hτ1 c.val).symm,
              Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_smul.symm
      _ = ∑ y ∈ univ.filter (· ∈ orthoDualCode C), (Fintype.card C : R) •
            (X0 ^ (n - vecHammingWeight y) * X1 ^ vecHammingWeight y) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [macwilliams_char_dual C τ hτ1 y]
            split_ifs <;> simp
      _ = ∑ d : orthoDualCode C, (Fintype.card C : R) •
            (X0 ^ (n - vecHammingWeight d.val) * X1 ^ vecHammingWeight d.val) :=
            Finset.sum_subtype (univ.filter (· ∈ orthoDualCode C)) (by simp) _
      _ = MvPolynomial.C (Fintype.card C : R) *
            (∑ d : orthoDualCode C, X0 ^ (n - vecHammingWeight d.val) *
              X1 ^ vecHammingWeight d.val) := by
            rw [← Finset.smul_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  -- Pull the identity back from `R[X, Y]` to `ℤ[X, Y]` using injectivity of `ℤ → R`.
  have hR_eq :
      MvPolynomial.map (algebraMap ℤ R)
          (MvPolynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
            homWeightEnum (orthoDualCode C)) =
        MvPolynomial.map (algebraMap ℤ R)
          (MvPolynomial.aeval
            ![MvPolynomial.X 0 + MvPolynomial.C ((Fintype.card F : ℤ) - 1) * MvPolynomial.X 1,
              MvPolynomial.X 0 - MvPolynomial.X 1]
            (homWeightEnum C)) := by
    have haeval_lhs := eval₂_homWeightEnum_eq_map_aeval (orthoDualCode C) (R := R)
      (MvPolynomial.X 0) (MvPolynomial.X 1)
    have hid : (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) =
        MvPolynomial.X := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    rw [hid, MvPolynomial.aeval_X_left, AlgHom.id_apply] at haeval_lhs
    have haeval_rhs := eval₂_homWeightEnum_eq_map_aeval C (R := R)
      (MvPolynomial.X 0 + MvPolynomial.C ((Fintype.card F : ℤ) - 1) * MvPolynomial.X 1)
      (MvPolynomial.X 0 - MvPolynomial.X 1)
    simp only [MvPolynomial.map_X] at haeval_lhs
    have hmap_sub : MvPolynomial.map (algebraMap ℤ R)
        (MvPolynomial.X 0 + MvPolynomial.C ((Fintype.card F : ℤ) - 1) * MvPolynomial.X 1) =
        X0 + MvPolynomial.C ((q : R) - 1) * X1 := by simp [X0, X1, q]
    have hmap_diff : MvPolynomial.map (algebraMap ℤ R) (MvPolynomial.X 0 - MvPolynomial.X 1) =
        X0 - X1 := by simp [X0, X1]
    rw [hmap_sub, hmap_diff] at haeval_rhs
    rw [sum_code_monomials_eq_eval₂ C, sum_code_monomials_eq_eval₂ (orthoDualCode C),
      haeval_lhs, haeval_rhs] at hswap
    rw [map_mul, MvPolynomial.map_C, eq_intCast, Int.cast_natCast, map_natCast,
      ← Module.card_eq_pow_finrank (K := F) (V := C)]
    exact hswap.symm
  exact MvPolynomial.map_injective (algebraMap ℤ R) (cycAdjoin_intCast_injective hp.two_le) hR_eq

end MacWilliamsTransform

/-! ### Krawtchouk coefficient extraction -/

private theorem coeff_one_add_C_mul_X_pow (c : ℤ) (m i : ℕ) :
    ((1 + Polynomial.C c * Polynomial.X : Polynomial ℤ) ^ m).coeff i =
      c ^ i * (m.choose i : ℤ) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ j : ℕ,
      (((Polynomial.C c * Polynomial.X : Polynomial ℤ) ^ j * 1 ^ (m - j) *
          (m.choose j : Polynomial ℤ)).coeff i) =
        if i = j then c ^ j * (m.choose j : ℤ) else 0 := by
    intro j
    have hp : (Polynomial.C c * Polynomial.X : Polynomial ℤ) ^ j * 1 ^ (m - j) *
        (m.choose j : Polynomial ℤ) =
        Polynomial.C (c ^ j * (m.choose j : ℤ)) * Polynomial.X ^ j := by
      rw [mul_pow, ← Polynomial.C_pow, one_pow, mul_one, ← Polynomial.C_eq_natCast,
        mul_right_comm, ← Polynomial.C_mul]
    rw [hp, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_ite_eq (range (m + 1)) i (fun j => c ^ j * (m.choose j : ℤ))]
  by_cases hi : i < m + 1
  · simp only [Finset.mem_range, hi, ↓reduceIte]
  · simp only [Finset.mem_range, hi, ↓reduceIte]
    have hgt : m < i := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]

private theorem coeff_pow_mul_pow_eq_krawtchoukInt (q n k w : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ w *
      (1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X) ^ (n - w)).coeff k =
      krawtchoukInt q n k w := by
  have hsub : (1 - Polynomial.X : Polynomial ℤ) = 1 + Polynomial.C (-1) * Polynomial.X := by
    simp [sub_eq_add_neg]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold krawtchoukInt
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsub, coeff_one_add_C_mul_X_pow (-1) w j, coeff_one_add_C_mul_X_pow ((q : ℤ) - 1) (n - w)
    (k - j)]
  ring

private theorem eval₂_one_X_homWeightEnum {F : Type u} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℤ)) ![1, (Polynomial.X : Polynomial ℤ)]
        (homWeightEnum C) =
      ∑ w ∈ range (n + 1), Polynomial.C (weightCount C w : ℤ) * Polynomial.X ^ w := by
  unfold homWeightEnum
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp

/-- MacWilliams Krawtchouk weight-distribution duality: for every `k : ℕ`,
`|C| · A_k(C^⊥) = ∑_{w=0}^n A_w(C) · K_k(w; n, q)` in `ℤ`. -/
theorem macwilliams_weightCount_krawtchouk {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] (k : ℕ) :
    ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
        (weightCount (orthoDualCode C) k : ℤ) =
      ∑ w ∈ range (n + 1), (weightCount C w : ℤ) * krawtchoukInt (Fintype.card F) n k w := by
  -- Specialize the bivariate MacWilliams identity to `(X, Y) = (1, T)` and extract `[T^k]`.
  have hm := congrArg (fun P => (MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℤ))
    ![1, (Polynomial.X : Polynomial ℤ)] P).coeff k) (macwilliams_homWeightEnum C)
  have hlhs :
      (MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℤ)) ![1, (Polynomial.X : Polynomial ℤ)]
          (MvPolynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
            homWeightEnum (orthoDualCode C))).coeff k =
        ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
          (weightCount (orthoDualCode C) k : ℤ) := by
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, eval₂_one_X_homWeightEnum,
      eq_intCast, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    congr 1
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (range (n + 1)) k]
    by_cases hk : k ≤ n
    · have hmem : k ∈ range (n + 1) := Finset.mem_range.mpr (by omega)
      simp only [hmem, ↓reduceIte]
    · have hnmem : k ∉ range (n + 1) := by
        rw [Finset.mem_range]
        omega
      simp only [hnmem, ↓reduceIte]
      rw [weightCount_eq_zero_of_gt (orthoDualCode C) (by omega), Nat.cast_zero]
  have hrhs :
      (MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℤ)) ![1, (Polynomial.X : Polynomial ℤ)]
          (MvPolynomial.aeval
            ![MvPolynomial.X 0 + MvPolynomial.C ((Fintype.card F : ℤ) - 1) * MvPolynomial.X 1,
              MvPolynomial.X 0 - MvPolynomial.X 1]
            (homWeightEnum C))).coeff k =
        ∑ w ∈ range (n + 1), (weightCount C w : ℤ) * krawtchoukInt (Fintype.card F) n k w := by
    unfold homWeightEnum
    rw [map_sum, MvPolynomial.eval₂_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hterm :
        MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℤ)) ![1, (Polynomial.X : Polynomial ℤ)]
            (MvPolynomial.aeval
              ![MvPolynomial.X 0 + MvPolynomial.C ((Fintype.card F : ℤ) - 1) * MvPolynomial.X 1,
                MvPolynomial.X 0 - MvPolynomial.X 1]
              (MvPolynomial.C (weightCount C w : ℤ) * MvPolynomial.X 0 ^ (n - w) *
                MvPolynomial.X 1 ^ w)) =
          Polynomial.C (weightCount C w : ℤ) *
            ((1 - Polynomial.X) ^ w *
              (1 + Polynomial.C ((Fintype.card F : ℤ) - 1) * Polynomial.X) ^ (n - w)) := by
      simp
      ring
    rw [hterm, Polynomial.coeff_C_mul, coeff_pow_mul_pow_eq_krawtchoukInt]
  rw [hlhs, hrhs] at hm
  exact hm

end Cslib.Code.MacWilliamsGleason
