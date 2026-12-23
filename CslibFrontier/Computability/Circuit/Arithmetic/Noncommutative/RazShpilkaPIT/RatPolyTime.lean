/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.LayeredPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.RatModPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Mod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ComponentBounds
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Deterministic polynomial-time Raz–Shpilka layered ABP PIT and equivalence over `ℚ`

This module certifies deterministic polynomial-time (`ComputableInPolyTime`) polynomial identity
testing and equivalence over the rational numbers `ℚ` for homogeneous layered non-commutative
arithmetic branching programs (`NoncommABPData ℚ`, `NoncommABPPairData ℚ`), reusing the shared
coefficient-parametric layered ABP serialization and block-subtraction machinery in
`RazShpilkaPIT.LayeredPolyTime`, the shared rational modular reduction `ratToMod` in
`Complexity.PolyTime.Rat.Mod`, and the runtime-modulus engine in `RazShpilkaPIT.RatModPolyTime`.
Equivalence (`NoncommABPEquivRat`) applies to well-formed layered pairs sharing variable count and
homogeneous degree (see `RazShpilkaPIT.GeneralRatPolyTime` for general rational ABPs and
`RazShpilkaPIT.FormulaRatPolyTime` for rational non-commutative formulas).

## Main definitions

* `Cslib.Circuits.Arithmetic.encNoncommABPRatData`,
  `Cslib.Circuits.Arithmetic.encNoncommABPRatPairData`: specializations of
  `encNoncommABPDataWith` and `encNoncommABPPairDataWith` to `ℚ` via `encRat` (using the shared
  row-list encoding `Turing.MultiTapeTM.encRatMatrixRows`).
* `Cslib.Circuits.Arithmetic.NoncommABPPITRat`, `Cslib.Circuits.Arithmetic.NoncommABPEquivRat`,
  `Cslib.Circuits.Arithmetic.razShpilkaRatDataIsZero`,
  `Cslib.Circuits.Arithmetic.razShpilkaRatDataEquiv`: languages and polynomial-time deciders for
  layered rational non-commutative ABP PIT and shared-`(numVars, degree)` equivalence.

## Main results

* `Cslib.Circuits.Arithmetic.razShpilkaRatDataIsZero_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaRatDataIsZero_polyTime`: correctness and polynomial-time
  computability for rational layered non-commutative ABP PIT.
* `Cslib.Circuits.Arithmetic.razShpilkaRatDataEquiv_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaRatDataEquiv_polyTime`: correctness and polynomial-time
  computability for rational layered non-commutative ABP equivalence on pairs sharing variable
  count and homogeneous degree.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits FreeAlgebra Turing.MultiTapeTM ComputableInPolyTime

attribute [local fun_prop] polytime_getElem?_getD razShpilkaNatIsZero_polyTime

/-! ### Layered non-commutative ABP PIT and equivalence over `ℚ` -/

section LayeredRat

/-- Encoding of `NoncommABPData ℚ`: structural `ℕ` fields (`numVars`, `degree`, `widths`) in unary
via `encUnary`, rational transition weights in binary via `encRat` (built over
`encRatMatrixRows`). -/
abbrev encNoncommABPRatData : NoncommABPData ℚ ↪ List Bool :=
  encNoncommABPDataWith ℚ encRat

/-- Encoding of `NoncommABPPairData ℚ`: structural `ℕ` fields in unary via `encUnary`, rational
transition weights in binary via `encRat` (built over `encRatMatrixRows`). -/
abbrev encNoncommABPRatPairData : NoncommABPPairData ℚ ↪ List Bool :=
  encNoncommABPPairDataWith ℚ encRat

private example (D : NoncommABPData ℚ) :
    encNoncommABPRatData D =
      encProd encUnary (encProd encUnary (encProd (encList encUnary)
        (encList (encList encRatMatrixRows))))
        (D.numVars, D.degree, D.widths, D.weights) := rfl

/-- Language of well-formed homogeneous layered rational ABPs computing the zero polynomial in
`FreeAlgebra ℚ (Fin D.numVars)`. -/
@[expose] def NoncommABPPITRat : Set (NoncommABPData ℚ) :=
  { D | D.WellFormed ∧ D.toNoncommABP.polynomial = 0 }

/-- Language of well-formed homogeneous layered rational ABP pairs sharing variable count and
homogeneous degree and computing the same polynomial in `FreeAlgebra ℚ (Fin P.numVars)`. -/
@[expose] def NoncommABPEquivRat : Set (NoncommABPPairData ℚ) :=
  { P | P.lhs.WellFormed ∧ P.rhs.WellFormed ∧
    P.lhs.toNoncommABP.polynomial = P.rhs.toNoncommABP.polynomial }

private def checkDenCoprimeRat (p : ℕ) (D : NoncommABPData ℚ) : Bool :=
  D.weights.all fun layer =>
    layer.all fun mat => mat.all fun row => row.all fun q => decide (Nat.gcd q.den p = 1)

private def reduceWeightsRat (p : ℕ) (D : NoncommABPData ℚ) : List (List (List (List ℕ))) :=
  D.weights.map fun layer =>
    layer.map fun mat => mat.map fun row => row.map fun q => ratToMod (max p 1) q

private def layeredCutoff (L : ℕ) : ℕ :=
  (6 * ((L + 1) ^ 3 + 1)) ^ 2 + 1

private def razShpilkaRatModStep (D : NoncommABPData ℚ) (p : ℕ) : Bool :=
  !(decide (Nat.Prime p) && checkDenCoprimeRat p D) ||
    razShpilkaNatIsZero p D.numVars D.degree D.widths (reduceWeightsRat p D)

/-- Deterministic polynomial-time PIT decider for `NoncommABPData ℚ` over `ℚ`. -/
def razShpilkaRatDataIsZero (D : NoncommABPData ℚ) : Bool :=
  D.checkWellFormed &&
  (List.range (layeredCutoff (encNoncommABPRatData D).length)).all fun p =>
    razShpilkaRatModStep D p

private theorem reduceWeightsRat_entry (p : ℕ) (D : NoncommABPData ℚ) (k x l j : ℕ) :
    ((((reduceWeightsRat p D).getD k []).getD x []).getD l []).getD j 0 =
      ratToMod (max p 1) ((((D.weights.getD k []).getD x []).getD l []).getD j 0) := by
  dsimp only [reduceWeightsRat]
  rw [show ([] : List (List (List ℕ))) = [].map _ from rfl, List.getD_map,
    show ([] : List (List ℕ)) = [].map _ from rfl, List.getD_map,
    show ([] : List ℕ) = [].map _ from rfl, List.getD_map,
    ← ratToMod_zero (max p 1), List.getD_map]

private def entryListRat (D : NoncommABPData ℚ) : List ℚ :=
  D.weights.flatten.flatten.flatten

private theorem checkDenCoprimeRat_iff (p : ℕ) (D : NoncommABPData ℚ) :
    checkDenCoprimeRat p D = true ↔ ∀ q ∈ entryListRat D, Nat.Coprime q.den p := by
  simp only [checkDenCoprimeRat, entryListRat, List.all_eq_true, decide_eq_true_eq,
    List.mem_flatten, Nat.Coprime]
  constructor
  · rintro h q ⟨row, ⟨mat, ⟨layer, hl, hm⟩, hr⟩, hq⟩
    exact h layer hl mat hm row hr q hq
  · intro h layer hl mat hm row hr q hq
    exact h q ⟨row, ⟨mat, ⟨layer, hl, hm⟩, hr⟩, hq⟩

private theorem layered_entry_mem_entryList {D : NoncommABPData ℚ} (hwf : D.WellFormed)
    {k : ℕ} (hk : k < D.degree) (x : Fin D.numVars)
    (i : Fin (D.widthAt k)) (j : Fin (D.widthAt (k + 1))) :
    ((((D.weights.getD k []).getD x.val []).getD i.val []).getD j.val 0) ∈ entryListRat D := by
  have hk_len : k < D.weights.length := hwf.weights_length.symm ▸ hk
  have hlayer := hwf.layer_shapes k hk
  have hx_len : x.val < (D.weights.getD k []).length := hlayer.1.symm ▸ x.isLt
  have hmat := hlayer.2 ((D.weights.getD k []).getD x.val []) (List.getD_mem [] hx_len)
  have hi_len : i.val < ((D.weights.getD k []).getD x.val []).length := by
    rw [hmat.1, ← D.widthAt_eq hwf k]
    exact i.isLt
  have hrow := hmat.2 (((D.weights.getD k []).getD x.val []).getD i.val [])
    (List.getD_mem [] hi_len)
  have hj_len : j.val < (((D.weights.getD k []).getD x.val []).getD i.val []).length := by
    rw [hrow, ← D.widthAt_eq hwf (k + 1)]
    exact j.isLt
  refine List.mem_flatten.mpr ⟨_, List.mem_flatten.mpr ⟨_, List.mem_flatten.mpr
    ⟨_, List.getD_mem [] hk_len, List.getD_mem [] hx_len⟩, List.getD_mem [] hi_len⟩,
    List.getD_mem 0 hj_len⟩

private theorem layered_int_pre_map {R : Type*} [CommRing R] {D : NoncommABPData ℚ}
    (hwf : D.WellFormed) {S : ℕ} (f : ℚ → R)
    (hf : ∀ q ∈ entryListRat D, (clearInt S q : R) = (S : R) * f q)
    {k : ℕ} (hk : k ≤ D.degree) (l : Fin (D.widthAt k)) :
    intFreeAlgebraMap R ((D.toNoncommABPWith (clearInt S)).pre k l) =
      algebraMap R (FreeAlgebra R (Fin D.numVars)) ((S : R) ^ k) *
        (D.toNoncommABPWith f).pre k l := by
  induction k with
  | zero =>
    rw [NoncommABP.pre_zero, NoncommABP.pre_zero, map_one, pow_zero, map_one, one_mul]
  | succ k ih =>
    rw [NoncommABP.pre_succ, NoncommABP.pre_succ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hedge : intFreeAlgebraMap R ((D.toNoncommABPWith (clearInt S)).edge k i l) =
        algebraMap R (FreeAlgebra R (Fin D.numVars)) (S : R) *
          (D.toNoncommABPWith f).edge k i l := by
      simp only [NoncommABP.edge, Matrix.of_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Algebra.smul_def, map_mul, intFreeAlgebraMap_algebraMap, intFreeAlgebraMap_ι,
        hf _ (layered_entry_mem_entryList hwf hk x i l), map_mul, Algebra.smul_def, mul_assoc]
    rw [map_mul, ih (Nat.le_of_succ_le hk) i, hedge, pow_succ, map_mul, mul_assoc,
      ← mul_assoc ((D.toNoncommABPWith f).pre k i), ← Algebra.commutes (S : R), mul_assoc,
      mul_assoc]

private theorem layered_int_pre_natAbs_le {D : NoncommABPData ℚ} (hwf : D.WellFormed)
    {S M W : ℕ} (hS_dvd : ∀ q ∈ entryListRat D, q.den ∣ S)
    (hM : ∀ q ∈ entryListRat D, q.num.natAbs ≤ M)
    (hW : ∀ k ≤ D.degree, D.widthAt k ≤ W) :
    ∀ k ≤ D.degree, ∀ (w : FreeMonoid (Fin D.numVars)) (l : Fin (D.widthAt k)),
      (coeff w ((D.toNoncommABPWith (clearInt S)).pre k l)).natAbs ≤ (W * S * M) ^ k := by
  intro k
  induction k with
  | zero =>
    intro _ w l
    rw [NoncommABP.pre_zero, coeff_one, pow_zero]
    by_cases hw : (1 : FreeMonoid (Fin D.numVars)) = w <;> simp [hw]
  | succ k ih =>
    intro hkd w l
    by_cases hlen : w.toList.length = k + 1
    · obtain ⟨v, hv⟩ := FreeMonoid.exists_ofFn_eq w hlen
      rw [← hv, (Fin.snoc_init_self v).symm, FreeMonoid.ofFn_snoc, NoncommABP.coeff_pre_succ]
      refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ =>
        S * M * (W * S * M) ^ k) fun i _ => ?_).trans ?_)
      · rw [Int.natAbs_mul]
        have hq := layered_entry_mem_entryList hwf hkd (v (Fin.last k)) i l
        exact (Nat.mul_le_mul (ih (Nat.le_of_succ_le hkd) _ i)
          (clearInt_spec (hS_dvd _ hq) (hM _ hq)).2.1).trans (le_of_eq (mul_comm _ _))
      · rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, pow_succ']
        exact (Nat.mul_le_mul_right _ (hW k (Nat.le_of_succ_le hkd))).trans (le_of_eq (by ring))
    · simp [((D.toNoncommABPWith (clearInt S)).isHomogeneous_pre (k + 1) l).coeff_eq_zero hlen]

private theorem layered_clearing_witness {D : NoncommABPData ℚ} (hwf : D.WellFormed)
    (w : FreeMonoid (Fin D.numVars)) :
    ∃ z : ℤ,
      ((listDenProd (entryListRat D)) ^ D.degree : ℚ) * coeff w D.toNoncommABP.polynomial =
        (z : ℚ) ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ listDenProd (entryListRat D) →
        (z : ZMod p) =
          (listDenProd (entryListRat D) : ZMod p) ^ D.degree *
            coeff w (D.toNoncommABPWith (ratToZMod p)).polynomial) ∧
      listDenProd (entryListRat D) * z.natAbs < 2 ^ ((encNoncommABPRatData D).length + 1) ^ 3 := by
  set L := (encNoncommABPRatData D).length
  have hentry_len : (encList encRat (entryListRat D)).length ≤ L :=
    (length_encList_flatten_le encRat _).trans <|
      (length_encList_flatten_le (encList encRat) _).trans <|
        (length_encList_flatten_le encRatMatrixRows _).trans <| by
          enc_len [L, encNoncommABPRatData, encNoncommABPDataWith_apply,
            encNoncommABPDataWithFields, encRatMatrixRows]
  set S := listDenProd (entryListRat D)
  obtain ⟨_, hS_dvd, hM⟩ := entryList_clearing_setup (L := L)
    fun q hq => (length_le_encList_of_mem encRat hq).trans hentry_len
  have hW : ∀ k ≤ D.degree, D.widthAt k ≤ L + 1 := fun k _ =>
    (D.widthAt_eq hwf k ▸ getD_nat_le_length_encList_unary D.widths k).trans (by
      enc_len [L, encNoncommABPRatData, encNoncommABPDataWith_apply, encNoncommABPDataWithFields])
  set sink : Fin (D.widthAt D.degree) := ⟨0, by simp [NoncommABPData.widthAt]⟩
  have hmap : ∀ (R : Type) [CommRing R] (f : ℚ → R),
      (∀ q ∈ entryListRat D, (clearInt S q : R) = (S : R) * f q) →
      ((coeff w (D.toNoncommABPWith (clearInt S)).polynomial : ℤ) : R) =
        (S : R) ^ D.degree * coeff w (D.toNoncommABPWith f).polynomial := fun R _ f hf => by
    have h := congrArg (coeff w) (layered_int_pre_map hwf f hf le_rfl sink)
    rwa [coeff_intFreeAlgebraMap, ← Algebra.smul_def, map_smul, smul_eq_mul,
      ← NoncommABP.polynomial_eq_pre_deg, ← NoncommABP.polynomial_eq_pre_deg] at h
  have hS_pow : S ≤ 2 ^ (L * L) :=
    (listDenProd_le_two_pow fun q hq => (length_le_encList_of_mem encRat hq).trans hentry_len).trans
      (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_right L ((length_le_length_encList encRat _).trans hentry_len)))
  have hstep : (L + 1) * S * 2 ^ L ≤ 2 ^ ((L + 1) ^ 2) :=
    (Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le hS_pow) le_rfl).trans
      (by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by nlinarith))
  have hz_pow : (coeff w (D.toNoncommABPWith (clearInt S)).polynomial).natAbs ≤
      2 ^ (L * (L + 1) ^ 2) := by
    rw [NoncommABP.polynomial_eq_pre_deg]
    refine (layered_int_pre_natAbs_le hwf hS_dvd (fun q hq => (hM q hq).1) hW
      D.degree le_rfl w sink).trans ((Nat.pow_le_pow_left hstep _).trans ?_)
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by
      enc_len [L, encNoncommABPRatData, encNoncommABPDataWith_apply, encNoncommABPDataWithFields]))
  refine ⟨coeff w (D.toNoncommABPWith (clearInt S)).polynomial,
    (hmap ℚ id fun q hq => (clearInt_spec (hS_dvd q hq) (hM q hq).1).1.symm).symm,
    fun p _ hpS => hmap (ZMod p) (ratToZMod p) fun q hq =>
      (clearInt_spec (hS_dvd q hq) (hM q hq).1).2.2 p hpS,
    ((Nat.mul_le_mul hS_pow hz_pow).trans (le_of_eq (pow_add 2 _ _).symm)).trans_lt
      (Nat.pow_lt_pow_right (by omega) (by nlinarith))⟩

private theorem razShpilkaRatDataIsZero_correct (D : NoncommABPData ℚ) (hwf : D.WellFormed) :
    (∀ p, p < layeredCutoff (encNoncommABPRatData D).length → p.Prime →
      checkDenCoprimeRat p D = true →
      razShpilkaNatIsZero p D.numVars D.degree D.widths (reduceWeightsRat p D) = true) ↔
    D.toNoncommABP.polynomial = 0 :=
  rat_pit_iff_of_clearing_witness D.toNoncommABP.polynomial
    (fun p => (D.toNoncommABPWith (ratToZMod p)).polynomial)
    (fun p => razShpilkaNatIsZero p D.numVars D.degree D.widths (reduceWeightsRat p D))
    (fun p => checkDenCoprimeRat p D) (listDenProd (entryListRat D))
    (listDenProd_pos (entryListRat D))
    (fun p hp => (checkDenCoprimeRat_iff p D).trans
      (@not_dvd_listDenProd_iff p ⟨hp⟩ (entryListRat D)).symm)
    (fun p _ hcop => by
      have hp1 : max p 1 = p := Nat.max_eq_left (Fact.out : p.Prime).one_lt.le
      rw [razShpilkaNatIsZero_eq (A := D.toNoncommABPWith (ratToZMod p)) D.widths
        (reduceWeightsRat p D) (fun k _ => D.widthAt_eq hwf k) (fun k hk x l j => by
          rw [reduceWeightsRat_entry, hp1]
          exact natCast_ratToMod
            ((checkDenCoprimeRat_iff p D).mp hcop _
              (layered_entry_mem_entryList hwf hk x l j)))]
      change (razShpilkaLayerAt (D.toNoncommABPWith (ratToZMod p)) D.degree).1.isEmpty = true ↔ _
      exact (razShpilka_inv _ _).pivots_isEmpty_iff_polynomial_eq_zero)
    (layered_clearing_witness hwf)

/-- Correctness of `razShpilkaRatDataIsZero`: returns `true` iff `D ∈ NoncommABPPITRat`. -/
theorem razShpilkaRatDataIsZero_eq_true_iff (D : NoncommABPData ℚ) :
    razShpilkaRatDataIsZero D = true ↔ D ∈ NoncommABPPITRat := by
  dsimp only [razShpilkaRatDataIsZero, razShpilkaRatModStep, NoncommABPPITRat, Set.mem_ofPred_eq]
  rw [Bool.and_eq_true, D.checkWellFormed_eq_true_iff, rat_all_primes_eq_true_iff]
  exact and_congr_right (razShpilkaRatDataIsZero_correct D)

@[local fun_prop]
private theorem checkDenCoprimeRat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {D : α → NoncommABPData ℚ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hD : ComputableInPolyTime D encIn encNoncommABPRatData) :
    ComputableInPolyTime (fun z => checkDenCoprimeRat (p z) (D z)) encIn encBool := by
  unfold checkDenCoprimeRat
  polytime

@[local fun_prop]
private theorem razShpilkaRatModStep_polyTime :
    ComputableInPolyTime (fun q : NoncommABPData ℚ × ℕ => razShpilkaRatModStep q.1 q.2)
      (encProd encNoncommABPRatData encUnary) encBool :=
  bool_or.comp ((bool_not.comp (bool_and.comp
    ((unary_decide_prime.comp (snd encNoncommABPRatData encUnary)).prod (by polytime)))).prod
    (by polytime [reduceWeightsRat]))

/-- Polynomial-time computability of `razShpilkaRatDataIsZero`. -/
theorem razShpilkaRatDataIsZero_polyTime :
    ComputableInPolyTime razShpilkaRatDataIsZero encNoncommABPRatData encBool := by
  have hlen := encoding_length encNoncommABPRatData
  have hcut : ComputableInPolyTime
      (fun D => layeredCutoff (encNoncommABPRatData D).length)
      encNoncommABPRatData encUnary := by
    polytime [layeredCutoff]
  have hwf : ComputableInPolyTime (NoncommABPData.checkWellFormed (R := ℚ))
      encNoncommABPRatData encBool :=
    NoncommABPData.checkWellFormed_polyTime ℚ encRat
  polytime [razShpilkaRatDataIsZero]

/-- Deterministic polynomial-time equivalence decider for `NoncommABPPairData ℚ` over `ℚ`,
specializing the shared block-subtraction decider `razShpilkaDataEquivOf`. -/
def razShpilkaRatDataEquiv (P : NoncommABPPairData ℚ) : Bool :=
  razShpilkaDataEquivOf razShpilkaRatDataIsZero P

/-- Correctness of `razShpilkaRatDataEquiv`: returns `true` iff `P ∈ NoncommABPEquivRat`. -/
theorem razShpilkaRatDataEquiv_eq_true_iff (P : NoncommABPPairData ℚ) :
    razShpilkaRatDataEquiv P = true ↔ P ∈ NoncommABPEquivRat :=
  razShpilkaDataEquivOf_eq_true_iff razShpilkaRatDataIsZero_eq_true_iff P

/-- Polynomial-time computability of `razShpilkaRatDataEquiv`. -/
theorem razShpilkaRatDataEquiv_polyTime :
    ComputableInPolyTime razShpilkaRatDataEquiv encNoncommABPRatPairData encBool :=
  razShpilkaDataEquivOf_polyTime encRat razShpilkaRatDataIsZero_polyTime rat_sub rat_neg

end LayeredRat

end Cslib.Circuits.Arithmetic
