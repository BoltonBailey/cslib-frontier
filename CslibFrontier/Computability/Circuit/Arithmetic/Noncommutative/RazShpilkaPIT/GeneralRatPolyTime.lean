/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.GeneralPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.RatModPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Mod
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Deterministic polynomial-time Raz–Shpilka general ABP PIT and equivalence over `ℚ`

This module certifies deterministic polynomial-time (`ComputableInPolyTime`) polynomial identity
testing and equivalence over the rational numbers `ℚ` for general (unlayered, non-homogeneous)
non-commutative arithmetic branching programs (`GeneralNoncommABPData ℚ`,
`GeneralNoncommABPPairData ℚ`), reusing:

* the coefficient-parametric serialization, homogenization tables (`generalLayerWidths`,
  `generalLayerWeights`), and direct-sum equivalence reduction (`razShpilkaGeneralDataEquivOf`)
  in `RazShpilkaPIT.GeneralPolyTime`,
* the shared rational modular reduction `ratToMod` in `Complexity.PolyTime.Rat.Mod`, and
* denominator clearing, prime avoidance, and the runtime-modulus engine (`matMulNat`,
  `constClosureNat`, `razShpilkaNatIsZero`) in `RazShpilkaPIT.RatModPolyTime`.

See `RazShpilkaPIT.FormulaRatPolyTime` for rational non-commutative arithmetic formulas.

## Main definitions

* `Cslib.Circuits.Arithmetic.encGeneralNoncommABPRatData`,
  `Cslib.Circuits.Arithmetic.encGeneralNoncommABPRatPairData`: specializations of
  `encGeneralNoncommABPDataWith` and `encGeneralNoncommABPPairDataWith` to `ℚ` via `encRat`
  (using `Turing.MultiTapeTM.encRatMatrixRows`).
* `Cslib.Circuits.Arithmetic.GeneralNoncommABPPITRat`,
  `Cslib.Circuits.Arithmetic.GeneralNoncommABPEquivRat`,
  `Cslib.Circuits.Arithmetic.razShpilkaGeneralRatDataIsZero`,
  `Cslib.Circuits.Arithmetic.razShpilkaGeneralRatDataEquiv`: languages and polynomial-time
  deciders for general rational non-commutative ABP PIT and equivalence.

## Main results

* `Cslib.Circuits.Arithmetic.razShpilkaGeneralRatDataIsZero_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaGeneralRatDataIsZero_polyTime`: correctness and
  polynomial-time computability for general rational non-commutative ABP PIT.
* `Cslib.Circuits.Arithmetic.razShpilkaGeneralRatDataEquiv_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaGeneralRatDataEquiv_polyTime`: correctness and
  polynomial-time computability for general rational non-commutative ABP equivalence.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits FreeAlgebra Turing.MultiTapeTM ComputableInPolyTime

attribute [local fun_prop] polytime_getElem?_getD razShpilkaNatIsZero_polyTime
  matMulNat_polyTime constClosureNat_polyTime

/-! ### General non-commutative ABP PIT and equivalence over `ℚ` -/

section GeneralRat

/-- Encoding of `GeneralNoncommABPData ℚ`: structural `ℕ` fields (`numVars`, `inner`) in unary via
`encUnary`, rational transition weights in binary via `encRat` (built over `encRatMatrixRows`). -/
abbrev encGeneralNoncommABPRatData : GeneralNoncommABPData ℚ ↪ List Bool :=
  encGeneralNoncommABPDataWith ℚ encRat

/-- Encoding of `GeneralNoncommABPPairData ℚ`: structural `ℕ` fields (`numVars`, `lhsInner`,
`rhsInner`) in unary via `encUnary`, rational weights in binary via `encRat` (built over
`encRatMatrixRows`). -/
abbrev encGeneralNoncommABPRatPairData : GeneralNoncommABPPairData ℚ ↪ List Bool :=
  encGeneralNoncommABPPairDataWith ℚ encRat

private theorem encGeneralRat_apply (G : GeneralNoncommABPData ℚ) :
    encGeneralNoncommABPRatData G =
      encProd encUnary (encProd encUnary (encProd encRatMatrixRows (encList encRatMatrixRows)))
        (G.numVars, G.inner, G.constRows, G.varMats) := rfl

/-- Language of well-formed general non-commutative ABPs computing the zero polynomial in
`FreeAlgebra ℚ (Fin G.numVars)`. -/
@[expose] def GeneralNoncommABPPITRat : Set (GeneralNoncommABPData ℚ) :=
  { G | G.WellFormed ∧ G.toGeneralNoncommABP.polynomial = 0 }

/-- Language of well-formed general rational ABP pairs sharing `numVars` and computing the same
polynomial in `FreeAlgebra ℚ (Fin P.numVars)`. -/
@[expose] def GeneralNoncommABPEquivRat : Set (GeneralNoncommABPPairData ℚ) :=
  { P | P.lhs.WellFormed ∧ P.rhs.WellFormed ∧
    P.lhs.toGeneralNoncommABP.polynomial = P.rhs.toGeneralNoncommABP.polynomial }

private def checkDenCoprimeGeneral (p : ℕ) (G : GeneralNoncommABPData ℚ) : Bool :=
  (G.constRows.all fun row => row.all fun q => decide (Nat.gcd q.den p = 1)) &&
  (G.varMats.all fun mat => mat.all fun row => row.all fun q => decide (Nat.gcd q.den p = 1))

private def entryListGeneral (G : GeneralNoncommABPData ℚ) : List ℚ :=
  G.constRows.flatten ++ G.varMats.flatten.flatten

private def reduceMatRat (p : ℕ) (M : List (List ℚ)) : List (List ℕ) :=
  M.map fun row => row.map fun q => ratToMod (max p 1) q

private def generalStepMatsNat (p : ℕ) (G : GeneralNoncommABPData ℚ) : List (List (List ℕ)) :=
  let N := G.inner + 2
  let T := constClosureNat p N (reduceMatRat p G.constRows)
  let V := G.varMats.map (reduceMatRat p)
  (List.range G.numVars).map fun x => matMulNat p N T (V.getD x [])

private def generalLastMatsNat (p : ℕ) (G : GeneralNoncommABPData ℚ) : List (List (List ℕ)) :=
  let N := G.inner + 2
  let T := constClosureNat p N (reduceMatRat p G.constRows)
  let stepMats := generalStepMatsNat p G
  (List.range G.numVars).map fun x => matMulNat p N (stepMats.getD x []) T

private def razShpilkaGeneralNatMod (p : ℕ) (G : GeneralNoncommABPData ℚ) : Bool :=
  let T := constClosureNat p (G.inner + 2) (reduceMatRat p G.constRows)
  let stepMats := generalStepMatsNat p G
  let lastMats := generalLastMatsNat p G
  ((T.getD 0 []).getD (G.inner + 1) 0 == 0) &&
  (List.range (G.inner + 1)).all fun m =>
    razShpilkaNatIsZero p G.numVars (m + 1) (generalLayerWidths G.inner (m + 1))
      (generalLayerWeights G.numVars G.inner (m + 1) stepMats lastMats)

private def generalCutoff (L : ℕ) : ℕ :=
  (6 * (3 * (L + 2) ^ 3 + 1)) ^ 2 + 1

private def razShpilkaGeneralRatModStep (G : GeneralNoncommABPData ℚ) (p : ℕ) : Bool :=
  !(decide (Nat.Prime p) && checkDenCoprimeGeneral p G) || razShpilkaGeneralNatMod p G

/-- Deterministic polynomial-time PIT decider for `GeneralNoncommABPData ℚ` over `ℚ`. -/
def razShpilkaGeneralRatDataIsZero (G : GeneralNoncommABPData ℚ) : Bool :=
  G.checkWellFormed &&
  (List.range (generalCutoff (encGeneralNoncommABPRatData G).length)).all fun p =>
    razShpilkaGeneralRatModStep G p

private theorem checkDenCoprimeGeneral_iff (p : ℕ) (G : GeneralNoncommABPData ℚ) :
    checkDenCoprimeGeneral p G = true ↔ ∀ q ∈ entryListGeneral G, Nat.Coprime q.den p := by
  simp only [checkDenCoprimeGeneral, entryListGeneral, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_append, List.mem_flatten, Nat.Coprime]
  exact ⟨fun ⟨hc, hv⟩ q hq => hq.elim (fun ⟨_, hr, hq⟩ => hc _ hr _ hq)
      (fun ⟨_, ⟨_, hm, hr⟩, hq⟩ => hv _ hm _ hr _ hq),
    fun h => ⟨fun _ hr _ hq => h _ (Or.inl ⟨_, hr, hq⟩),
      fun _ hm _ hr _ hq => h _ (Or.inr ⟨_, ⟨_, hm, hr⟩, hq⟩)⟩⟩

private theorem const_mem_entryList {G : GeneralNoncommABPData ℚ} (hwf : G.WellFormed)
    (i j : Fin (G.inner + 2)) :
    (G.constRows.getD i.val []).getD j.val 0 ∈ entryListGeneral G := by
  have hi := List.getD_mem []
    (show i.val < G.constRows.length from hwf.constRows_upperTri.length_eq.symm ▸ i.isLt)
  have hj := List.getD_mem 0
    (show j.val < (G.constRows.getD i.val []).length from
      (hwf.constRows_upperTri.row_length_eq _ hi).symm ▸ j.isLt)
  exact List.mem_append_left _ (List.mem_flatten.mpr ⟨_, hi, hj⟩)

private theorem var_mem_entryList {G : GeneralNoncommABPData ℚ} (hwf : G.WellFormed)
    (x : Fin G.numVars) (i j : Fin (G.inner + 2)) :
    ((G.varMats.getD x.val []).getD i.val []).getD j.val 0 ∈ entryListGeneral G := by
  have hx := List.getD_mem [] (show x.val < G.varMats.length from hwf.varMats_length.symm ▸ x.isLt)
  have htri := hwf.varMats_upperTri _ hx
  have hi := List.getD_mem []
    (show i.val < (G.varMats.getD x.val []).length from htri.length_eq.symm ▸ i.isLt)
  have hj := List.getD_mem 0
    (show j.val < ((G.varMats.getD x.val []).getD i.val []).length from
      (htri.row_length_eq _ hi).symm ▸ j.isLt)
  exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_flatten.mpr ⟨_, hx, hi⟩, hj⟩)

private theorem matrix_map_pow_smul {N : ℕ} {A B : Type*} [Semiring A] [Semiring B]
    (f : A →+* B) (M : Matrix (Fin N) (Fin N) A) (E : Matrix (Fin N) (Fin N) B) (s : B)
    (hs : ∀ b, s * b = b * s) (hM : ∀ i j, f (M i j) = s * E i j) :
    ∀ (r : ℕ) (i j : Fin N), f ((M ^ r) i j) = s ^ r * (E ^ r) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | r + 1, i, j => by
    rw [pow_succ' M, pow_succ' s, pow_succ' E, Matrix.mul_apply, Matrix.mul_apply, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, hM i k, matrix_map_pow_smul f M E s hs hM r k j, mul_assoc,
      ← mul_assoc (E i k), ← (Commute.pow_left (hs _) r).eq, mul_assoc, ← mul_assoc]

private theorem general_clearing_sum_eq {R : Type*} [CommRing R] {G : GeneralNoncommABPData ℚ}
    (hwf : G.WellFormed) {S : ℕ} (f : ℚ → R)
    (hf : ∀ q ∈ entryListGeneral G, (clearInt S q : R) = (S : R) * f q)
    (w : FreeMonoid (Fin G.numVars)) :
    ((∑ r : Fin (G.inner + 2), ((S ^ (G.inner + 1 - r.val) : ℕ) : ℤ) *
        coeff w (((G.toGeneralNoncommABPWith (clearInt S)).edgeMatrix ^ r.val) 0
          (Fin.last (G.inner + 1))) : ℤ) : R) =
      (S : R) ^ (G.inner + 1) * coeff w (G.toGeneralNoncommABPWith f).polynomial := by
  have hE : ∀ i j, intFreeAlgebraMap R ((G.toGeneralNoncommABPWith (clearInt S)).edgeMatrix i j) =
      algebraMap R _ (S : R) * (G.toGeneralNoncommABPWith f).edgeMatrix i j := fun i j => by
    simp only [GeneralNoncommABP.edgeMatrix, GeneralNoncommABP.edge, Matrix.of_apply,
      map_add, map_sum, mul_add, Finset.mul_sum]
    congr 1
    · rw [intFreeAlgebraMap_algebraMap]
      split_ifs
      · rw [hf _ (const_mem_entryList hwf i j), map_mul]
      · simp
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Algebra.smul_def, map_mul, intFreeAlgebraMap_algebraMap, intFreeAlgebraMap_ι,
        Algebra.smul_def]
      split_ifs
      · rw [hf _ (var_mem_entryList hwf x i j), map_mul, mul_assoc]
      · simp
  rw [GeneralNoncommABP.polynomial, GeneralNoncommABP.pathSum, Matrix.sum_apply, Finset.sum_range,
    map_sum, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hc := congrArg (coeff w) (matrix_map_pow_smul (intFreeAlgebraMap R) _ _
    (algebraMap R _ (S : R)) (fun b => Algebra.commutes (S : R) b) hE r.val 0 (Fin.last _))
  rw [coeff_intFreeAlgebraMap, ← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul] at hc
  rw [Int.cast_mul, Int.cast_natCast, hc, ← mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul,
    ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp r.isLt), Nat.cast_pow]

private theorem general_int_pow_natAbs_le {G : GeneralNoncommABPData ℚ} (hwf : G.WellFormed)
    {S M : ℕ} (hS_dvd : ∀ q ∈ entryListGeneral G, q.den ∣ S)
    (hM : ∀ q ∈ entryListGeneral G, q.num.natAbs ≤ M) :
    ∀ r w i j,
      (coeff w (((G.toGeneralNoncommABPWith (clearInt S)).edgeMatrix ^ r) i j)).natAbs ≤
        (2 * (G.inner + 2) * S * M) ^ r
  | 0, w, i, j => by
    by_cases h : i = j <;> by_cases hw : (1 : FreeMonoid (Fin G.numVars)) = w <;>
      simp [h, coeff_one, hw]
  | r + 1, w, i, j => by
    let A := G.toGeneralNoncommABPWith (clearInt S)
    have hbd : ∀ (k : Fin (G.inner + 2)) {q : ℚ}, q ∈ entryListGeneral G →
        (if i.val < k.val then clearInt S q else 0).natAbs ≤ S * M := fun k {q} hq => by
      split_ifs <;> simp [(clearInt_spec (hS_dvd q hq) (hM q hq)).2.1]
    rw [pow_succ', Matrix.mul_apply, map_sum]
    refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ =>
      2 * S * M * (2 * (G.inner + 2) * S * M) ^ r) fun k _ => ?_).trans ?_)
    · have ih := general_int_pow_natAbs_le hwf hS_dvd hM r
      have hcw : (A.constWeight i k).natAbs ≤ S * M := hbd k (const_mem_entryList hwf i k)
      change (coeff w (A.edge i k * (A.edgeMatrix ^ r) k j)).natAbs ≤ _
      rcases hlist : w.toList with _ | ⟨x, xs⟩
      · have hw : w = 1 :=
          (FreeMonoid.ofList_toList w).symm.trans (congrArg FreeMonoid.ofList hlist)
        rw [hw, A.coeff_one_edge_mul, Int.natAbs_mul]
        exact (Nat.mul_le_mul hcw (ih 1 k j)).trans (Nat.mul_le_mul_right _ (by nlinarith))
      · have hw : w = FreeMonoid.of x * FreeMonoid.ofList xs :=
          (FreeMonoid.ofList_toList w).symm.trans (congrArg FreeMonoid.ofList hlist)
        have hvw : (A.varWeight x i k).natAbs ≤ S * M := hbd k (var_mem_entryList hwf x i k)
        rw [hw, A.coeff_of_mul_edge_mul]
        refine (Int.natAbs_add_le _ _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_mul]
        have h1 := Nat.mul_le_mul hcw (ih (FreeMonoid.of x * FreeMonoid.ofList xs) k j)
        have h2 := Nat.mul_le_mul hvw (ih (FreeMonoid.ofList xs) k j)
        dsimp only [A] at h1 h2 ⊢
        nlinarith
    · rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, pow_succ']
      exact le_of_eq (by ring)

private theorem general_clearing_witness {G : GeneralNoncommABPData ℚ} (hwf : G.WellFormed)
    (w : FreeMonoid (Fin G.numVars)) :
    ∃ z : ℤ,
      ((listDenProd (entryListGeneral G)) ^ (G.inner + 1) : ℚ) *
        coeff w G.toGeneralNoncommABP.polynomial = (z : ℚ) ∧
      (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ listDenProd (entryListGeneral G) →
        (z : ZMod p) =
          (listDenProd (entryListGeneral G) : ZMod p) ^ (G.inner + 1) *
            coeff w (G.toGeneralNoncommABPWith (ratToZMod p)).polynomial) ∧
      listDenProd (entryListGeneral G) * z.natAbs <
        2 ^ (3 * ((encGeneralNoncommABPRatData G).length + 2) ^ 3) := by
  set L := (encGeneralNoncommABPRatData G).length
  have hi_le : G.inner ≤ L := by enc_len [L, encGeneralRat_apply]
  have hc_len := (length_encList_flatten_le encRat G.constRows).trans
    (by enc_len [L, encGeneralRat_apply] : (encRatMatrixRows G.constRows).length ≤ L)
  have hv_len := (length_encList_flatten_le encRat G.varMats.flatten).trans <|
    (length_encList_flatten_le (encList encRat) G.varMats).trans
      (by enc_len [L, encGeneralRat_apply] : (encList encRatMatrixRows G.varMats).length ≤ L)
  have hq_len : ∀ q ∈ entryListGeneral G, (encRat q).length ≤ L := fun q hq =>
    (List.mem_append.mp hq).elim (fun h => (length_le_encList_of_mem encRat h).trans hc_len)
      (fun h => (length_le_encList_of_mem encRat h).trans hv_len)
  set S := listDenProd (entryListGeneral G)
  obtain ⟨_, hS_dvd, hM⟩ := entryList_clearing_setup hq_len
  refine ⟨_, (general_clearing_sum_eq hwf id
      (fun q hq => (clearInt_spec (hS_dvd q hq) (hM q hq).1).1.symm) w).symm,
    fun p _ hpS => general_clearing_sum_eq hwf (ratToZMod p)
      (fun q hq => (clearInt_spec (hS_dvd q hq) (hM q hq).1).2.2 p hpS) w, ?_⟩
  set B := 2 * (G.inner + 2) * S * 2 ^ L
  have hz_b : (∑ r : Fin (G.inner + 2), ((S ^ (G.inner + 1 - r.val) : ℕ) : ℤ) *
        coeff w (((G.toGeneralNoncommABPWith (clearInt S)).edgeMatrix ^ r.val) 0
          (Fin.last (G.inner + 1)))).natAbs ≤ (G.inner + 2) * B ^ (G.inner + 1) := by
    refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ =>
      B ^ (G.inner + 1)) fun r _ => ?_).trans (by simp))
    have hSB : S ≤ B := (Nat.le_mul_of_pos_left S (by omega : 0 < 2 * (G.inner + 2))).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hSB _)
      (general_int_pow_natAbs_le hwf hS_dvd (fun q hq => (hM q hq).1) r.val w 0
        (Fin.last _))).trans_eq (by rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp r.isLt)])
  have hS_pow : S ≤ 2 ^ (2 * L ^ 2) := (listDenProd_le_two_pow hq_len).trans <|
    Nat.pow_le_pow_right (by omega) <| by
      have := (length_le_length_encList encRat _).trans hc_len
      have := (length_le_length_encList encRat _).trans hv_len
      rw [entryListGeneral, List.length_append]
      nlinarith
  have hN_pow : G.inner + 2 ≤ 2 ^ (L + 2) := (by omega : G.inner + 2 ≤ L + 2).trans
    Nat.lt_two_pow_self.le
  have hB_pow : B ≤ 2 ^ (3 * (L + 1) ^ 2) :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN_pow) hS_pow) le_rfl).trans <| by
      rw [← pow_succ', ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hBp : B ^ (G.inner + 1) ≤ 2 ^ (3 * (L + 1) ^ 3) :=
    ((Nat.pow_le_pow_left hB_pow _).trans (Nat.pow_le_pow_right (by positivity)
      (by omega : G.inner + 1 ≤ L + 1))).trans_eq (by rw [← pow_mul, show
        3 * (L + 1) ^ 2 * (L + 1) = 3 * (L + 1) ^ 3 by ring])
  exact (Nat.mul_le_mul_left S hz_b).trans_lt <|
    ((Nat.mul_le_mul hS_pow (Nat.mul_le_mul hN_pow hBp)).trans_eq
      (by rw [← pow_add, ← pow_add])).trans_lt (Nat.pow_lt_pow_right (by omega) (by nlinarith))

private theorem reduceMatRat_entry {m p : ℕ} [NeZero p] {mat : List (List ℚ)}
    (htri : UpperTriMat m mat)
    (hcop : ∀ u v : Fin m, Nat.Coprime ((mat.getD u.val []).getD v.val 0).den p) (u v : Fin m) :
    ((((reduceMatRat p mat).getD u.val []).getD v.val 0 : ℕ) : ZMod p) =
      if u.val < v.val then ratToZMod p ((mat.getD u.val []).getD v.val 0) else 0 := by
  have hp1 : max p 1 = p := Nat.max_eq_left (NeZero.one_le (n := p))
  dsimp only [reduceMatRat]
  rw [show ([] : List ℕ) = [].map _ from rfl, List.getD_map, ← ratToMod_zero (max p 1),
    List.getD_map, hp1]
  by_cases huv : u.val < v.val
  · simp only [huv, ↓reduceIte]
    exact natCast_ratToMod (hcop u v)
  · rw [htri.strictUpperTri u.val v.val u.isLt (Nat.not_lt.mp huv), ratToMod_zero]
    simp [huv]

private theorem razShpilkaGeneralNatMod_eq {G : GeneralNoncommABPData ℚ} (hwf : G.WellFormed)
    {p : ℕ} [Fact p.Prime] (hcop : ∀ q ∈ entryListGeneral G, Nat.Coprime q.den p) :
    razShpilkaGeneralNatMod p G = true ↔
      (G.toGeneralNoncommABPWith (ratToZMod p)).polynomial = 0 := by
  set A := G.toGeneralNoncommABPWith (ratToZMod p)
  have hT : ∀ i j : Fin (G.inner + 2),
      (((constClosureNat p (G.inner + 2) (reduceMatRat p G.constRows)).getD i.val []).getD
        j.val 0 : ZMod p) = A.constClosure i j :=
    constClosureNat_entry fun u v =>
      reduceMatRat_entry hwf.constRows_upperTri
        (fun a b => hcop _ (const_mem_entryList hwf a b)) u v
  have hstep : ∀ (x : Fin G.numVars) (u v : Fin (G.inner + 2)),
      ((((generalStepMatsNat p G).getD x.val []).getD u.val []).getD v.val 0 : ZMod p) =
        (A.constClosure * A.varWeight x) u v := fun x u v => by
    dsimp only [generalStepMatsNat]
    rw [getD_range_map_lt _ _ x.isLt, matMulNat_entry _ _ u.isLt v.isLt,
      show ([] : List (List ℕ)) = reduceMatRat p [] from rfl,
      List.getD_map (f := reduceMatRat p), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => by
      rw [hT u k, reduceMatRat_entry (hwf.varMats_upperTri _
        (List.getD_mem [] (show x.val < G.varMats.length from hwf.varMats_length.symm ▸ x.isLt)))
        (fun a b => hcop _ (var_mem_entryList hwf x a b)) k v]
      rfl
  have hlast : ∀ (x : Fin G.numVars) (u v : Fin (G.inner + 2)),
      ((((generalLastMatsNat p G).getD x.val []).getD u.val []).getD v.val 0 : ZMod p) =
        (A.constClosure * A.varWeight x * A.constClosure) u v := fun x u v => by
    dsimp only [generalLastMatsNat]
    rw [getD_range_map_lt _ _ x.isLt, matMulNat_entry _ _ u.isLt v.isLt, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hstep x u k, hT k v]
  have hT0 := hT 0 (Fin.last (G.inner + 1))
  simp only [Fin.val_zero, Fin.val_last] at hT0
  dsimp only [razShpilkaGeneralNatMod]
  rw [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, A.polynomial_eq_zero_iff,
    ← ZMod.val_natCast_of_lt (constClosureNat_entry_lt (Fact.out : p.Prime).pos _
      (by omega : 0 < G.inner + 2) (by omega : G.inner + 1 < G.inner + 2)), hT0, ZMod.val_eq_zero]
  simp only [List.mem_range]
  refine and_congr_right fun _ => forall₂_congr fun m _ => ?_
  rw [razShpilkaNatIsZero_eq (A := A.toNoncommABP (m + 1) (Nat.succ_pos m)) _ _
    (fun _ hk => generalLayerWidths_eq A (Nat.succ_pos m) hk)
    (fun _ hk => generalLayerWeights_eq_toNoncommABP Nat.cast A hstep hlast _ hk)]
  exact (razShpilka_inv _ _).pivots_isEmpty_iff_polynomial_eq_zero

/-- Correctness of `razShpilkaGeneralRatDataIsZero`: returns `true` iff
`G ∈ GeneralNoncommABPPITRat`. -/
theorem razShpilkaGeneralRatDataIsZero_eq_true_iff (G : GeneralNoncommABPData ℚ) :
    razShpilkaGeneralRatDataIsZero G = true ↔ G ∈ GeneralNoncommABPPITRat := by
  dsimp only [razShpilkaGeneralRatDataIsZero, razShpilkaGeneralRatModStep,
    GeneralNoncommABPPITRat, Set.mem_ofPred_eq]
  rw [Bool.and_eq_true, G.checkWellFormed_eq_true_iff, rat_all_primes_eq_true_iff]
  refine and_congr_right fun hwf => rat_pit_iff_of_clearing_witness
    G.toGeneralNoncommABP.polynomial (fun p => (G.toGeneralNoncommABPWith (ratToZMod p)).polynomial)
    (fun p => razShpilkaGeneralNatMod p G) (fun p => checkDenCoprimeGeneral p G)
    _ (listDenProd_pos _)
    (fun p hp => (checkDenCoprimeGeneral_iff p G).trans
      (@not_dvd_listDenProd_iff p ⟨hp⟩ _).symm)
    (fun p _ hcop => razShpilkaGeneralNatMod_eq hwf ((checkDenCoprimeGeneral_iff p G).mp hcop))
    (general_clearing_witness hwf)

@[local fun_prop]
private theorem generalStepMatsNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {G : α → GeneralNoncommABPData ℚ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hG : ComputableInPolyTime G encIn encGeneralNoncommABPRatData) :
    ComputableInPolyTime (fun z => generalStepMatsNat (p z) (G z))
      encIn (encList encUnaryMat) := by
  polytime [generalStepMatsNat, reduceMatRat]

@[local fun_prop]
private theorem generalLastMatsNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {G : α → GeneralNoncommABPData ℚ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hG : ComputableInPolyTime G encIn encGeneralNoncommABPRatData) :
    ComputableInPolyTime (fun z => generalLastMatsNat (p z) (G z))
      encIn (encList encUnaryMat) := by
  polytime [generalLastMatsNat, reduceMatRat]

@[local fun_prop]
private theorem checkDenCoprimeGeneral_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {G : α → GeneralNoncommABPData ℚ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hG : ComputableInPolyTime G encIn encGeneralNoncommABPRatData) :
    ComputableInPolyTime (fun z => checkDenCoprimeGeneral (p z) (G z)) encIn encBool := by
  unfold checkDenCoprimeGeneral
  polytime

@[local fun_prop]
private theorem generalLayerMatNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {inner d k : α → ℕ} {stepM lastM : α → List (List ℕ)}
    (hi : ComputableInPolyTime inner encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hs : ComputableInPolyTime stepM encIn encUnaryMat)
    (hl : ComputableInPolyTime lastM encIn encUnaryMat) :
    ComputableInPolyTime (fun z => generalLayerMat (inner z) (d z) (k z) (stepM z) (lastM z))
      encIn encUnaryMat := by
  polytime [generalLayerMat]

@[local fun_prop]
private theorem generalLayerWeightsNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {n inner d : α → ℕ} {stepMats lastMats : α → List (List (List ℕ))}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hi : ComputableInPolyTime inner encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hs : ComputableInPolyTime stepMats encIn (encList encUnaryMat))
    (hl : ComputableInPolyTime lastMats encIn (encList encUnaryMat)) :
    ComputableInPolyTime
      (fun z => generalLayerWeights (n z) (inner z) (d z) (stepMats z) (lastMats z))
      encIn (encList (encList encUnaryMat)) := by
  polytime [generalLayerWeights]

@[local fun_prop]
private theorem razShpilkaGeneralRatModStep_polyTime :
    ComputableInPolyTime
      (fun q : GeneralNoncommABPData ℚ × ℕ => razShpilkaGeneralRatModStep q.1 q.2)
      (encProd encGeneralNoncommABPRatData encUnary) encBool :=
  bool_or.comp ((bool_not.comp (bool_and.comp
    ((unary_decide_prime.comp (snd encGeneralNoncommABPRatData encUnary)).prod (by polytime)))).prod
    (bool_and.comp ((by polytime [reduceMatRat] : ComputableInPolyTime
        (fun q : GeneralNoncommABPData ℚ × ℕ =>
          ((constClosureNat q.2 (q.1.inner + 2)
            (reduceMatRat q.2 q.1.constRows)).getD 0 []).getD (q.1.inner + 1) 0 == 0)
        (encProd encGeneralNoncommABPRatData encUnary) encBool).prod
      (by polytime [generalLayerWidths] :
        ComputableInPolyTime (fun q : GeneralNoncommABPData ℚ × ℕ =>
          (List.range (q.1.inner + 1)).all fun m =>
            razShpilkaNatIsZero q.2 q.1.numVars (m + 1) (generalLayerWidths q.1.inner (m + 1))
              (generalLayerWeights q.1.numVars q.1.inner (m + 1)
                (generalStepMatsNat q.2 q.1) (generalLastMatsNat q.2 q.1)))
        (encProd encGeneralNoncommABPRatData encUnary) encBool))))

/-- Polynomial-time computability of `razShpilkaGeneralRatDataIsZero`. -/
theorem razShpilkaGeneralRatDataIsZero_polyTime :
    ComputableInPolyTime razShpilkaGeneralRatDataIsZero encGeneralNoncommABPRatData encBool := by
  have hcut1 : ComputableInPolyTime generalCutoff encUnary encUnary := by
    polytime [generalCutoff]
  have hcut : ComputableInPolyTime
      (fun G => generalCutoff (encGeneralNoncommABPRatData G).length)
      encGeneralNoncommABPRatData encUnary :=
    hcut1.comp (encoding_length encGeneralNoncommABPRatData)
  have hwf : ComputableInPolyTime (GeneralNoncommABPData.checkWellFormed (R := ℚ))
      encGeneralNoncommABPRatData encBool :=
    GeneralNoncommABPData.checkWellFormed_polyTime ℚ encRat (by polytime)
  polytime [razShpilkaGeneralRatDataIsZero]

/-- Deterministic polynomial-time equivalence decider for `GeneralNoncommABPPairData ℚ` over `ℚ`,
specializing the shared direct-sum subtraction decider `razShpilkaGeneralDataEquivOf`. -/
def razShpilkaGeneralRatDataEquiv (P : GeneralNoncommABPPairData ℚ) : Bool :=
  razShpilkaGeneralDataEquivOf razShpilkaGeneralRatDataIsZero P

/-- Correctness of `razShpilkaGeneralRatDataEquiv`: returns `true` iff
`P ∈ GeneralNoncommABPEquivRat`. -/
theorem razShpilkaGeneralRatDataEquiv_eq_true_iff (P : GeneralNoncommABPPairData ℚ) :
    razShpilkaGeneralRatDataEquiv P = true ↔ P ∈ GeneralNoncommABPEquivRat :=
  razShpilkaGeneralDataEquivOf_eq_true_iff razShpilkaGeneralRatDataIsZero_eq_true_iff P

/-- Polynomial-time computability of `razShpilkaGeneralRatDataEquiv`. -/
theorem razShpilkaGeneralRatDataEquiv_polyTime :
    ComputableInPolyTime razShpilkaGeneralRatDataEquiv encGeneralNoncommABPRatPairData encBool :=
  razShpilkaGeneralDataEquivOf_polyTime encRat razShpilkaGeneralRatDataIsZero_polyTime
    (by polytime) rat_add rat_neg

end GeneralRat

end Cslib.Circuits.Arithmetic
