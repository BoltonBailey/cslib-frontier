/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Extension
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ExtensionValue
public import CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACE
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.Accumulate
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Collapse
import CslibFrontier.Computability.Complexity.Classes.Space.Image
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.PolyTime.GaloisRingArithmetic
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Any proof of `P ≠ NP`, or of `P ≠ PSPACE`, needs non-algebrizing techniques

[Aaronson and Wigderson][AaronsonWigderson2009], Theorem 5.1: there are an oracle `A` and an
extension `Ã` of it with `NP^Ã ⊆ P^A`. In the sense of their Definition 2.3, the separation `NP ⊄ P`
therefore does not algebrize: it fails when `NP` alone is given access to the extension.

The proof follows the source. Take `A` complete for `PSPACE` and `Ã` its multilinear extension.
The multilinear extension of a language in `PSPACE` is in `PSPACE`
(`Cslib.Complexity.ExtensionOracle.language_multilinear_mem_PSPACE`), the observation that the
source credits to [Babai, Fortnow and Lund][BabaiFortnowLund1991]. Every oracle language reduces
to the language of each of its extensions
(`Cslib.Complexity.ExtensionOracle.polyTimeReducible_language`), so `Ã` is complete for `PSPACE`
as well, and `NP^Ã = PSPACE = P^A`
(`Cslib.Complexity.NPWithOracle_language_multilinear_eq_PWithOracle`).

The language of an extension oracle answers one bit of a value. The source's machines receive the
whole value, and the inclusion holds for them too, since whole values are obtained from the
language in polynomial time
(`CslibFrontier.Computability.Complexity.Classes.Oracle.ExtensionValue`).

## Polynomial space

Theorem 5.2 of the source is `PSPACE^{Ã[poly]} = P^A`, so the separation `PSPACE ⊄ P` does not
algebrize either. For the same `A` and `Ã`, the language of `Ã` is in `PSPACE`, and an oracle in
`PSPACE` adds nothing to `PSPACE` (`Cslib.Complexity.PSPACEWithOracle_eq_PSPACE`). The `[poly]`
of the source lets a machine ask about polynomially many variables over fields of order
`2 ^ O(m)`. `Cslib.Complexity.PSPACEWithOracle` charges the request being written to the space
bound, so here every request has polynomial length, which covers those. Requests are for one bit
of a value; polynomial space with whole values is not treated.

## Deciding the extension in polynomial space

Queries of an extension oracle are coded as in
`CslibFrontier/Computability/Complexity/Classes/Oracle/Extension.lean`: a prime `p` and a monic
irreducible `f` name a field, and a request asks for one bit of one coefficient of the value at a
point over it. A machine deciding the language of the extension checks that its input codes such a
request: `p` is prime (`Cslib.Complexity.primes_mem_P`), the coefficient lists are reduced, and
`f` is irreducible, which fails exactly when `ZMod p` modulo `f` has zero divisors, a property in
`NP`. The value at a point with `m` coordinates is a sum over the `2 ^ m` points of the cube: a
point whose word is in `A` contributes the product of the coordinates and their complements that
it selects. So each coefficient of the value is a sum of `2 ^ m` residues modulo `p`, which is
added up one term at a time
(`Cslib.Complexity.CountingSimulation.computableInPolySpace_modSum`). Each product is computed in
polynomial time by arithmetic modulo `p` and `f`
(`Cslib.GaloisRingArith.computableInPolyTime_prodMod`).

## Main results

* `Cslib.Complexity.ExtensionOracle.language_multilinear_mem_PSPACE`: the multilinear extension
  of a language in `PSPACE` is in `PSPACE`.
* `Cslib.Complexity.ExtensionOracle.polyTimeReducible_language`: an oracle language reduces to the
  language of each of its extensions.
* `Cslib.Complexity.NPWithOracle_language_multilinear_eq_PWithOracle`: for `A` complete for
  `PSPACE` and `Ã` its multilinear extension, `NP^Ã = P^A`.
* `Cslib.Complexity.exists_NPWithOracle_extension_subset_PWithOracle`: Theorem 5.1.
* `Cslib.Complexity.exists_NPWithFunctionOracle_valueOracle_subset_PWithOracle`: the same when each
  request receives the whole value at a point.
* `Cslib.Complexity.PSPACEWithOracle_language_multilinear_eq_PWithOracle`: for `A` complete for
  `PSPACE` and `Ã` its multilinear extension, `PSPACE^Ã = P^A`.
* `Cslib.Complexity.exists_PSPACEWithOracle_extension_eq_PWithOracle`: Theorem 5.2.

## References

* [S. Aaronson and A. Wigderson, *Algebrization: a new barrier in complexity theory*]
  [AaronsonWigderson2009], Theorems 5.1 and 5.2.
* [L. Babai, L. Fortnow, C. Lund, *Non-deterministic exponential time has two-prover interactive
  protocols*][BabaiFortnowLund1991]
-/

public section

namespace Cslib.Complexity

open Polynomial BitString Turing.MultiTapeTM GaloisRingArith

/-! ### Reduced coefficient lists -/

/-- A coefficient list brought to reduced form: `deg f` coordinates below the modulus. -/
private def normalForm (n : ℕ) (fl c : List ℕ) : List ℕ := addSmulMod n fl (zero fl) 1 c

private theorem length_normalForm (n : ℕ) (fl c : List ℕ) :
    (normalForm n fl c).length = fl.length :=
  length_addSmulMod ..

private theorem lt_of_mem_normalForm {n : ℕ} (hn : 0 < n) {fl c : List ℕ} {x : ℕ}
    (hx : x ∈ normalForm n fl c) : x < n :=
  lt_of_mem_addSmulMod hn hx

private theorem modVal_normalForm (n : ℕ) (fl c : List ℕ) :
    modVal n fl (normalForm n fl c) = modVal n fl c := by
  rw [normalForm, modVal_addSmulMod, modVal_zero, Nat.cast_one, one_mul, zero_add]

private theorem normalForm_eq_self {n : ℕ} (hn : 0 < n) {fl c : List ℕ}
    (hc : c.length = fl.length) (h : ∀ x ∈ c, x < n) : normalForm n fl c = c :=
  eq_of_modVal_eq (length_normalForm ..) hc (fun _ => lt_of_mem_normalForm hn) h
    (modVal_normalForm ..)

private theorem eq_zero_iff_modVal_eq_zero {n : ℕ} (hn : 0 < n) {fl c : List ℕ}
    (hc : c.length = fl.length) (h : ∀ x ∈ c, x < n) : c = zero fl ↔ modVal n fl c = 0 :=
  ⟨fun e => e ▸ modVal_zero, fun e => eq_of_modVal_eq hc (length_zero fl) h
    (fun x hx => by simp [zero] at hx; omega) (e.trans modVal_zero.symm)⟩

private theorem mulMod_eq_zero_iff {n : ℕ} (hn : 0 < n) (fl a b : List ℕ) :
    mulMod n fl a b = zero fl ↔ modVal n fl a * modVal n fl b = 0 := by
  rw [eq_zero_iff_modVal_eq_zero hn (length_mulMod ..) fun _ => lt_of_mem_mulMod hn,
    modVal_mulMod hn]

private theorem computableInPolyTime_normalForm {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    {fl c : α → List ℕ} (hn : ComputableInPolyTime n enc encNat)
    (hfl : ComputableInPolyTime fl enc (encList encNat))
    (hc : ComputableInPolyTime c enc (encList encNat)) :
    ComputableInPolyTime (fun a => normalForm (n a) (fl a) (c a)) enc (encList encNat) :=
  computableInPolyTime_addSmulMod hn hfl (computableInPolyTime_zero hfl)
    (ComputableInPolyTime.const 1) hc

/-! ### Irreducibility of the modulus -/

/-- A pair of coefficient lists witnessing zero divisors in `ℤ / n` modulo the polynomial. -/
private abbrev IsZeroDivisorPair (n : ℕ) (fl : List ℕ) (ab : List ℕ × List ℕ) : Prop :=
  normalForm n fl ab.1 ≠ zero fl ∧ normalForm n fl ab.2 ≠ zero fl ∧ mulMod n fl ab.1 ab.2 = zero fl

/-- For a prime `p` and a polynomial of positive degree, the polynomial is irreducible modulo `p`
exactly when the quotient has no zero divisors. -/
private theorem irreducible_iff_not_exists_zeroDivisorPair {p : ℕ} (hp : p.Prime) {fl : List ℕ}
    (hfl : fl ≠ []) : Irreducible ((monicOf fl).map (Int.castRingHom (ZMod p))) ↔
      ¬ ∃ ab, IsZeroDivisorPair p fl ab := by
  have : Fact p.Prime := ⟨hp⟩
  have hm : ((monicOf fl).map (Int.castRingHom (ZMod p))).Monic := (monic_monicOf fl).map _
  have : Nontrivial (ModRing p fl) := AdjoinRoot.nontrivial _ <| by
    simp [degree_eq_natDegree hm.ne_zero, (monic_monicOf fl).natDegree_map, natDegree_monicOf,
      (List.length_pos_iff.mpr hfl).ne']
  have hzero (c : List ℕ) : normalForm p fl c = zero fl ↔ modVal p fl c = 0 :=
    (eq_zero_iff_modVal_eq_zero hp.pos (length_normalForm ..) fun _ =>
      lt_of_mem_normalForm hp.pos).trans (by rw [modVal_normalForm])
  simp only [IsZeroDivisorPair, ne_eq, hzero, mulMod_eq_zero_iff hp.pos]
  rw [irreducible_iff_prime, ← Ideal.span_singleton_prime hm.ne_zero,
    ← Ideal.Quotient.isDomain_iff_prime]
  change IsDomain (ModRing p fl) ↔ _
  refine ⟨fun _ ⟨_, ha, hb, h⟩ => (mul_eq_zero.mp h).elim ha hb, fun h =>
    @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {x y} hxy => by_contra fun hne =>
      let ⟨a, _, _, ha⟩ := exists_modVal_eq x
      let ⟨b, _, _, hb⟩ := exists_modVal_eq y
      h ⟨(a, b), ha ▸ (not_or.mp hne).1, hb ▸ (not_or.mp hne).2, ha ▸ hb ▸ hxy⟩⟩⟩

/-! ### The words of queries -/

/-- The fields of a word are those of a query: the characteristic is prime, the modulus is not
constant, all coefficient lists are reduced, and the modulus is irreducible. -/
private def IsQueryData (d : ExtensionQueryData) : Prop :=
  d.characteristic.Prime ∧ d.modulus ≠ [] ∧
    normalForm d.characteristic d.modulus d.modulus = d.modulus ∧
    d.point.map (normalForm d.characteristic d.modulus) = d.point ∧
    Irreducible ((monicOf d.modulus).map (Int.castRingHom (ZMod d.characteristic)))

/-- The representatives of the coefficients of the polynomial of a reduced list are the list. -/
private theorem ofFn_val_coeff_map_monicOf {p : ℕ} [Fact p.Prime] {fl : List ℕ}
    (h : ∀ x ∈ fl, x < p) :
    (List.ofFn fun i : Fin ((monicOf fl).map (Int.castRingHom (ZMod p))).natDegree =>
      (((monicOf fl).map (Int.castRingHom (ZMod p))).coeff i).val) = fl :=
  List.ext_getElem (by simp [(monic_monicOf fl).natDegree_map, natDegree_monicOf]) fun k _ hk => by
    simpa only [List.getElem_ofFn, Fin.val_cast, map_monicOf, coeff_add, coeff_X_pow,
      ite_eq_right hk.ne, zero_add, finsetSum_coeff, coeff_C_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte, List.getD_eq_getElem _ _ hk] using
      ZMod.val_natCast_of_lt (h _ (List.getElem_mem _))

/-- The coordinates in the power basis of the value of a reduced list are the list. -/
private theorem ofFn_val_coeff_modVal {p : ℕ} [Fact p.Prime] {fl c : List ℕ}
    (hc : c.length = fl.length) (h : ∀ x ∈ c, x < p) :
    (List.ofFn fun i : Fin ((monicOf fl).map (Int.castRingHom (ZMod p))).natDegree =>
      ((AdjoinRoot.modByMonicHom ((monic_monicOf fl).map (Int.castRingHom (ZMod p)))
        (modVal p fl c)).coeff i).val) = c :=
  List.ext_getElem (by simp [(monic_monicOf fl).natDegree_map, natDegree_monicOf, hc])
    fun k _ hk => by
    simpa only [List.getElem_ofFn, coeff_modByMonicHom_modVal,
      ite_eq_left (hc ▸ hk : k < fl.length), List.getD_eq_getElem _ _ hk] using
      ZMod.val_natCast_of_lt (h _ (List.getElem_mem _))

/-- The query with given fields. -/
private noncomputable def queryOf (d : ExtensionQueryData) (hd : IsQueryData d) : ExtensionQuery :=
  { code := ⟨d.characteristic, ⟨hd.1⟩, (monicOf d.modulus).map (Int.castRingHom _),
      (monic_monicOf _).map _, hd.2.2.2.2⟩
    point := d.point.map (modVal d.characteristic d.modulus)
    coefficient := d.coefficient
    bit := d.bit }

private theorem data_queryOf (d : ExtensionQueryData) (hd : IsQueryData d) :
    (queryOf d hd).data = d := by
  obtain ⟨p, fl, z, i, j⟩ := d
  have : Fact p.Prime := ⟨hd.1⟩
  have hred {c : List ℕ} (h : normalForm p fl c = c) : c.length = fl.length ∧ ∀ x ∈ c, x < p :=
    h ▸ ⟨length_normalForm .., fun _ => lt_of_mem_normalForm hd.1.pos⟩
  exact congrArg₂ (fun m w => (⟨p, m, w, i, j⟩ : ExtensionQueryData))
    (ofFn_val_coeff_map_monicOf (hred hd.2.2.1).2) <| (List.map_map ..).trans <|
    (List.map_congr_left fun c hc =>
      let hr := hred ((List.map_inj_left (g := id)).mp (hd.2.2.2.1.trans z.map_id.symm) c hc)
      ofFn_val_coeff_modVal hr.1 hr.2).trans z.map_id

private theorem isQueryData_data (q : ExtensionQuery) : IsQueryData q.data := by
  have : NeZero q.code.p := ⟨q.code.prime.out.ne_zero⟩
  have hlen : q.data.modulus.length = q.code.f.natDegree := List.length_ofFn
  have hval {a : Fin q.code.f.natDegree → ZMod q.code.p} :
      ∀ x ∈ List.ofFn fun i => (a i).val, x < q.code.p := fun _ hx =>
    let ⟨_, hi⟩ := List.mem_ofFn.mp hx
    hi ▸ ZMod.val_lt _
  refine ⟨q.code.prime.out, List.ne_nil_of_length_pos (hlen ▸ q.code.irreducible.natDegree_pos),
    normalForm_eq_self q.code.prime.out.pos rfl hval,
    (List.map_congr_left fun _ hc =>
      let ⟨_, _, ha⟩ := List.mem_map.mp hc
      ha ▸ normalForm_eq_self q.code.prime.out.pos (List.length_ofFn.trans hlen.symm) hval).trans
      q.data.point.map_id,
    (?_ : (monicOf q.data.modulus).map (Int.castRingHom (ZMod q.code.p)) = q.code.f) ▸
      q.code.irreducible⟩
  refine (map_monicOf ..).trans <| (congrArg₂ (fun d s => X ^ d + s) hlen <|
    Finset.sum_congr (by rw [hlen]) fun i hi => by
      simp [ExtensionQuery.data, Finset.mem_range.mp hi]).trans
    q.code.monic.as_sum.symm

/-! ### The value of the multilinear extension -/

/-- The factors of the value of an indicator polynomial: the coordinate `v` of the point where the
bit of the cube point is true, and `1 - v` where it is false. -/
private def indicatorFactors (n : ℕ) (fl : List ℕ) (x : List Bool) (z : List (List ℕ)) :
    List (List ℕ) :=
  (x.zip z).map fun bv => if bv.1 then bv.2 else addSmulMod n fl (one fl) (n - 1) bv.2

private theorem modVal_prodMod_indicatorFactors {n : ℕ} (hn : 0 < n) (fl : List ℕ)
    (x : List Bool) (z : List (List ℕ)) :
    modVal n fl (prodMod n fl (indicatorFactors n fl x z)) =
      ((x.zip (z.map (modVal n fl))).map fun bv => if bv.1 then bv.2 else 1 - bv.2).prod := by
  rw [modVal_prodMod hn, indicatorFactors, List.zip_map_right, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun ⟨b, v⟩ _ => ?_)
  cases b <;> simp [modVal_addSmulMod, modVal_one, Nat.cast_sub (show 1 ≤ n by omega),
    natCast_modulus, sub_eq_add_neg]

/-- The value of a multilinear extension at the point listed by `y`, summed over the numbers of
the points of the cube. -/
private theorem eval_get_multilinearExtension {R : Type*} [CommRing R] (g : List Bool → R)
    (y : List R) :
    MvPolynomial.eval y.get (multilinearExtension fun x : Fin y.length → Bool => g (List.ofFn x)) =
      ∑ k ∈ Finset.range (2 ^ y.length), g (lowBits y.length k) *
        (((lowBits y.length k).zip y).map fun bv => if bv.1 then bv.2 else 1 - bv.2).prod := by
  rw [eval_multilinearExtension_eq_sum, ← Fin.sum_univ_eq_sum_range]
  refine (Equiv.sum_comp (equivFin y.length).symm _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [lowBits_eq_ofFn_equivFin_symm, eval_indicatorPoly_apply, ← List.prod_ofFn]
  exact congrArg (g _ * ·) (congrArg List.prod (List.ext_getElem (by simp) fun _ _ _ => by simp))

/-- The requested coefficient of the term of the value at the cube point numbered `k`: that of the
value of the indicator polynomial there if the word is accepted by `f`, and zero otherwise. -/
private def cubeTerm (f : List Bool → Bool) (x : ExtensionQueryData × ℕ) : ℕ :=
  if f (lowBits x.1.point.length x.2) then
    (prodMod (max x.1.characteristic 1) x.1.modulus
      (indicatorFactors (max x.1.characteristic 1) x.1.modulus (lowBits x.1.point.length x.2)
        x.1.point)).getD (min x.1.modulus.length x.1.coefficient) 0
  else 0

/-- The requested coefficient of the value of the multilinear extension of the language of `f`:
the sum of the terms over the cube, modulo the characteristic. -/
private def cubeSum (f : List Bool → Bool) : ExtensionQueryData → ℕ :=
  CountingSimulation.modSum (cubeTerm f) (fun d => max d.characteristic 1)
    fun d => 2 ^ d.point.length

/-- **The requested coefficient of the value** of the multilinear extension at the point of a
query is the sum over the cube. -/
private theorem val_coeff_value_queryOf {A : Set (List Bool)} {f : List Bool → Bool}
    (hf : ∀ w, w ∈ A ↔ f w = true) (ν : FieldNaming) (d : ExtensionQueryData)
    (hd : IsQueryData d) :
    ((AdjoinRoot.modByMonicHom (queryOf d hd).code.monic
      ((ExtensionOracle.multilinear A).value ν (queryOf d hd).code
        (queryOf d hd).point)).coeff (queryOf d hd).coefficient).val = cubeSum f d := by
  classical
  obtain ⟨p, fl, z, i, j⟩ := d
  have : NeZero p := ⟨hd.1.ne_zero⟩
  have hsum : (ExtensionOracle.multilinear A).value ν (queryOf _ hd).code (queryOf _ hd).point =
      ∑ k ∈ Finset.range (2 ^ z.length), bitVal (ModRing p fl) (f (lowBits z.length k)) *
        modVal p fl (prodMod p fl (indicatorFactors p fl (lowBits z.length k) z)) :=
    (ExtensionOracle.value_multilinear ..).trans <|
      (eval_get_multilinearExtension (fun w => bitVal (ModRing p fl) (decide (w ∈ A)))
        (z.map (modVal p fl))).trans <| by
      rw [List.length_map]
      exact Finset.sum_congr rfl fun k _ => by
        rw [modVal_prodMod_indicatorFactors hd.1.pos,
          show decide (lowBits z.length k ∈ A) = f (lowBits z.length k) from
            Bool.eq_iff_iff.mpr (by simp [hf])]
  rw [hsum, cubeSum, CountingSimulation.modSum_eq_sum_mod, max_eq_left hd.1.one_le,
    ← ZMod.val_natCast, Nat.cast_sum]
  change ((AdjoinRoot.modByMonicHom ((monic_monicOf fl).map (Int.castRingHom (ZMod p)))
    (∑ k ∈ _, _)).coeff i).val = _
  rw [map_sum, finsetSum_coeff]
  refine congrArg ZMod.val (Finset.sum_congr rfl fun k _ => ?_)
  cases hf' : f (lowBits z.length k)
  · simp [cubeTerm, hf', bitVal]
  · simp only [cubeTerm, hf', ↓reduceIte, max_eq_left hd.1.one_le, bitVal, one_mul,
      coeff_modByMonicHom_modVal]
    split_ifs with h
    · rw [min_eq_right h.le]
    · simp [min_eq_left (not_lt.mp h)]

/-! ### Polynomial space -/

attribute [local fun_prop] ComputableInPolyTime.binary_max' computableInPolyTime_normalForm
  computableInPolyTime_zero computableInPolyTime_one computableInPolyTime_addSmulMod

private theorem computableInPolyTime_indicatorFactors {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {fl : α → List ℕ} {x : α → List Bool} {z : α → List (List ℕ)}
    (hn : ComputableInPolyTime n enc encNat) (hfl : ComputableInPolyTime fl enc (encList encNat))
    (hx : ComputableInPolyTime x enc encBits)
    (hz : ComputableInPolyTime z enc (encList (encList encNat))) :
    ComputableInPolyTime (fun a => indicatorFactors (n a) (fl a) (x a) (z a)) enc
      (encList (encList encNat)) := by
  have _ : ComputableInPolyTime (fun a => (x a).zip (z a)) enc
      (encList (encProd encBool (encList encNat))) :=
    (ComputableInPolyTime.zip encBool (encList encNat)).comp
      ((ComputableInPolyTime.bitsToList.comp hx).prod hz)
  polytime [indicatorFactors]

/-- The sum over the cube is computable in polynomial space when `f` is: the terms are added one at
a time. -/
private theorem computableInPolySpace_cubeSum {f : List Bool → Bool}
    (hf : ComputableInPolySpace f encBits encBool) :
    ComputableInPolySpace (cubeSum f) encExtensionQueryData encNat := by
  have hn : ComputableInPolyTime (fun x : ExtensionQueryData × ℕ => max x.1.characteristic 1)
      (encProd encExtensionQueryData encNat) encNat := by polytime
  have hword : ComputableInPolyTime
      (fun x : ExtensionQueryData × ℕ => lowBits x.1.point.length x.2)
      (encProd encExtensionQueryData encNat) encBits := by polytime
  exact CountingSimulation.computableInPolySpace_modSum (by polytime) (by polytime)
    ((ComputableInPolySpace.of_polyTime (f := fun q : Bool × ℕ => if q.1 then q.2 else 0)
      (by polytime)).comp ((hf.comp (.of_polyTime hword)).prod (.of_polyTime <|
        ComputableInPolyTime.listGetDWithInput
          (computableInPolyTime_prodMod hn (fun _ => by omega)
            (fl := fun x : ExtensionQueryData × ℕ => x.1.modulus) (by polytime)
            (computableInPolyTime_indicatorFactors hn (by polytime) hword
              (z := fun x : ExtensionQueryData × ℕ => x.1.point) (by polytime)))
          (index := fun x : ExtensionQueryData × ℕ => min x.1.modulus.length x.1.coefficient)
          (by polytime) 0))) fun _ => by omega

/-- Testing whether coefficient lists witness zero divisors takes polynomial time, and reduced
witnesses are short: having zero divisors is in `NP`. -/
private theorem exists_zeroDivisorPair_mem_NP :
    {d : ExtensionQueryData | ∃ ab, IsZeroDivisorPair (max d.characteristic 1) d.modulus ab} ∈
      NP encExtensionQueryData := by
  refine mem_NP_of_witness (p := 6 * X ^ 2 + 9 * X + 1)
    (Decoder.pair (.list .nat) (.list .nat))
    (check := fun x => decide (IsZeroDivisorPair (max x.1.characteristic 1) x.1.modulus x.2))
    ?_ (fun _ _ => decide_eq_true_iff) fun d ab h => ?_
  · have _ := computableInPolyTime_mulMod
      (encIn := encProd encExtensionQueryData (encProd (encList encNat) (encList encNat)))
      (n := fun x : ExtensionQueryData × (List ℕ × List ℕ) => max x.1.characteristic 1)
      (fl := fun x => x.1.modulus) (c := fun x => x.2.1) (d := fun x => x.2.2)
      (by polytime) (fun _ => by omega) (by polytime) (by polytime) (by polytime)
    polytime [IsZeroDivisorPair]
  set n := max d.characteristic 1 with hn'
  have hn : 0 < n := by omega
  have hidem (c : List ℕ) :
      normalForm n d.modulus (normalForm n d.modulus c) = normalForm n d.modulus c :=
    normalForm_eq_self hn (length_normalForm ..) fun _ => lt_of_mem_normalForm hn
  refine ⟨(normalForm n d.modulus ab.1, normalForm n d.modulus ab.2),
    ⟨by simpa only [hidem] using h.1, by simpa only [hidem] using h.2.1,
      by simpa only [mulMod_eq_zero_iff hn, modVal_normalForm] using h.2.2⟩, ?_⟩
  have hlen (c : List ℕ) : (encList encNat (normalForm n d.modulus c)).length ≤
      d.modulus.length * (2 * n.size + 1) :=
    length_encList_le (length_normalForm ..) fun _ hx =>
      (lt_of_mem_normalForm hn hx).trans n.lt_size_self
  have hs : n.size ≤ (encExtensionQueryData d).length + 1 := by
    have := encExtensionQueryData_characteristic_length_le d
    cases h0 : d.characteristic <;>
      simp only [hn', h0, max_eq_right (Nat.zero_le 1), max_eq_left (Nat.le_add_left 1 _),
        encNat_apply, Nat.size_eq_bits_len, Nat.size_one] at * <;> omega
  simp only [length_encProd, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
  nlinarith [hlen ab.1, hlen ab.2,
    (length_le_length_encList _ _).trans (encExtensionQueryData_modulus_length_le d)]

/-- The fields of the words of queries are decided in polynomial space. -/
private theorem isQueryData_mem_PSPACE : {d | IsQueryData d} ∈ PSPACE encExtensionQueryData := by
  let red (d : ExtensionQueryData) : Bool := decide (d.modulus ≠ [] ∧
    normalForm (max d.characteristic 1) d.modulus d.modulus = d.modulus ∧
    d.point.map (normalForm (max d.characteristic 1) d.modulus) = d.point)
  convert inter_mem_PSPACE
    (PolyTimeReducible.mem_PSPACE (A := {d : ExtensionQueryData | d.characteristic.Prime})
      (B := {n : ℕ | n.Prime}) (encB := encNat)
      ⟨fun d => d.characteristic, by fun_prop, fun _ => Iff.rfl⟩ (P_subset_PSPACE primes_mem_P))
    (inter_mem_PSPACE
      (P_subset_PSPACE (show {d | red d = true} ∈ P encExtensionQueryData from
        ⟨red, by polytime [red], fun _ => Iff.rfl⟩))
      (compl_mem_PSPACE (NP_subset_PSPACE exists_zeroDivisorPair_mem_NP))) using 1
  exact Set.ext fun d => and_congr_right fun hp : d.characteristic.Prime => by
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, red, decide_eq_true_eq,
      max_eq_left hp.one_le, and_assoc]
    exact and_congr_right fun h => by
      simp only [irreducible_iff_not_exists_zeroDivisorPair hp h]

/-! ### Theorem 5.1 -/

namespace ExtensionOracle

/-- **The multilinear extension of a language in `PSPACE` is in `PSPACE`**
([Aaronson and Wigderson][AaronsonWigderson2009], in the proof of Theorem 5.1, after Babai,
Fortnow and Lund), under every naming of the finite fields. -/
theorem language_multilinear_mem_PSPACE {A : Set (List Bool)} (hA : A ∈ PSPACE encBits)
    (ν : FieldNaming) : (multilinear A).language ν ∈ PSPACE encBits := by
  obtain ⟨f, hf, hAf⟩ := hA
  convert mem_PSPACE_image ExtensionQueryData.decoder
    (inter_mem_PSPACE isQueryData_mem_PSPACE
      (show {d | (cubeSum f d).testBit d.bit = true} ∈ PSPACE encExtensionQueryData from
        ⟨_, (ComputableInPolySpace.of_polyTime (f := fun q : ℕ × ℕ => q.1.testBit q.2) <| by
          convert ComputableInPolyTime.decide_eq'
            (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => (q.1 >>> q.2) % 2)
              (encProd encNat encNat) encNat) (.const 1) using 1
          exact funext fun q => by
            simp [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]).comp
          ((computableInPolySpace_cubeSum hf).prod (.of_polyTime (by fun_prop :
            ComputableInPolyTime (fun d : ExtensionQueryData => d.bit)
              encExtensionQueryData encNat))), fun _ => Iff.rfl⟩)) using 1
  ext w
  refine ⟨fun ⟨q, hq, hw⟩ => ?_, fun ⟨d, ⟨hd, ht⟩, hw⟩ => ⟨queryOf d hd, ?_,
    hw ▸ congrArg encExtensionQueryData (data_queryOf d hd)⟩⟩
  · have hd := isQueryData_data q
    rw [← ExtensionQuery.data_injective (data_queryOf _ hd), Set.mem_ofPred_eq,
      val_coeff_value_queryOf hAf] at hq
    exact ⟨q.data, ⟨hd, hq⟩, hw⟩
  · rwa [Set.mem_ofPred_eq, val_coeff_value_queryOf hAf]

/-- **An oracle language reduces to the language of each of its extensions** in polynomial time:
ask for bit `0` of coefficient `0` of the value at the point of the cube spelling the word, over
the field with two elements. -/
theorem polyTimeReducible_language {A : Set (List Bool)} {d : ℕ} (E : ExtensionOracle A d)
    (ν : FieldNaming) : PolyTimeReducible encBits encBits A (E.language ν) := by
  let c : FiniteFieldCode := ⟨2, inferInstance, X, monic_X, irreducible_X⟩
  let word : List Bool → List Bool :=
    encExtensionQueryData ∘ fun x => ⟨2, [0], x.map fun b => [b.toNat], 0, 0⟩
  refine ⟨word, (by polytime : ComputableInPolyTime
    (fun x : List Bool => (⟨2, [0], x.map fun b => [b.toNat], 0, 0⟩ : ExtensionQueryData))
    encBits encExtensionQueryData).encoding_comp, fun x => ?_⟩
  suffices h : encExtensionQuery ⟨c, x.map (bitVal (AdjoinRoot c.f)), 0, 0⟩ = word x by
    rw [← h, E.mem_language_bitVal_iff]
  refine congrArg encExtensionQueryData ?_
  have hone : AdjoinRoot.modByMonicHom c.monic 1 = 1 :=
    (congrArg _ (map_one _).symm).trans <| (AdjoinRoot.modByMonicHom_mk ..).trans <|
      (modByMonic_eq_self_iff c.monic).mpr (by simp [c])
  simp only [ExtensionQuery.data, ExtensionQueryData.mk.injEq, List.map_map, and_true]
  refine ⟨rfl, List.ext_getElem (by simp [c]) fun k hk _ => by
      simp [show k = 0 by simpa [c] using hk, c],
    List.map_congr_left fun b _ => List.ext_getElem (by simp [c]) fun k hk _ => by
      cases b <;> simp [show k = 0 by simpa [c] using hk, bitVal, hone, c, ZMod.val_one]⟩

end ExtensionOracle

/-- **For `A` complete for `PSPACE` and `Ã` its multilinear extension, `NP^Ã = P^A`**
([Aaronson and Wigderson][AaronsonWigderson2009], in the proof of Theorem 5.1), under every naming
of the finite fields and for every encoding of instances. Both classes are `PSPACE`
(`Cslib.Complexity.PWithOracle_eq_PSPACE`). -/
theorem NPWithOracle_language_multilinear_eq_PWithOracle {α : Type} {A : Set (List Bool)}
    (hA : PSPACEComplete encBits A) (ν : FieldNaming) (enc : α ↪ List Bool) :
    NPWithOracle ((ExtensionOracle.multilinear A).language ν) enc = PWithOracle A enc := by
  rw [NPWithOracle_eq_PSPACE ⟨ExtensionOracle.language_multilinear_mem_PSPACE hA.1 ν,
    hA.2.trans ((ExtensionOracle.multilinear A).polyTimeReducible_language ν)⟩,
    PWithOracle_eq_PSPACE hA]

/-- **Aaronson–Wigderson, Theorem 5.1** [AaronsonWigderson2009]: there are an oracle language `A`
and an extension oracle `Ã` of it, of degree at most one in each variable, such that under every
naming of the finite fields `NP` relative to `Ã` is within `P` relative to `A`. -/
theorem exists_NPWithOracle_extension_subset_PWithOracle :
    ∃ (A : Set (List Bool)) (E : ExtensionOracle A 1), ∀ ν : FieldNaming,
      NPWithOracle (E.language ν) encBits ⊆ PWithOracle A encBits :=
  ⟨_, ExtensionOracle.multilinear _, fun ν =>
    (NPWithOracle_language_multilinear_eq_PWithOracle image_TQBF_pspaceComplete ν encBits).subset⟩

/-- **Theorem 5.1 for machines that receive whole values**: there are an oracle language `A` and an
extension oracle `Ã` of it, of degree at most one in each variable, such that under every naming
of the finite fields every problem in `NP`, when each request receives the value of `Ã` at a
point, is in `P` relative to `A`. -/
theorem exists_NPWithFunctionOracle_valueOracle_subset_PWithOracle :
    ∃ (A : Set (List Bool)) (E : ExtensionOracle A 1), ∀ ν : FieldNaming,
      NPWithFunctionOracle (E.valueOracle ν) encBits ⊆ PWithOracle A encBits := by
  obtain ⟨A, E, h⟩ := exists_NPWithOracle_extension_subset_PWithOracle
  exact ⟨A, E, fun ν => (E.NPWithFunctionOracle_valueOracle_subset ν encBits).trans (h ν)⟩

/-! ### Theorem 5.2 -/

/-- **For `A` complete for `PSPACE` and `Ã` its multilinear extension, `PSPACE^Ã = P^A`**
([Aaronson and Wigderson][AaronsonWigderson2009], Theorem 5.2), under every naming of the finite
fields and for every encoding of instances. A machine for `PSPACE^Ã` asks for one bit of a value
with a request of polynomial length. -/
theorem PSPACEWithOracle_language_multilinear_eq_PWithOracle {α : Type} {A : Set (List Bool)}
    (hA : PSPACEComplete encBits A) (ν : FieldNaming) (enc : α ↪ List Bool) :
    PSPACEWithOracle ((ExtensionOracle.multilinear A).language ν) enc = PWithOracle A enc := by
  rw [PSPACEWithOracle_eq_PSPACE (ExtensionOracle.language_multilinear_mem_PSPACE hA.1 ν),
    PWithOracle_eq_PSPACE hA]

/-- **Aaronson–Wigderson, Theorem 5.2** [AaronsonWigderson2009]: there are an oracle language `A`
and an extension oracle `Ã` of it, of degree at most one in each variable, such that under every
naming of the finite fields `PSPACE` relative to `Ã` equals `P` relative to `A`. -/
theorem exists_PSPACEWithOracle_extension_eq_PWithOracle :
    ∃ (A : Set (List Bool)) (E : ExtensionOracle A 1), ∀ ν : FieldNaming,
      PSPACEWithOracle (E.language ν) encBits = PWithOracle A encBits :=
  ⟨_, ExtensionOracle.multilinear _, fun ν =>
    PSPACEWithOracle_language_multilinear_eq_PWithOracle image_TQBF_pspaceComplete ν encBits⟩

end Cslib.Complexity
