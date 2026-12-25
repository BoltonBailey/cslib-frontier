/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.RLWE.BGV
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for RNS/CRT Conversions and Congruence-Preserving Modulus Switching

Provides polynomial-time native `List ℕ` and `List (List ℕ)` realizations of Residue Number System
(RNS) / Chinese Remainder Theorem (CRT) scalar and polynomial conversions, fast base conversion,
congruence-preserving BGV modulus switching (both prime-dropping RNS `ModDown` and single-modulus
congruent rounding), and limbwise negacyclic polynomial arithmetic over `RNSBasis k`, with exact
semantic bridges to `CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic` and
`CslibFrontier.Crypto.Computational.RLWE.BGV`:

1. **Scalar and polynomial RNS/CRT conversions** (`rnsEncodeScalar`, `rnsDecodeScalar`,
   `rnsEncodePoly`, `rnsDecodePoly`): forward modular reduction and CRT reconstruction using
   `BinaryGcd.modInv` for local cofactor inverses, proved equal to `rnsRingEquiv`,
   `(rnsRingEquiv B).symm`, `rnsPolyEquiv`, and `(rnsPolyEquiv B d).symm` via `polyResidues`,
   with binary `encNat` / `encList encNat` polynomial-time certificates.
2. **BEHZ fast base conversion** (`fastBconvResidues`, `fastBconvCenteredResidues`): unsigned and
   centered fast base conversion from an RNS basis `qs` to an arbitrary target modulus `p`,
   matching `fastBconv` and `fastBconvCentered` and certified in polynomial time with binary
   moduli and residues.
3. **Congruence-preserving BGV modulus switching** (`bgvRNSModDownResidues`,
   `bgvRNSModDownPolyResidues`, `computableInPolyTime_roundCongruent`, `bgvModSwitchResidue`,
   `bgvModSwitchPolyResidues`): pure-RNS prime-dropping `ModDown` matching `bgvRNSModDown` and
   `bgvRNSModDownPoly`, together with binary polynomial-time certification of `BGV.roundCongruent`
   and residue-list BGV modulus switching matching `BGV.modSwitch`.
4. **Limbwise RNS negacyclic polynomial arithmetic** (`rnsPolyAddResidues`, `rnsPolyMulResidues`):
   componentwise RNS addition and negacyclic multiplication reusing `addResidues` and
   `negacyclicMulResidues`, with exact limbwise and CRT round-trip equivalences and
   `ComputableInPolyTime` certificates.

## Scope

This module provides native word-level representation arithmetic and `ComputableInPolyTime`
certificates for RNS/CRT conversions, fast base conversion, congruence-preserving modulus
switching, and limbwise negacyclic operations; it makes no new hardness assumption or security
claim. All moduli and residues use binary `encNat` (or signed binary `encIntBin`); only the
polynomial degree `d` in `rnsDecodePoly` and `rnsPolyMulResidues` uses unary `encUnary` where
polynomial length is specified, matching `negacyclicMulResidues` and `galoisAutomorphResidues`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.rnsEncodeScalar`, `Cslib.Crypto.RLWE.rnsDecodeScalar`,
  `Cslib.Crypto.RLWE.rnsEncodePoly`, `Cslib.Crypto.RLWE.rnsDecodePoly`: native scalar and
  polynomial RNS/CRT forward and inverse conversions.
* `Cslib.Crypto.RLWE.fastBconvResidues`, `Cslib.Crypto.RLWE.fastBconvCenteredResidues`: native
  unsigned and centered BEHZ fast base conversion on residue lists.
* `Cslib.Crypto.RLWE.bgvRNSModDownResidues`, `Cslib.Crypto.RLWE.bgvRNSModDownPolyResidues`:
  native scalar and polynomial BGV RNS prime-dropping `ModDown`.
* `Cslib.Crypto.RLWE.bgvModSwitchResidue`, `Cslib.Crypto.RLWE.bgvModSwitchPolyResidues`: native
  single-modulus congruence-preserving BGV modulus switching via `BGV.roundCongruent`.
* `Cslib.Crypto.RLWE.rnsPolyAddResidues`, `Cslib.Crypto.RLWE.rnsPolyMulResidues`: limbwise RNS
  negacyclic polynomial addition and multiplication.

## Main results

* `Cslib.Crypto.RLWE.rnsEncodeScalar_eq`, `Cslib.Crypto.RLWE.rnsDecodeScalar_eq`,
  `Cslib.Crypto.RLWE.rnsDecodeScalar_rnsEncodeScalar`, `Cslib.Crypto.RLWE.rnsEncodePoly_eq`,
  `Cslib.Crypto.RLWE.rnsDecodePoly_eq`, `Cslib.Crypto.RLWE.rnsDecodePoly_rnsEncodePoly`: exact
  equivalences and round-trip identities for native RNS/CRT conversions.
* `Cslib.Crypto.RLWE.fastBconvResidues_eq`, `Cslib.Crypto.RLWE.fastBconvCenteredResidues_eq`:
  exact equivalences with `fastBconv` and `fastBconvCentered`.
* `Cslib.Crypto.RLWE.bgvRNSModDownResidues_eq`,
  `Cslib.Crypto.RLWE.bgvRNSModDownPolyResidues_eq`,
  `Cslib.Crypto.RLWE.bgvModSwitchResidue_eq`, `Cslib.Crypto.RLWE.bgvModSwitchPolyResidues_eq`:
  exact equivalences for native RNS `ModDown` and congruence-preserving BGV modulus switching.
* `Cslib.Crypto.RLWE.rnsPolyAddResidues_eq`,
  `Cslib.Crypto.RLWE.rnsDecodePoly_rnsPolyAddResidues`,
  `Cslib.Crypto.RLWE.rnsPolyMulResidues_eq`,
  `Cslib.Crypto.RLWE.rnsDecodePoly_rnsPolyMulResidues`: limbwise and CRT round-trip equivalences
  for RNS polynomial addition and negacyclic multiplication.
* `Cslib.Crypto.RLWE.computableInPolyTime_rnsEncodeScalar`,
  `Cslib.Crypto.RLWE.computableInPolyTime_fastBconvResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_fastBconvCenteredResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsDecodeScalar`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsEncodePoly`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsDecodePoly`,
  `Cslib.Crypto.RLWE.computableInPolyTime_bgvRNSModDownResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_bgvRNSModDownPolyResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_roundCongruent`,
  `Cslib.Crypto.RLWE.computableInPolyTime_bgvModSwitchResidue`,
  `Cslib.Crypto.RLWE.computableInPolyTime_bgvModSwitchPolyResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsPolyAddResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsPolyMulResidues`: polynomial-time Turing machine
  certificates with binary moduli and residues.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography --
  SAC 2016, Lecture Notes in Computer Science, pp. 423--442, Springer, 2017.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1--36, 2014.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], Topics in Cryptology -- CT-RSA 2019, Lecture Notes in Computer
  Science, pp. 83--105, Springer, 2019.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Turing.MultiTapeTM

private theorem rns_cofactor_eq {k : ℕ} (B : RNSBasis k) (i : Fin k) :
    (List.ofFn B.q).prod / B.q i = B.cofactorNat i := by
  rw [List.prod_ofFn]
  change B.Q / B.q i = B.cofactorNat i
  rw [← B.q_mul_cofactorNat i, Nat.mul_div_right _ (B.q_pos i)]

private theorem rns_modInv_cofactor_eq {k : ℕ} (B : RNSBasis k) (i : Fin k) :
    BinaryGcd.modInv (B.cofactorNat i) (B.q i) = (B.invZMod i).val := by
  rw [BinaryGcd.modInv_eq_zmod_inv_val (B.q_pos i) (B.coprime_cofactorNat i)]
  rfl

/-! ## Section 1: Scalar and Polynomial RNS/CRT Conversions and Fast Base Conversion -/

/-- Native scalar RNS encoding: reduces `x` modulo each modulus in `qs`. -/
@[expose] def rnsEncodeScalar (qs : List ℕ) (x : ℕ) : List ℕ :=
  qs.map (x % ·)

/-- Native unsigned BEHZ fast base conversion from RNS basis `qs` and residues `xs` to target
modulus `p`, computing `(∑ i, (xs_i * Q_i⁻¹ mod q_i) * Q_i) mod p` with `Q_i = qs.prod / q_i`. -/
@[expose] def fastBconvResidues (qs xs : List ℕ) (p : ℕ) : ℕ :=
  let Q := qs.prod
  ((qs.zip xs).map fun pair =>
    let q := pair.1
    let cof := Q / q
    (pair.2 * BinaryGcd.modInv cof q % q) * cof).sum % p

/-- Native centered BEHZ fast base conversion from RNS basis `qs` and residues `xs` to target
modulus `p`, computing `(∑ i, valMinAbs_{q_i}(xs_i * Q_i⁻¹) * Q_i) mod p`. -/
@[expose] def fastBconvCenteredResidues (qs xs : List ℕ) (p : ℕ) : ℕ :=
  let Q := qs.prod
  (((qs.zip xs).map fun pair =>
    let q := pair.1
    let cof := Q / q
    valMinAbsResidue q (pair.2 * BinaryGcd.modInv cof q % q) * (cof : ℤ)).sum % (p : ℤ)).toNat

/-- Native scalar CRT reconstruction from RNS basis `qs` and residues `xs` modulo `qs.prod`. -/
@[expose] def rnsDecodeScalar (qs xs : List ℕ) : ℕ :=
  fastBconvResidues qs xs qs.prod

/-- Native polynomial RNS encoding: reduces each coefficient of residue list `a` modulo every
modulus in `qs`, returning `qs.length` limb residue lists. -/
@[expose] def rnsEncodePoly (qs a : List ℕ) : List (List ℕ) :=
  qs.map fun q => a.map (· % q)

/-- Native polynomial CRT reconstruction of degree `d` from RNS basis `qs` and limb residue lists
`limbs`, returning the `d` reconstructed coefficients modulo `qs.prod`. -/
@[expose] def rnsDecodePoly (d : ℕ) (qs : List ℕ) (limbs : List (List ℕ)) : List ℕ :=
  (List.range d).map fun j =>
    rnsDecodeScalar qs (limbs.map fun limb => limb.getD j 0)

/-- `rnsEncodeScalar` on `x.val` equals the canonical residues of `rnsRingEquiv B x`. -/
theorem rnsEncodeScalar_eq {k : ℕ} (B : RNSBasis k) (x : ZMod B.Q) :
    rnsEncodeScalar (List.ofFn B.q) x.val = List.ofFn fun i => (rnsRingEquiv B x i).val := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  rw [rnsEncodeScalar, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  have hcast : rnsRingEquiv B x i = (x.val : ZMod (B.q i)) := by
    simpa only [rnsRingEquiv_apply, map_natCast] using
      congrArg (ZMod.castHom (B.q_dvd_Q i) (ZMod (B.q i))) (ZMod.natCast_zmod_val x).symm
  rw [Function.comp_apply, hcast, ZMod.val_natCast]

/-- `fastBconvResidues` computes `(fastBconv B r p).val` for every target modulus `p : ℕ`
(including `p = 0`). -/
theorem fastBconvResidues_eq {k : ℕ} (B : RNSBasis k)
    (r : ∀ i : Fin k, ZMod (B.q i)) (p : ℕ) :
    fastBconvResidues (List.ofFn B.q) (List.ofFn fun i => (r i).val) p =
      (fastBconv B r p).val := by
  have hsum :
      (((List.ofFn B.q).zip (List.ofFn fun i => (r i).val)).map fun pair =>
        let q := pair.1
        let cof := (List.ofFn B.q).prod / q
        (pair.2 * BinaryGcd.modInv cof q % q) * cof).sum =
      ∑ i : Fin k, (r i * B.invZMod i).val * B.cofactorNat i := by
    rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
    simp only [Function.comp_apply, rns_cofactor_eq, rns_modInv_cofactor_eq, ZMod.val_mul]
  have hcast :
      (((∑ i : Fin k, (r i * B.invZMod i).val * B.cofactorNat i : ℕ) : ZMod p)) =
        fastBconv B r p := by
    simp [fastBconv, rnsCoeffUnsignedOfRes]
  dsimp only [fastBconvResidues]
  rw [hsum, ← hcast]
  cases p with
  | zero =>
    rw [Nat.mod_zero]
    exact (Int.natAbs_natCast _).symm
  | succ p => rw [ZMod.val_natCast]

/-- `fastBconvCenteredResidues` computes `(fastBconvCentered B r p).val` for every nonzero target
modulus `p`. -/
theorem fastBconvCenteredResidues_eq {k p : ℕ} [NeZero p] (B : RNSBasis k)
    (r : ∀ i : Fin k, ZMod (B.q i)) :
    fastBconvCenteredResidues (List.ofFn B.q) (List.ofFn fun i => (r i).val) p =
      (fastBconvCentered B r p).val := by
  have hsum :
      (((List.ofFn B.q).zip (List.ofFn fun i => (r i).val)).map fun pair =>
        let q := pair.1
        let cof := (List.ofFn B.q).prod / q
        valMinAbsResidue q (pair.2 * BinaryGcd.modInv cof q % q) * (cof : ℤ)).sum =
      ∑ i : Fin k, rnsCoeffCentered B r i * (B.cofactorNat i : ℤ) := by
    rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
    simp only [Function.comp_apply, rns_cofactor_eq, rns_modInv_cofactor_eq, ← ZMod.val_mul,
      valMinAbsResidue_val, rnsCoeffCentered]
  dsimp only [fastBconvCenteredResidues]
  rw [hsum, ← ZMod.val_intCast, Int.toNat_natCast]
  congr 1
  simp [fastBconvCentered]

/-- `rnsDecodeScalar` computes `((rnsRingEquiv B).symm v).val` for every limb tuple `v`. -/
theorem rnsDecodeScalar_eq {k : ℕ} (B : RNSBasis k) (v : ∀ i : Fin k, ZMod (B.q i)) :
    rnsDecodeScalar (List.ofFn B.q) (List.ofFn fun i => (v i).val) =
      ((rnsRingEquiv B).symm v).val := by
  have hprod : (List.ofFn B.q).prod = B.Q := by
    rw [List.prod_ofFn]
    rfl
  rw [rnsDecodeScalar, hprod, fastBconvResidues_eq]
  congr 1
  simp [fastBconv, rnsCoeffUnsignedOfRes, rnsRingEquiv_symm_apply]

/-- Scalar CRT round-trip: `rnsDecodeScalar` inverts `rnsEncodeScalar` on every canonical residue
in `ZMod B.Q`. -/
theorem rnsDecodeScalar_rnsEncodeScalar {k : ℕ} (B : RNSBasis k) (x : ZMod B.Q) :
    rnsDecodeScalar (List.ofFn B.q) (rnsEncodeScalar (List.ofFn B.q) x.val) = x.val := by
  rw [rnsEncodeScalar_eq, rnsDecodeScalar_eq, RingEquiv.symm_apply_apply]

/-- `rnsEncodePoly` on `polyResidues p.coeffs` yields the canonical limb residue lists of
`rnsPolyEquiv B d p`. -/
theorem rnsEncodePoly_eq {k d : ℕ} (B : RNSBasis k) (p : Negacyclic (ZMod B.Q) d) :
    rnsEncodePoly (List.ofFn B.q) (polyResidues p.coeffs) =
      List.ofFn fun i => polyResidues (rnsPolyEquiv B d p i).coeffs := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  rw [rnsEncodePoly, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  rw [Function.comp_apply, polyResidues, polyResidues, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  have hcast : (rnsPolyEquiv B d p i).coeffs j = ((p.coeffs j).val : ZMod (B.q i)) := by
    simpa only [rnsPolyEquiv_coeffs, rnsRingEquiv_apply, map_natCast] using
      congrArg (ZMod.castHom (B.q_dvd_Q i) (ZMod (B.q i))) (ZMod.natCast_zmod_val (p.coeffs j)).symm
  rw [Function.comp_apply, hcast, ZMod.val_natCast]

/-- `rnsDecodePoly` reconstructs `polyResidues ((rnsPolyEquiv B d).symm f).coeffs` from the limb
residue lists of `f`. -/
theorem rnsDecodePoly_eq {k d : ℕ} (B : RNSBasis k)
    (f : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    rnsDecodePoly d (List.ofFn B.q) (List.ofFn fun i => polyResidues (f i).coeffs) =
      polyResidues ((rnsPolyEquiv B d).symm f).coeffs := by
  rw [rnsDecodePoly, polyResidues, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  have hcol : ((List.ofFn fun i => polyResidues (f i).coeffs).map fun limb => limb.getD j.val 0) =
      List.ofFn fun i => ((f i).coeffs j).val := by
    rw [List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    simp [polyResidues, List.getD_eq_getElem?_getD, j.isLt]
  rw [hcol, rnsDecodeScalar_eq]
  rfl

/-- Polynomial CRT round-trip: `rnsDecodePoly` inverts `rnsEncodePoly` on every polynomial
`p : Negacyclic (ZMod B.Q) d`. -/
theorem rnsDecodePoly_rnsEncodePoly {k d : ℕ} (B : RNSBasis k) (p : Negacyclic (ZMod B.Q) d) :
    rnsDecodePoly d (List.ofFn B.q) (rnsEncodePoly (List.ofFn B.q) (polyResidues p.coeffs)) =
      polyResidues p.coeffs := by
  rw [rnsEncodePoly_eq, rnsDecodePoly_eq, RingEquiv.symm_apply_apply]

/-- `rnsEncodeScalar` is computable in polynomial time with binary moduli and input. -/
@[fun_prop]
theorem computableInPolyTime_rnsEncodeScalar {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {x : α → ℕ}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => rnsEncodeScalar (qs a) (x a)) enc (encList encNat) := by
  realize_ppt [rnsEncodeScalar]

/-- `fastBconvResidues` is computable in polynomial time with binary moduli and residues. -/
@[fun_prop]
theorem computableInPolyTime_fastBconvResidues {α : Type} {enc : α ↪ List Bool}
    {qs xs : α → List ℕ} {p : α → ℕ}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => fastBconvResidues (qs a) (xs a) (p a)) enc encNat := by
  realize_ppt [fastBconvResidues]

/-- `fastBconvCenteredResidues` is computable in polynomial time with binary moduli and residues. -/
@[fun_prop]
theorem computableInPolyTime_fastBconvCenteredResidues {α : Type} {enc : α ↪ List Bool}
    {qs xs : α → List ℕ} {p : α → ℕ}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => fastBconvCenteredResidues (qs a) (xs a) (p a)) enc encNat := by
  realize_ppt [fastBconvCenteredResidues]

/-- `rnsDecodeScalar` is computable in polynomial time with binary moduli and residues. -/
@[fun_prop]
theorem computableInPolyTime_rnsDecodeScalar {α : Type} {enc : α ↪ List Bool}
    {qs xs : α → List ℕ}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => rnsDecodeScalar (qs a) (xs a)) enc encNat := by
  realize_ppt [rnsDecodeScalar]

/-- `rnsEncodePoly` is computable in polynomial time with binary moduli and coefficients. -/
@[fun_prop]
theorem computableInPolyTime_rnsEncodePoly {α : Type} {enc : α ↪ List Bool}
    {qs a : α → List ℕ}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => rnsEncodePoly (qs x) (a x)) enc encPolyVecResidues := by
  realize_ppt [rnsEncodePoly]

/-- `rnsDecodePoly` is computable in polynomial time with unary `d` and binary moduli/limbs. -/
@[fun_prop]
theorem computableInPolyTime_rnsDecodePoly {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {limbs : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hlimbs : ComputableInPolyTime limbs enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => rnsDecodePoly (d x) (qs x) (limbs x))
      enc (encList encNat) := by
  realize_ppt [rnsDecodePoly]

/-! ## Section 2: Congruence-Preserving BGV Modulus Switching (`ModDown` and `roundCongruent`) -/

/-- Native scalar BGV RNS `ModDown`: drops `q_last` with residue `c_last` from the RNS limbs
`(qs, xs)` modulo plaintext modulus `t`, computing
`((x_i + t * δ) * q_last⁻¹) mod q_i` with `δ = valMinAbs_{q_last}(-c_last * t⁻¹)`. -/
@[expose] def bgvRNSModDownResidues (qs xs : List ℕ) (t q_last c_last : ℕ) : List ℕ :=
  let neg_c := (q_last - c_last % q_last) % q_last
  let δ := valMinAbsResidue q_last (neg_c * BinaryGcd.modInv t q_last % q_last)
  (qs.zip xs).map fun pair =>
    let q : ℕ := pair.1
    ((((pair.2 : ℤ) + (t : ℤ) * δ) % (q : ℤ)).toNat * BinaryGcd.modInv q_last q) % q

/-- Native polynomial BGV RNS `ModDown`: applies `bgvRNSModDownResidues` coefficientwise across
all remaining limbs `(qs, limbs)` and `c_last`, computing `t⁻¹ mod q_last` once and
`q_last⁻¹ mod q_i` once per limb. -/
@[expose] def bgvRNSModDownPolyResidues (qs : List ℕ) (limbs : List (List ℕ))
    (t q_last : ℕ) (c_last : List ℕ) : List (List ℕ) :=
  let t_inv := BinaryGcd.modInv t q_last
  (qs.zip limbs).map fun pair =>
    let q : ℕ := pair.1
    let q_inv := BinaryGcd.modInv q_last q
    (pair.2.zip c_last).map fun coeff =>
      let neg_c := (q_last - coeff.2 % q_last) % q_last
      let δ := valMinAbsResidue q_last (neg_c * t_inv % q_last)
      ((((coeff.1 : ℤ) + (t : ℤ) * δ) % (q : ℤ)).toNat * q_inv) % q

/-- Native single-modulus congruence-preserving BGV modulus switch on one canonical residue
`r mod q`, centering via `valMinAbsResidue`, applying `BGV.roundCongruent`, and reducing
modulo `q'`. -/
@[expose] def bgvModSwitchResidue (t q q' r : ℕ) : ℕ :=
  (BGV.roundCongruent t q q' (valMinAbsResidue q r) % (q' : ℤ)).toNat

/-- Native polynomial congruence-preserving BGV modulus switch applying `bgvModSwitchResidue`
coefficientwise to a residue list. -/
@[expose] def bgvModSwitchPolyResidues (t q q' : ℕ) (a : List ℕ) : List ℕ :=
  a.map (bgvModSwitchResidue t q q')

/-- `bgvRNSModDownResidues` computes the canonical residues of `bgvRNSModDown` when
`Nat.Coprime B'.Q q_last` and `Nat.Coprime t q_last`. -/
theorem bgvRNSModDownResidues_eq {k t q_last : ℕ} (B' : RNSBasis k)
    (hcop_Q : Nat.Coprime B'.Q q_last) (hcop_t : Nat.Coprime t q_last)
    (r : ∀ i : Fin k, ZMod (B'.q i)) (c_last : ZMod q_last) :
    bgvRNSModDownResidues (List.ofFn B'.q) (List.ofFn fun i => (r i).val) t q_last c_last.val =
      List.ofFn fun i => (bgvRNSModDown B' t q_last r c_last i).val := by
  cases k with
  | zero => simp [bgvRNSModDownResidues]
  | succ k =>
    have hq : 0 < q_last := Nat.pos_of_ne_zero fun h0 => by
      have h1 : B'.Q = 1 := by simpa [Nat.Coprime, h0] using hcop_Q
      have hle : B'.q 0 ≤ B'.Q := Nat.le_of_dvd B'.Q_pos (B'.q_dvd_Q 0)
      have hgt : 1 < B'.q 0 := B'.hq 0
      omega
    have : NeZero q_last := ⟨hq.ne'⟩
    have hneg : (q_last - c_last.val % q_last) % q_last = (-c_last).val := by
      rw [Nat.mod_eq_of_lt (ZMod.val_lt c_last), ZMod.neg_val]
      split_ifs with hz
      · simp [hz]
      · exact Nat.mod_eq_of_lt (Nat.sub_lt hq (ZMod.val_pos.mpr hz))
    have hδ : valMinAbsResidue q_last
        (((q_last - c_last.val % q_last) % q_last) * BinaryGcd.modInv t q_last % q_last) =
        bgvRNSModDownDelta t q_last c_last := by
      rw [hneg, BinaryGcd.modInv_eq_zmod_inv_val hq hcop_t, ← ZMod.val_mul, valMinAbsResidue_val]
      rfl
    dsimp only [bgvRNSModDownResidues]
    rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    have : NeZero (B'.q i) := ⟨B'.q_ne_zero i⟩
    have hcop_i : Nat.Coprime q_last (B'.q i) := (hcop_Q.coprime_dvd_left (B'.q_dvd_Q i)).symm
    dsimp only [Function.comp_apply]
    rw [hδ, BinaryGcd.modInv_eq_zmod_inv_val (B'.q_pos i) hcop_i, ← ZMod.val_intCast,
      Int.toNat_natCast, ← ZMod.val_mul]
    simp [bgvRNSModDown]

/-- `bgvRNSModDownPolyResidues` computes the canonical limb residue lists of `bgvRNSModDownPoly`. -/
theorem bgvRNSModDownPolyResidues_eq {k d t q_last : ℕ} (B' : RNSBasis k)
    (hcop_Q : Nat.Coprime B'.Q q_last) (hcop_t : Nat.Coprime t q_last)
    (r : ∀ i : Fin k, Negacyclic (ZMod (B'.q i)) d) (c_last : Negacyclic (ZMod q_last) d) :
    bgvRNSModDownPolyResidues (List.ofFn B'.q) (List.ofFn fun i => polyResidues (r i).coeffs)
        t q_last (polyResidues c_last.coeffs) =
      List.ofFn fun i => polyResidues (bgvRNSModDownPoly B' t q_last r c_last i).coeffs := by
  dsimp only [bgvRNSModDownPolyResidues]
  rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  dsimp only [Function.comp_apply]
  rw [polyResidues, polyResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, polyResidues]
  refine congrArg List.ofFn <| funext fun j => ?_
  have hscalar := congrArg (fun l => l.getD i.val 0)
    (bgvRNSModDownResidues_eq B' hcop_Q hcop_t (fun l => (r l).coeffs j) (c_last.coeffs j))
  simpa [bgvRNSModDownResidues, bgvRNSModDownPoly, Cslib.ForMathlib.List.zip_ofFn,
    List.getD_eq_getElem?_getD, i.isLt] using hscalar

/-- `bgvModSwitchResidue` computes `(BGV.roundCongruent t q q' x.valMinAbs : ZMod q').val` for
nonzero source and target moduli `q`, `q'`. -/
theorem bgvModSwitchResidue_eq {t q q' : ℕ} [NeZero q] [NeZero q'] (x : ZMod q) :
    bgvModSwitchResidue t q q' x.val =
      ((BGV.roundCongruent t q q' x.valMinAbs : ℤ) : ZMod q').val := by
  rw [bgvModSwitchResidue, valMinAbsResidue_val, ← ZMod.val_intCast, Int.toNat_natCast]

/-- `bgvModSwitchPolyResidues` computes the canonical residues of
`castPoly (q := q') (BGV.roundCongruentPoly t q q' (centerLiftPoly p))`, realizing each component
of `BGV.modSwitch t q q'`. -/
theorem bgvModSwitchPolyResidues_eq {d t q q' : ℕ} [NeZero q] [NeZero q']
    (p : Negacyclic (ZMod q) d) :
    bgvModSwitchPolyResidues t q q' (polyResidues p.coeffs) =
      polyResidues
        (castPoly (q := q') (BGV.roundCongruentPoly t q q' (centerLiftPoly p))).coeffs := by
  rw [bgvModSwitchPolyResidues, polyResidues, polyResidues, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  simpa [castPoly, coeffs_mapPoly, BGV.coeffs_roundCongruentPoly, coeffs_centerLiftPoly] using
    bgvModSwitchResidue_eq (t := t) (q' := q') (p.coeffs j)

/-- `bgvRNSModDownResidues` is computable in polynomial time with binary moduli and residues. -/
@[fun_prop]
theorem computableInPolyTime_bgvRNSModDownResidues {α : Type} {enc : α ↪ List Bool}
    {qs xs : α → List ℕ} {t q_last c_last : α → ℕ}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q_last enc encNat)
    (hc : ComputableInPolyTime c_last enc encNat) :
    ComputableInPolyTime (fun a => bgvRNSModDownResidues (qs a) (xs a) (t a) (q_last a) (c_last a))
      enc (encList encNat) := by
  realize_ppt [bgvRNSModDownResidues]

/-- `bgvRNSModDownPolyResidues` is computable in polynomial time with binary moduli and
residues. -/
@[fun_prop]
theorem computableInPolyTime_bgvRNSModDownPolyResidues {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {limbs : α → List (List ℕ)}
    {t q_last : α → ℕ} {c_last : α → List ℕ}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hlimbs : ComputableInPolyTime limbs enc encPolyVecResidues)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q_last enc encNat)
    (hc : ComputableInPolyTime c_last enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => bgvRNSModDownPolyResidues (qs a) (limbs a) (t a) (q_last a) (c_last a))
      enc encPolyVecResidues := by
  realize_ppt [bgvRNSModDownPolyResidues]

/-- `BGV.roundCongruent` is computable in polynomial time with binary moduli and signed binary
integer input. -/
@[fun_prop]
theorem computableInPolyTime_roundCongruent {α : Type} {enc : α ↪ List Bool}
    {t q q' : α → ℕ} {x : α → ℤ}
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hx : ComputableInPolyTime x enc encIntBin) :
    ComputableInPolyTime (fun a => BGV.roundCongruent (t a) (q a) (q' a) (x a))
      enc encIntBin := by
  unfold BGV.roundCongruent
  fun_prop

/-- `bgvModSwitchResidue` is computable in polynomial time with binary moduli and residue. -/
@[fun_prop]
theorem computableInPolyTime_bgvModSwitchResidue {α : Type} {enc : α ↪ List Bool}
    {t q q' r : α → ℕ}
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun a => bgvModSwitchResidue (t a) (q a) (q' a) (r a)) enc encNat := by
  unfold bgvModSwitchResidue
  fun_prop

/-- `bgvModSwitchPolyResidues` is computable in polynomial time with binary moduli and residue
list. -/
@[fun_prop]
theorem computableInPolyTime_bgvModSwitchPolyResidues {α : Type} {enc : α ↪ List Bool}
    {t q q' : α → ℕ} {a : α → List ℕ}
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => bgvModSwitchPolyResidues (t x) (q x) (q' x) (a x))
      enc (encList encNat) := by
  realize_ppt [bgvModSwitchPolyResidues]

/-! ## Section 3: Limbwise RNS Negacyclic Polynomial Arithmetic -/

/-- Native limbwise RNS polynomial addition reusing `addResidues` on each modulus in `qs`. -/
@[expose] def rnsPolyAddResidues (qs : List ℕ) (a b : List (List ℕ)) : List (List ℕ) :=
  (qs.zip (a.zip b)).map fun (q, a_i, b_i) => addResidues q a_i b_i

/-- Native limbwise RNS negacyclic polynomial multiplication of degree `d`, reusing
`negacyclicMulResidues` on each modulus in `qs`. -/
@[expose] def rnsPolyMulResidues (d : ℕ) (qs : List ℕ) (a b : List (List ℕ)) : List (List ℕ) :=
  (qs.zip (a.zip b)).map fun (q, a_i, b_i) => negacyclicMulResidues d q a_i b_i

/-- `rnsPolyAddResidues` computes limbwise addition in `∀ i, Negacyclic (ZMod (B.q i)) d`. -/
theorem rnsPolyAddResidues_eq {k d : ℕ} (B : RNSBasis k)
    (fa fb : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    rnsPolyAddResidues (List.ofFn B.q)
        (List.ofFn fun i => polyResidues (fa i).coeffs)
        (List.ofFn fun i => polyResidues (fb i).coeffs) =
      List.ofFn fun i => polyResidues (fa i + fb i).coeffs := by
  rw [rnsPolyAddResidues, Cslib.ForMathlib.List.zip_ofFn, Cslib.ForMathlib.List.zip_ofFn,
    List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  exact addResidues_polyResidues (fa i).coeffs (fb i).coeffs

/-- CRT round-trip for RNS polynomial addition: encoding, adding limbwise via
`rnsPolyAddResidues`, and decoding equals `polyResidues (a + b).coeffs`. -/
theorem rnsDecodePoly_rnsPolyAddResidues {k d : ℕ} (B : RNSBasis k)
    (a b : Negacyclic (ZMod B.Q) d) :
    rnsDecodePoly d (List.ofFn B.q)
        (rnsPolyAddResidues (List.ofFn B.q)
          (rnsEncodePoly (List.ofFn B.q) (polyResidues a.coeffs))
          (rnsEncodePoly (List.ofFn B.q) (polyResidues b.coeffs))) =
      polyResidues (a + b).coeffs := by
  have hadd : ∀ i, rnsPolyEquiv B d a i + rnsPolyEquiv B d b i = rnsPolyEquiv B d (a + b) i :=
    fun i => by
      rw [map_add]
      rfl
  rw [rnsEncodePoly_eq, rnsEncodePoly_eq, rnsPolyAddResidues_eq]
  simp_rw [hadd]
  rw [rnsDecodePoly_eq, RingEquiv.symm_apply_apply]

/-- `rnsPolyMulResidues` computes limbwise negacyclic multiplication in
`∀ i, Negacyclic (ZMod (B.q i)) d`. -/
theorem rnsPolyMulResidues_eq {k d : ℕ} (B : RNSBasis k)
    (fa fb : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    rnsPolyMulResidues d (List.ofFn B.q)
        (List.ofFn fun i => polyResidues (fa i).coeffs)
        (List.ofFn fun i => polyResidues (fb i).coeffs) =
      List.ofFn fun i => polyResidues (fa i * fb i).coeffs := by
  rw [rnsPolyMulResidues, Cslib.ForMathlib.List.zip_ofFn, Cslib.ForMathlib.List.zip_ofFn,
    List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  simpa only [Function.comp_apply, polyResidues, Negacyclic.coeffs_mul] using
    negacyclicMulResidues_ofFn (B.q_pos i) (fa i).coeffs (fb i).coeffs

/-- CRT round-trip for RNS negacyclic multiplication: encoding, multiplying limbwise via
`rnsPolyMulResidues`, and decoding equals `polyResidues (a * b).coeffs`. -/
theorem rnsDecodePoly_rnsPolyMulResidues {k d : ℕ} (B : RNSBasis k)
    (a b : Negacyclic (ZMod B.Q) d) :
    rnsDecodePoly d (List.ofFn B.q)
        (rnsPolyMulResidues d (List.ofFn B.q)
          (rnsEncodePoly (List.ofFn B.q) (polyResidues a.coeffs))
          (rnsEncodePoly (List.ofFn B.q) (polyResidues b.coeffs))) =
      polyResidues (a * b).coeffs := by
  have hmul : ∀ i, rnsPolyEquiv B d a i * rnsPolyEquiv B d b i = rnsPolyEquiv B d (a * b) i :=
    fun i => by
      rw [map_mul]
      rfl
  rw [rnsEncodePoly_eq, rnsEncodePoly_eq, rnsPolyMulResidues_eq]
  simp_rw [hmul]
  rw [rnsDecodePoly_eq, RingEquiv.symm_apply_apply]

/-- `rnsPolyAddResidues` is computable in polynomial time with binary moduli and limb lists. -/
@[fun_prop]
theorem computableInPolyTime_rnsPolyAddResidues {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {a b : α → List (List ℕ)}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (hb : ComputableInPolyTime b enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => rnsPolyAddResidues (qs x) (a x) (b x))
      enc encPolyVecResidues := by
  realize_ppt [rnsPolyAddResidues]

/-- `rnsPolyMulResidues` is computable in polynomial time with unary `d` and binary moduli and
limb lists. -/
@[fun_prop]
theorem computableInPolyTime_rnsPolyMulResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {a b : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (hb : ComputableInPolyTime b enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => rnsPolyMulResidues (d x) (qs x) (a x) (b x))
      enc encPolyVecResidues := by
  realize_ppt [rnsPolyMulResidues]

/-! ## Section 4: Closed Non-Degenerate Witnesses -/

-- Witness 1: Pairwise-coprime `k = 3` basis `[5, 7, 11]` (`Q = 385`), degree `d = 4`, plaintext
-- modulus `t = 3`, target modulus `p = 13`, exercising scalar and polynomial CRT round-trips,
-- non-constant negacyclic multiplication with wrap-around, unsigned and centered fast base
-- conversion, BGV RNS `ModDown` on a negative wrapped residue (`c = -19`, `δ = -1`), and
-- single-modulus BGV congruence-preserving modulus switching (`385 → 37` mod `3`).
private example :
    let B : RNSBasis 3 :=
      { q := ![5, 7, 11]
        hq := by
          intro i
          fin_cases i <;> decide
        hcop := by
          intro i j h
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let qs := List.ofFn B.q
    let x : ZMod B.Q := 213
    let a : Negacyclic (ZMod B.Q) 4 := Negacyclic.ofCoeffs ![17, 120, 300, 42]
    let b : Negacyclic (ZMod B.Q) 4 := Negacyclic.ofCoeffs ![9, 250, 14, 199]
    let cPoly : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![-19, 0, 25, -8]
    qs = [5, 7, 11] ∧
      rnsDecodeScalar qs (rnsEncodeScalar qs x.val) = x.val ∧
      rnsDecodePoly 4 qs (rnsEncodePoly qs (polyResidues a.coeffs)) = polyResidues a.coeffs ∧
      rnsDecodePoly 4 qs
        (rnsPolyMulResidues 4 qs (rnsEncodePoly qs (polyResidues a.coeffs))
          (rnsEncodePoly qs (polyResidues b.coeffs))) = polyResidues (a * b).coeffs ∧
      a * b ≠ 0 ∧
      fastBconvResidues qs (rnsEncodeScalar qs x.val) 13 = (fastBconv B (rnsRingEquiv B x) 13).val ∧
      fastBconvCenteredResidues qs (rnsEncodeScalar qs x.val) 13 =
        (fastBconvCentered B (rnsRingEquiv B x) 13).val ∧
      bgvRNSModDownResidues (List.ofFn B.init.q) [1, 2] 3 11 3 = [3, 5] ∧
      bgvRNSModDownPolyResidues (List.ofFn B.init.q)
          (List.ofFn fun i => polyResidues (castPoly (q := B.init.q i) cPoly).coeffs) 3 11
          (polyResidues (castPoly (q := 11) cPoly).coeffs) =
        (List.ofFn fun i => polyResidues
          (bgvRNSModDownPoly B.init 3 11
            (fun l => castPoly (q := B.init.q l) cPoly) (castPoly (q := 11) cPoly) i).coeffs) ∧
      bgvModSwitchResidue 3 385 37 300 = 30 ∧
      bgvModSwitchPolyResidues 3 B.Q 37 (polyResidues a.coeffs) =
        polyResidues
          (castPoly (q := 37) (BGV.roundCongruentPoly 3 B.Q 37 (centerLiftPoly a))).coeffs := by
  intro B qs x a b cPoly
  have hqs : qs = [5, 7, 11] := by decide
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  have hab : a * b ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Negacyclic (ZMod B.Q) 4 => p.coeffs 0) h0
    have hnz : (a * b).coeffs 0 ≠ 0 := by decide
    exact hnz hc
  have hmd : bgvRNSModDownResidues (List.ofFn B.init.q) [1, 2] 3 11 3 = [3, 5] := by
    have h1 := bgvRNSModDownResidues_eq B.init (t := 3) (q_last := 11)
      B.coprime_init_Q_last (by decide)
      (fun i => ((-19 : ℤ) : ZMod (B.init.q i))) ((-19 : ℤ) : ZMod 11)
    have hinv3 : ((3 : ℕ) : ZMod 11)⁻¹ = 4 := ZMod.inv_eq_of_mul_eq_one 11 3 4 (by decide)
    have hδ : bgvRNSModDownDelta 3 11 ((-19 : ℤ) : ZMod 11) = -1 := by
      rw [bgvRNSModDownDelta, hinv3]
      decide
    have hmd_int : bgvRNSModDownInt 3 11 (-19) = -2 := by
      rw [bgvRNSModDownInt, hδ]
      decide
    have h2 : (List.ofFn fun i =>
        (bgvRNSModDown B.init 3 11 (fun j => ((-19 : ℤ) : ZMod (B.init.q j)))
          ((-19 : ℤ) : ZMod 11) i).val) = [3, 5] := by
      simp_rw [bgvRNSModDown_eq_cast B.init 3 11 B.coprime_init_Q_last (by decide) (-19), hmd_int]
      decide
    have hxs : (List.ofFn fun i : Fin 2 => (((-19 : ℤ) : ZMod (B.init.q i)).val)) = [1, 2] := by
      decide
    have hcl : (((-19 : ℤ) : ZMod 11).val) = 3 := by decide
    rw [hxs, hcl, h2] at h1
    exact h1
  refine ⟨hqs, rnsDecodeScalar_rnsEncodeScalar B x, rnsDecodePoly_rnsEncodePoly B a,
    rnsDecodePoly_rnsPolyMulResidues B a b, hab,
    by rw [rnsEncodeScalar_eq, fastBconvResidues_eq],
    by rw [rnsEncodeScalar_eq, fastBconvCenteredResidues_eq],
    hmd, bgvRNSModDownPolyResidues_eq B.init B.coprime_init_Q_last (by decide) _ _,
    by decide, bgvModSwitchPolyResidues_eq a⟩

-- Witness 2: Non-coprime moduli `[6, 10]` violate CRT reconstruction (`rnsDecodeScalar` is always
-- even modulo `60` since both cofactors `10` and `6` are even, so odd `13` cannot round-trip).
private example :
    rnsDecodeScalar [6, 10] (rnsEncodeScalar [6, 10] 13) ≠ 13 := by
  simp only [rnsDecodeScalar, rnsEncodeScalar, fastBconvResidues, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.zip_cons_cons, List.zip_nil_left, List.sum_cons,
    List.sum_nil, Nat.add_zero]
  omega

end Cslib.Crypto.RLWE
