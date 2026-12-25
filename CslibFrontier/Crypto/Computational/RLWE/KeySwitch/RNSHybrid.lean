/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Hybrid
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic
public import CslibFrontier.Crypto.Computational.RLWE.Tensor
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.Fin.FoldSum
import Mathlib.Tactic.Ring

/-!
# RNS-CRT Digit-Decomposed Hybrid Key-Switching, Relinearization, and Rotation

Defines and analyzes RNS-CRT digit-decomposed special-modulus (`B.Q * P`) hybrid key-switching,
quadratic relinearization, and odd Galois substitution/rotation key-switching over
`Negacyclic (ZMod B.Q) d` for an `RNSBasis k` `B` (background: [BajardEynardHasanZucca2017],
[BrakerskiGentryVaikuntanathan2014], [CheonHanKimKimSong2018], [CheonKimKimSong2017],
[FanVercauteren2012], [GentryHaleviSmart2012], [GentryHaleviSmart2012b],
[HaleviPolyakovShoup2019]):

1. **RNS-CRT digit decomposition (`rnsDigitDecomp`, `coeffs_rnsDigitDecomp`,
   `abs_rnsDigitDecomp_le`, `rnsDigitDecomp_recompose`):** decomposes a polynomial
   `a : Negacyclic (ZMod B.Q) d` into `k` centered integer CRT limbs
   `u_j = [(a mod q_j) * Q_j⁻¹]_{q_j}` via `rnsCoeffCentered` and `rnsRingEquiv`, satisfying
   `|(u_j).coeffs r| ≤ B.q j / 2` and exact modular recomposition
   `∑ j, (B.cofactorNat j : ZMod B.Q) • castPoly (u_j) = a`.
2. **RNS-CRT hybrid key-switching (`IsRNSHybridKSK`, `rnsHybridKeySwitch`,
   `rnsHybridKeySwitchImpl`, `rnsHybridKeySwitch_eq_rnsHybridKeySwitchImpl`,
   `rnsHybridKSNoiseBound`, `phase_rnsHybridKeySwitch_noise_le`):** instantiates
   `hybridKeySwitchWith` with `rnsDigitDecomp` and CRT cofactor weights `B.cofactorNat`, delegating
   to `phase_hybridKeySwitchWith_of_dot_le` and `abs_rnsRelinNoise_le` to obtain the sharp
   heterogeneous limb-sum noise bound `(d * (∑ j, B.q j / 2) * B_ksk + (P / 2) * (1 + ‖s₂‖₁)) / P`
   (covering both `t`-scaled BGV and unscaled `t = 1` BFV/CKKS via `Nat.coprime_one_left P`). A
   `Vector`-materialized `@[csimp]` compiler implementation (`rnsHybridKeySwitchImpl`) tabulates
   intermediate polynomials and CRT digits into flat `Vector` buffers between calls.
3. **Hybrid relinearization, Galois rotation, and strict noise suppression (`rnsHybridRelin`,
   `rnsHybridRelinImpl`, `rnsHybridRelin_eq_rnsHybridRelinImpl`, `phase_rnsHybridRelin_noise_le`,
   `rnsHybridAutomorphKeySwitch`, `phase_rnsHybridAutomorphKeySwitch_noise_le`,
   `rnsHybridKSNoiseBound_lt_one_iff`):** applies `rnsHybridKeySwitch` to degree-2 `QuadCiphertext`
   relinearization (`s ^ 2 → s`, with its own `Vector`-materialized `@[csimp]` implementation
   `rnsHybridRelinImpl` tabulating intermediate coefficients into flat `Vector` buffers between
   calls) and odd
   Galois substitutions `τ_g` (`τ_g(s) → s`, which are automorphisms/rotations when
   `Nat.Coprime g d`), and characterizes exactly when the auxiliary modulus `P` strictly suppresses
   key-switching noise below unscaled (`P = 1`) RNS digit key-switching.

## Scope

All eight public definitions (`rnsDigitDecomp`, `IsRNSHybridKSK`, `rnsHybridKeySwitch`,
`rnsHybridKeySwitchImpl`, `rnsHybridKSNoiseBound`, `rnsHybridRelin`, `rnsHybridRelinImpl`,
`rnsHybridAutomorphKeySwitch`) are `100%` computable (`0` `noncomputable` definitions); six are
`@[expose]`, while `rnsHybridKeySwitchImpl` and `rnsHybridRelinImpl` are wired via `@[csimp]` so
single and chained calls materialize intermediate `Negacyclic` polynomials and CRT digits into flat
`Vector` buffers once per call (reusing `materializePoly` and `materializeCiphertext` from
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch.lean`). Compiled `#eval` checks in
`CslibFrontierTests.Crypto.RNSArithmetic` serve strictly as finite regression tests at
`steps = 16`, not asymptotic runtime certificates. For `rnsHybridAutomorphKeySwitch`, `Odd g`
suffices for the ring substitution endomorphism `galoisAutomorph g hg` (`X ↦ X ^ g`) and its
phase identity, while an automorphism / slot rotation additionally requires `Nat.Coprime g d`
(automatic for power-of-two `d`, whereas e.g. at `d = g = 3` the substitution sends `X ↦ -1`).
`t = 1` specializes `phase_rnsHybridKeySwitch_noise_le` to the unscaled BFV/CKKS case directly via
`Nat.coprime_one_left P` without duplicate wrapper lemmas. All theorems derive `NeZero B.Q`
internally from `B.Q_ne_zero` without redundant typeclass premises.

Multi-digit RNS gadget partitioning (grouping multiple primes per digit `dnum`), pure-RNS `ModUp`
base extension onto an auxiliary RNS basis `P = ∏ p_r`, probabilistic/sub-Gaussian noise bounds,
and RLWE/circular security reductions are out of scope. Contrast with
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Hybrid.lean` (radix-`2^b` and single-digit
hybrid key switching) and `CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic.lean` (unscaled
`P = 1` pure-RNS relinearization `rnsRelin`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.rnsDigitDecomp`: centered CRT digit decomposition of
  `a : Negacyclic (ZMod B.Q) d` into `k` integer polynomials with limb bounds `B.q j / 2`.
* `Cslib.Crypto.RLWE.IsRNSHybridKSK`: validity predicate for a `t`-scaled RNS-CRT hybrid
  key-switching key over `ZMod (B.Q * P)` with CRT cofactor weights `B.cofactorNat`.
* `Cslib.Crypto.RLWE.rnsHybridKeySwitch`, `Cslib.Crypto.RLWE.rnsHybridKeySwitchImpl`: RNS-CRT
  digit-decomposed hybrid key-switching over `ZMod (B.Q * P)` and its `Vector`-materialized
  `@[csimp]` compiler implementation.
* `Cslib.Crypto.RLWE.rnsHybridKSNoiseBound`: integer floor-divided worst-case `ℓ_∞` noise bound
  `(d * (∑ j, B.q j / 2) * B_ksk + (P / 2) * (1 + sNorm)) / P`.
* `Cslib.Crypto.RLWE.rnsHybridRelin`, `Cslib.Crypto.RLWE.rnsHybridRelinImpl`: RNS-CRT hybrid
  relinearization of a `QuadCiphertext` and its `Vector`-materialized `@[csimp]` compiler
  implementation.
* `Cslib.Crypto.RLWE.rnsHybridAutomorphKeySwitch`: odd Galois substitution `τ_g` (an automorphism /
  rotation when `Nat.Coprime g d`) followed by RNS-CRT hybrid key-switching from `τ_g(s)` back to
  `s`.

## Main results

* `Cslib.Crypto.RLWE.coeffs_rnsDigitDecomp`, `Cslib.Crypto.RLWE.abs_rnsDigitDecomp_le`,
  `Cslib.Crypto.RLWE.rnsDigitDecomp_recompose`: coefficient equation, per-limb bound
  `|(u_j)_r| ≤ B.q j / 2`, and exact CRT recomposition under `B.cofactorNat`.
* `Cslib.Crypto.RLWE.rnsHybridKeySwitch_eq_rnsHybridKeySwitchImpl`,
  `Cslib.Crypto.RLWE.rnsHybridRelin_eq_rnsHybridRelinImpl`: `@[csimp]` compiler-replacement
  equalities for `rnsHybridKeySwitch` and `rnsHybridRelin`.
* `Cslib.Crypto.RLWE.rnsHybridKSNoiseBound_one`: simplification at `P = 1` recovering the unscaled
  RNS noise bound `d * (∑ j, B.q j / 2) * B_ksk`.
* `Cslib.Crypto.RLWE.phase_rnsHybridKeySwitch_noise_le`: `t`-scaled (BGV) and unscaled `t = 1`
  (BFV/CKKS) RNS hybrid key-switching phase identity and `rnsHybridKSNoiseBound` bound.
* `Cslib.Crypto.RLWE.phase_rnsHybridRelin_noise_le`: phase identity and `rnsHybridKSNoiseBound`
  bound for `rnsHybridRelin`.
* `Cslib.Crypto.RLWE.phase_rnsHybridAutomorphKeySwitch_noise_le`: phase identity and
  `rnsHybridKSNoiseBound` bound for `rnsHybridAutomorphKeySwitch`.
* `Cslib.Crypto.RLWE.rnsHybridKSNoiseBound_lt_one_iff`: exact characterization of when auxiliary
  modulus `P` strictly reduces `rnsHybridKSNoiseBound` below unscaled (`P = 1`) RNS switching.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography --
  SAC 2016, LNCS, Springer, 2017, pp. 423–442.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  2014, pp. 1–36.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology -- EUROCRYPT 2018, LNCS, Springer,
  2018, pp. 360–384.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624, Springer,
  2017, pp. 409–437.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology -- EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 465–482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology -- CRYPTO 2012, LNCS 7417, Springer,
  2012, pp. 850–867.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], Topics in Cryptology -- CT-RSA 2019, LNCS, Springer, 2019,
  pp. 83–105.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Finset
open scoped Matrix

/-! ### 1. RNS-CRT Digit Decomposition -/

/-- Centered CRT digit decomposition of `a : Negacyclic (ZMod B.Q) d` with respect to
`B : RNSBasis k`: limb `j` has coefficient `rnsCoeffCentered B (rnsRingEquiv B (a.coeffs r)) j`,
satisfying `|u_j| ≤ B.q j / 2` and recomposing `a` under the CRT cofactor weights
`B.cofactorNat`. -/
@[expose] def rnsDigitDecomp {k d : ℕ} (B : RNSBasis k) (a : Negacyclic (ZMod B.Q) d) :
    Fin k → Negacyclic ℤ d :=
  fun j => Negacyclic.ofCoeffs fun r => rnsCoeffCentered B (rnsRingEquiv B (a.coeffs r)) j

@[simp] theorem coeffs_rnsDigitDecomp {k d : ℕ} (B : RNSBasis k) (a : Negacyclic (ZMod B.Q) d)
    (j : Fin k) (r : Fin d) :
    (rnsDigitDecomp B a j).coeffs r = rnsCoeffCentered B (rnsRingEquiv B (a.coeffs r)) j := rfl

/-- Every coefficient of limb `j` of `rnsDigitDecomp B a` has absolute value at most
`B.q j / 2`. -/
theorem abs_rnsDigitDecomp_le {k d : ℕ} (B : RNSBasis k) (a : Negacyclic (ZMod B.Q) d)
    (j : Fin k) (r : Fin d) :
    |(rnsDigitDecomp B a j).coeffs r| ≤ (B.q j / 2 : ℕ) := by
  have : NeZero (B.q j) := ⟨B.q_ne_zero j⟩
  rw [coeffs_rnsDigitDecomp, rnsCoeffCentered, ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _)

/-- Exact CRT recomposition of `rnsDigitDecomp B a` under the cofactor weights `B.cofactorNat`:
`∑ j, (B.cofactorNat j : ZMod B.Q) • castPoly (rnsDigitDecomp B a j) = a`. -/
theorem rnsDigitDecomp_recompose {k d : ℕ} (B : RNSBasis k) (a : Negacyclic (ZMod B.Q) d) :
    (∑ j : Fin k, (B.cofactorNat j : ZMod B.Q) • castPoly (rnsDigitDecomp B a j)) = a := by
  apply (rnsPolyEquiv B d).injective
  funext i
  ext r
  have hsum := rnsCoeffCentered_sum_cast B (rnsRingEquiv B (a.coeffs r)) i
  rw [rnsPolyEquiv_coeffs, rnsPolyEquiv_coeffs, ← hsum]
  simp only [rnsRingEquiv_apply, Negacyclic.coeffs_sum, Finset.sum_apply,
    Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_mapPoly, Int.coe_castRingHom,
    coeffs_rnsDigitDecomp, smul_eq_mul, map_sum, map_mul, map_natCast, map_intCast,
    Int.cast_sum, Int.cast_mul, RNSBasis.cofactor_eq_natCast, Int.cast_natCast, mul_comm]

/-! ### 2. RNS-CRT Hybrid Key-Switching and Materialized Compiler Implementation -/

/-- Validity predicate for a `t`-scaled RNS-CRT hybrid key-switching key over `ZMod (B.Q * P)` from
`s₁` to `s₂`: entry `j : Fin k` has phase `(P * B.cofactorNat j) • s₁ + t • e_ksk j` under `s₂`.
Setting `t = 1` specializes to unscaled BFV/CKKS keys; general `t` covers BGV. -/
@[expose] def IsRNSHybridKSK {k d : ℕ} (B : RNSBasis k) (t P : ℕ)
    (s₁ s₂ : Negacyclic ℤ d) (ksk : KeySwitchKey d (B.Q * P) k)
    (e_ksk : Fin k → Negacyclic ℤ d) : Prop :=
  ∀ j : Fin k, (ksk.entries j).phase (castPoly s₂) =
    ((P * B.cofactorNat j : ℕ) : ZMod (B.Q * P)) • castPoly s₁ +
      (t : ZMod (B.Q * P)) • castPoly (e_ksk j)

/-- RNS-CRT digit-decomposed hybrid key-switching over `ZMod (B.Q * P)`: decomposes `ct.mask` into
`k` centered CRT limbs via `rnsDigitDecomp B` and delegates to `hybridKeySwitchWith t P`. -/
@[expose] def rnsHybridKeySwitch {k d : ℕ} (B : RNSBasis k) (t P : ℕ)
    (ksk : KeySwitchKey d (B.Q * P) k) (ct : Ciphertext d B.Q) : Ciphertext d B.Q :=
  hybridKeySwitchWith t P (rnsDigitDecomp B ct.mask) ksk ct

/-- Materialized `Vector`-backed compiler implementation of `rnsHybridKeySwitch`: tabulates
`ct.mask`, `ct.body`, the `k` centered CRT digits, each `ksk.entries j`, the running
`ZMod (B.Q * P)` sum, and the final `modDownPoly` output into flat `Vector` buffers between
calls. -/
def rnsHybridKeySwitchImpl {k d : ℕ} (B : RNSBasis k) (t P : ℕ)
    (ksk : KeySwitchKey d (B.Q * P) k) (ct : Ciphertext d B.Q) : Ciphertext d B.Q :=
  let ctMask := Vector.ofFn ct.mask.coeffs
  let ctBody := Vector.ofFn ct.body.coeffs
  let uTab : Vector (Vector (ZMod (B.Q * P)) k) d := Vector.ofFn fun r : Fin d =>
    let res := rnsRingEquiv B ctMask[r.val]
    Vector.ofFn fun j : Fin k => (rnsCoeffCentered B res j : ZMod (B.Q * P))
  let acc : Negacyclic (ZMod (B.Q * P)) d × Negacyclic (ZMod (B.Q * P)) d :=
    Fin.foldl k (fun s j =>
      let uj : Negacyclic (ZMod (B.Q * P)) d := Negacyclic.ofCoeffs fun r => uTab[r.val][j.val]
      let kj := materializeCiphertext (ksk.entries j)
      (materializePoly (s.1 + uj * kj.mask), materializePoly (s.2 + uj * kj.body))) (0, 0)
  materializeCiphertext ⟨modDownPoly t P B.Q (-acc.1),
    Negacyclic.ofCoeffs ctBody.get + modDownPoly t P B.Q (-acc.2)⟩

/-- Compiled code replaces `rnsHybridKeySwitch` with `rnsHybridKeySwitchImpl`, computing the
`ZMod (B.Q * P)` key-switch accumulator once and materializing every polynomial into flat
`Vector` buffers. -/
@[csimp] theorem rnsHybridKeySwitch_eq_rnsHybridKeySwitchImpl :
    @rnsHybridKeySwitch = @rnsHybridKeySwitchImpl := by
  funext k d B t P ksk ct
  have hu (j : Fin k) :
      (Negacyclic.ofCoeffs fun r : Fin d =>
        (Vector.ofFn fun r : Fin d =>
          Vector.ofFn fun j : Fin k =>
            (rnsCoeffCentered B (rnsRingEquiv B (Vector.ofFn ct.mask.coeffs)[r.val]) j :
              ZMod (B.Q * P)))[r.val][j.val]) =
        castPoly (rnsDigitDecomp B ct.mask j) := by
    ext r
    simp only [Vector.getElem_ofFn, coeffs_mapPoly, Int.coe_castRingHom, coeffs_rnsDigitDecomp]
  have hfold :
      Fin.foldl k (fun s j =>
        (s.1 + castPoly (rnsDigitDecomp B ct.mask j) * (ksk.entries j).mask,
          s.2 + castPoly (rnsDigitDecomp B ct.mask j) * (ksk.entries j).body))
        (0, 0) =
      (∑ j : Fin k, castPoly (rnsDigitDecomp B ct.mask j) * (ksk.entries j).mask,
        ∑ j : Fin k, castPoly (rnsDigitDecomp B ct.mask j) * (ksk.entries j).body) := by
    have h := Cslib.ForMathlib.Fin.foldl_add
      (fun j : Fin k =>
        (castPoly (q := B.Q * P) (rnsDigitDecomp B ct.mask j) * (ksk.entries j).mask,
          castPoly (q := B.Q * P) (rnsDigitDecomp B ct.mask j) * (ksk.entries j).body))
      (0 : Negacyclic (ZMod (B.Q * P)) d × Negacyclic (ZMod (B.Q * P)) d)
    rw [zero_add] at h
    exact h.trans (Prod.ext (by simp only [Prod.fst_sum]) (by simp only [Prod.snd_sum]))
  have hbody : Negacyclic.ofCoeffs (Vector.ofFn ct.body.coeffs).get = ct.body :=
    materializePoly_eq ct.body
  simp only [rnsHybridKeySwitchImpl, materializePoly_eq, materializeCiphertext_eq, hu, hfold,
    hbody]
  simp only [rnsHybridKeySwitch, hybridKeySwitchWith, keySwitchWith, Ciphertext.body_zero,
    zero_sub]

/-- Worst-case per-coefficient `ℓ_∞` noise bound on the `t`-quotient error `q_err` of
`rnsHybridKeySwitch`: integer floor division
`(d * (∑ j, B.q j / 2) * B_ksk + (P / 2) * (1 + sNorm)) / P`. At `P = 1`, simplifies identically
to the unscaled RNS noise bound `d * (∑ j, B.q j / 2) * B_ksk`. -/
@[expose] def rnsHybridKSNoiseBound {k : ℕ} (B : RNSBasis k) (d P B_ksk sNorm : ℕ) : ℕ :=
  (d * (∑ j : Fin k, B.q j / 2) * B_ksk + (P / 2) * (1 + sNorm)) / P

@[simp] theorem rnsHybridKSNoiseBound_one {k : ℕ} (B : RNSBasis k) (d B_ksk sNorm : ℕ) :
    rnsHybridKSNoiseBound B d 1 B_ksk sNorm = d * (∑ j : Fin k, B.q j / 2) * B_ksk := by
  simp [rnsHybridKSNoiseBound]

/-- Exact phase identity and sharp heterogeneous limb-sum noise bound for `rnsHybridKeySwitch`:
for `0 < P`, `Nat.Coprime t P`, and a `t`-scaled RNS hybrid key `ksk` over `ZMod (B.Q * P)` with
`‖e_ksk j‖_∞ ≤ B_ksk`, the switched phase equals
`ct.phase (castPoly s₁) - (t : ZMod B.Q) • castPoly q_err` with
`|q_err.coeffs i| ≤ rnsHybridKSNoiseBound B d P B_ksk (∑ l, (s₂.coeffs l).natAbs)`. -/
theorem phase_rnsHybridKeySwitch_noise_le {k d B_ksk : ℕ} (B : RNSBasis k) (t P : ℕ)
    (hP : 0 < P) (hcop : Nat.Coprime t P) (ksk : KeySwitchKey d (B.Q * P) k)
    (ct : Ciphertext d B.Q) (s₁ s₂ : Negacyclic ℤ d) (e_ksk : Fin k → Negacyclic ℤ d)
    (hksk : IsRNSHybridKSK B t P s₁ s₂ ksk e_ksk)
    (he_bd : ∀ j i, |(e_ksk j).coeffs i| ≤ (B_ksk : ℤ)) :
    ∃ q_err : Negacyclic ℤ d,
      (rnsHybridKeySwitch B t P ksk ct).phase (castPoly s₂) =
        ct.phase (castPoly s₁) - (t : ZMod B.Q) • castPoly q_err ∧
      ∀ i : Fin d, |q_err.coeffs i| ≤
        (rnsHybridKSNoiseBound B d P B_ksk (∑ l : Fin d, (s₂.coeffs l).natAbs) : ℕ) := by
  obtain ⟨q_err, hph, hbd⟩ := phase_hybridKeySwitchWith_of_dot_le
    (B_dot := d * (∑ j : Fin k, B.q j / 2) * B_ksk) t P hP hcop
    (rnsDigitDecomp B ct.mask) ksk ct s₁ s₂ B.cofactorNat e_ksk
    (rnsDigitDecomp_recompose B ct.mask) hksk
    (fun i => abs_rnsRelinNoise_le (B := B) he_bd (fun l => ⟨0, 0, rnsPolyEquiv B d ct.mask l⟩) i)
  refine ⟨q_err, hph, fun i => ?_⟩
  have hnorm : (∑ l : Fin d, |s₂.coeffs l|) = ((∑ l : Fin d, (s₂.coeffs l).natAbs : ℕ) : ℤ) := by
    simp only [Nat.cast_sum, Int.natCast_natAbs]
  have hnat : P * (q_err.coeffs i).natAbs ≤
      d * (∑ j : Fin k, B.q j / 2) * B_ksk +
        (P / 2) * (1 + ∑ l : Fin d, (s₂.coeffs l).natAbs) := by
    have hi := hbd i
    rw [hnorm, ← Int.natCast_natAbs] at hi
    exact_mod_cast hi
  rw [← Int.natCast_natAbs, rnsHybridKSNoiseBound]
  exact Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le hP).mpr (by rwa [mul_comm]))

/-! ### 3. RNS-CRT Hybrid Relinearization, Galois Rotation, and Noise Suppression -/

/-- RNS-CRT hybrid relinearization of a quadratic ciphertext `qct : QuadCiphertext (ZMod B.Q) d`:
key-switches `⟨-qct.c2, qct.c0⟩` from `s ^ 2` to `s` via `rnsHybridKeySwitch` and adds
`⟨-qct.c1, 0⟩`. -/
@[expose] def rnsHybridRelin {k d : ℕ} (B : RNSBasis k) (t P : ℕ)
    (rlk : KeySwitchKey d (B.Q * P) k) (qct : QuadCiphertext (ZMod B.Q) d) : Ciphertext d B.Q :=
  ⟨-qct.c1, 0⟩ + rnsHybridKeySwitch B t P rlk ⟨-qct.c2, qct.c0⟩

/-- Materialized `Vector`-backed compiler implementation of `rnsHybridRelin`: materializes
`qct.c1`, delegates key-switching to `rnsHybridKeySwitchImpl`, and tabulates the output ciphertext
coefficients into flat `Vector` buffers between calls. -/
def rnsHybridRelinImpl {k d : ℕ} (B : RNSBasis k) (t P : ℕ)
    (rlk : KeySwitchKey d (B.Q * P) k) (qct : QuadCiphertext (ZMod B.Q) d) : Ciphertext d B.Q :=
  let c1 := materializePoly qct.c1
  let sw := rnsHybridKeySwitchImpl B t P rlk ⟨-qct.c2, qct.c0⟩
  materializeCiphertext ⟨-c1 + sw.mask, sw.body⟩

/-- Compiled code replaces `rnsHybridRelin` with `rnsHybridRelinImpl`, establishing output
agreement while materializing `qct.c1` and the output ciphertext coefficients into flat `Vector`
buffers between calls. -/
@[csimp] theorem rnsHybridRelin_eq_rnsHybridRelinImpl :
    @rnsHybridRelin = @rnsHybridRelinImpl := by
  funext k d B t P rlk qct
  simp only [rnsHybridRelin, rnsHybridRelinImpl, materializePoly_eq, materializeCiphertext_eq,
    ← rnsHybridKeySwitch_eq_rnsHybridKeySwitchImpl]
  cases rnsHybridKeySwitch B t P rlk ⟨-qct.c2, qct.c0⟩ with
  | mk m b =>
    change ({ mask := -qct.c1 + m, body := 0 + b } : Ciphertext d B.Q) = _
    rw [zero_add]

/-- Exact phase identity and `rnsHybridKSNoiseBound` noise bound for `rnsHybridRelin`: for `0 < P`,
`Nat.Coprime t P`, and a `t`-scaled relinearization key `rlk` from `s ^ 2` to `s`,
`(rnsHybridRelin B t P rlk qct).phase (castPoly s) =
  qct.phase (castPoly s) - (t : ZMod B.Q) • castPoly q_err`. -/
theorem phase_rnsHybridRelin_noise_le {k d B_ksk : ℕ} (B : RNSBasis k) (t P : ℕ)
    (hP : 0 < P) (hcop : Nat.Coprime t P) (rlk : KeySwitchKey d (B.Q * P) k)
    (qct : QuadCiphertext (ZMod B.Q) d) (s : Negacyclic ℤ d) (e_rlk : Fin k → Negacyclic ℤ d)
    (hrlk : IsRNSHybridKSK B t P (s ^ 2) s rlk e_rlk)
    (he_bd : ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) :
    ∃ q_err : Negacyclic ℤ d,
      (rnsHybridRelin B t P rlk qct).phase (castPoly s) =
        qct.phase (castPoly s) - (t : ZMod B.Q) • castPoly q_err ∧
      ∀ i : Fin d, |q_err.coeffs i| ≤
        (rnsHybridKSNoiseBound B d P B_ksk (∑ l : Fin d, (s.coeffs l).natAbs) : ℕ) := by
  obtain ⟨q_err, hph, hbd⟩ := phase_rnsHybridKeySwitch_noise_le B t P hP hcop rlk
    ⟨-qct.c2, qct.c0⟩ (s ^ 2) s e_rlk hrlk he_bd
  refine ⟨q_err, ?_, hbd⟩
  rw [rnsHybridRelin, Ciphertext.phase_add, hph, map_pow]
  simp only [Ciphertext.phase, QuadCiphertext.phase]
  ring

/-- RNS-CRT hybrid Galois substitution key-switching: applies the odd ring substitution
endomorphism `τ_g` (`X ↦ X ^ g`) to `ct` and switches from `τ_g(s)` back to `s` via
`rnsHybridKeySwitch`. When `Nat.Coprime g d` (automatic for power-of-two `d`), `τ_g` is an
automorphism / rotation; e.g. at `d = g = 3`, `τ_g` sends `X ↦ -1` and is not a rotation. -/
@[expose] def rnsHybridAutomorphKeySwitch {k d : ℕ} (B : RNSBasis k) (t P g : ℕ) (hg : Odd g)
    (autk : KeySwitchKey d (B.Q * P) k) (ct : Ciphertext d B.Q) : Ciphertext d B.Q :=
  rnsHybridKeySwitch B t P autk (ct.mapAut g hg)

/-- Exact phase identity and `rnsHybridKSNoiseBound` noise bound for `rnsHybridAutomorphKeySwitch`:
for `0 < P`, `Nat.Coprime t P`, odd `g`, and a `t`-scaled key `autk` from `τ_g(s)` to `s`, the
switched phase equals `galoisAutomorph g hg (ct.phase (castPoly s)) - (t : ZMod B.Q) • castPoly
q_err`. This holds for every odd `g` (the substitution endomorphism `X ↦ X ^ g`); interpreting
`τ_g` as an automorphism / slot rotation additionally requires `Nat.Coprime g d` (automatic for
power-of-two `d`, whereas e.g. `d = g = 3` sends `X ↦ -1`). -/
theorem phase_rnsHybridAutomorphKeySwitch_noise_le {k d B_ksk : ℕ} (B : RNSBasis k)
    (t P g : ℕ) (hP : 0 < P) (hcop : Nat.Coprime t P) (hg : Odd g)
    (autk : KeySwitchKey d (B.Q * P) k) (ct : Ciphertext d B.Q)
    (s : Negacyclic ℤ d) (e_autk : Fin k → Negacyclic ℤ d)
    (hautk : IsRNSHybridKSK B t P (galoisAutomorph g hg s) s autk e_autk)
    (he_bd : ∀ j i, |(e_autk j).coeffs i| ≤ (B_ksk : ℤ)) :
    ∃ q_err : Negacyclic ℤ d,
      (rnsHybridAutomorphKeySwitch B t P g hg autk ct).phase (castPoly s) =
        galoisAutomorph g hg (ct.phase (castPoly s)) - (t : ZMod B.Q) • castPoly q_err ∧
      ∀ i : Fin d, |q_err.coeffs i| ≤
        (rnsHybridKSNoiseBound B d P B_ksk (∑ l : Fin d, (s.coeffs l).natAbs) : ℕ) := by
  obtain ⟨q_err, hph, hbd⟩ := phase_rnsHybridKeySwitch_noise_le B t P hP hcop autk
    (ct.mapAut g hg) (galoisAutomorph g hg s) s e_autk hautk he_bd
  refine ⟨q_err, ?_, hbd⟩
  rw [rnsHybridAutomorphKeySwitch, hph, castPoly, mapPoly_galoisAutomorph, ← castPoly,
    Ciphertext.phase_mapAut]

/-- Exact characterization of strict noise suppression by auxiliary modulus `P > 0` over unscaled
(`P = 1`) RNS digit key-switching: `rnsHybridKSNoiseBound B d P B_ksk sNorm` is strictly smaller
than `d * (∑ j, B.q j / 2) * B_ksk` if and only if
`(P / 2) * (1 + sNorm) < (P - 1) * (d * (∑ j, B.q j / 2) * B_ksk)`. -/
theorem rnsHybridKSNoiseBound_lt_one_iff {k : ℕ} (B : RNSBasis k) (d P B_ksk sNorm : ℕ)
    (hP : 0 < P) :
    rnsHybridKSNoiseBound B d P B_ksk sNorm < rnsHybridKSNoiseBound B d 1 B_ksk sNorm ↔
      (P / 2) * (1 + sNorm) < (P - 1) * (d * (∑ j : Fin k, B.q j / 2) * B_ksk) := by
  set K := d * (∑ j : Fin k, B.q j / 2) * B_ksk
  rw [rnsHybridKSNoiseBound, rnsHybridKSNoiseBound_one, Nat.div_lt_iff_lt_mul hP]
  have hmul : K * P = K + (P - 1) * K := by
    cases P with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  change K + P / 2 * (1 + sNorm) < K * P ↔ P / 2 * (1 + sNorm) < (P - 1) * K
  rw [hmul]
  omega

/-! ### 4. Joint-Satisfiability and Boundary Witnesses -/

private def basis7_11 : RNSBasis 2 where
  q := ![7, 11]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

-- Witness 1: Concrete `k = 2` RNS basis `B = [7, 11]` (`Q = 77`), auxiliary modulus `P = 13`,
-- `d = 4`, nonzero ternary secrets `s₁, s₂` (`‖s₂‖₁ = 3`), nonzero KSK noise `B_ksk = 1`:
-- verifies exact CRT digit recomposition, BGV (`t = 2`) and CKKS/BFV (`t = 1`) hybrid switching,
-- hybrid relinearization on `tensorMul`, and 8x strict noise reduction (`4 < 32`) vs `P = 1`.
private example :
    let B := basis7_11
    let s₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let e : Fin 2 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, -1, 1, 0]
    let ak : Fin 2 → Negacyclic (ZMod (B.Q * 13)) 4 :=
      ![Negacyclic.ofCoeffs ![3, 5, 7, 11], Negacyclic.ofCoeffs ![2, 4, 6, 8]]
    let mkKSK (t : ℕ) (s_in : Negacyclic ℤ 4) : KeySwitchKey 4 (B.Q * 13) 2 := ⟨fun j =>
      ⟨ak j, ak j * castPoly s₂ +
        ((13 * B.cofactorNat j : ℕ) : ZMod (B.Q * 13)) • castPoly s_in +
        (t : ZMod (B.Q * 13)) • castPoly (e j)⟩⟩
    let ct₁ : Ciphertext 4 B.Q :=
      ⟨Negacyclic.ofCoeffs ![13, 29, 41, 53], Negacyclic.ofCoeffs ![7, 19, 31, 61]⟩
    let ct₂ : Ciphertext 4 B.Q :=
      ⟨Negacyclic.ofCoeffs ![5, 17, 23, 37], Negacyclic.ofCoeffs ![11, 21, 43, 59]⟩
    (∑ j : Fin 2, (B.cofactorNat j : ZMod B.Q) • castPoly (rnsDigitDecomp B ct₁.mask j)) =
        ct₁.mask ∧
      rnsHybridKSNoiseBound B 4 13 1 3 < rnsHybridKSNoiseBound B 4 1 1 3 ∧
      (∃ q_err : Negacyclic ℤ 4,
        (rnsHybridKeySwitch B 2 13 (mkKSK 2 s₁) ct₁).phase (castPoly s₂) =
          ct₁.phase (castPoly s₁) - (2 : ZMod B.Q) • castPoly q_err ∧
        ∀ i : Fin 4, |q_err.coeffs i| ≤ 4) ∧
      (∃ q_err : Negacyclic ℤ 4,
        (rnsHybridKeySwitch B 1 13 (mkKSK 1 s₁) ct₁).phase (castPoly s₂) =
          ct₁.phase (castPoly s₁) - castPoly q_err ∧
        ∀ i : Fin 4, |q_err.coeffs i| ≤ 4) ∧
      (∃ q_err : Negacyclic ℤ 4,
        (rnsHybridRelin B 2 13 (mkKSK 2 (s₂ ^ 2)) (tensorMul ct₁ ct₂)).phase (castPoly s₂) =
          (tensorMul ct₁ ct₂).phase (castPoly s₂) - (2 : ZMod B.Q) • castPoly q_err ∧
        ∀ i : Fin 4, |q_err.coeffs i| ≤ 4) := by
  intro B s₁ s₂ e ak mkKSK ct₁ ct₂
  have he : ∀ j i, |(e j).coeffs i| ≤ (1 : ℤ) := fun _ i => by fin_cases i <;> decide
  have hksk (t : ℕ) (s_in : Negacyclic ℤ 4) : IsRNSHybridKSK B t 13 s_in s₂ (mkKSK t s_in) e :=
    fun j => by
      simp only [mkKSK, Ciphertext.phase]
      ring
  have hbd4 : rnsHybridKSNoiseBound B 4 13 1 (∑ l : Fin 4, (s₂.coeffs l).natAbs) = 4 := by
    have hsum : (∑ j : Fin 2, B.q j / 2) = 8 := by decide
    have hsn : (∑ l : Fin 4, (s₂.coeffs l).natAbs) = 3 := by decide
    simp only [rnsHybridKSNoiseBound, hsum, hsn]
  have hlt : rnsHybridKSNoiseBound B 4 13 1 3 < rnsHybridKSNoiseBound B 4 1 1 3 :=
    (rnsHybridKSNoiseBound_lt_one_iff B 4 13 1 3 (by decide)).mpr (by
      rw [show (∑ j : Fin 2, B.q j / 2) = 8 by decide]
      omega)
  refine ⟨rnsDigitDecomp_recompose B ct₁.mask, hlt, ?_, ?_, ?_⟩
  · simpa only [hbd4, Nat.cast_ofNat] using phase_rnsHybridKeySwitch_noise_le B 2 13 (by decide)
      (by decide) (mkKSK 2 s₁) ct₁ s₁ s₂ e (hksk 2 s₁) he
  · simpa only [hbd4, Nat.cast_one, one_smul, Nat.cast_ofNat] using
      phase_rnsHybridKeySwitch_noise_le B 1 13 (by decide) (Nat.coprime_one_left 13)
        (mkKSK 1 s₁) ct₁ s₁ s₂ e (hksk 1 s₁) he
  · simpa only [hbd4, Nat.cast_ofNat] using phase_rnsHybridRelin_noise_le B 2 13 (by decide)
      (by decide) (mkKSK 2 (s₂ ^ 2)) (tensorMul ct₁ ct₂) s₂ e (hksk 2 (s₂ ^ 2)) he

-- Witness 2: Concrete `k = 2` Galois rotation `rnsHybridAutomorphKeySwitch` (`g = 5`, `d = 4`,
-- `B = [7, 11]`, `P = 13`, `t = 2`) with nontrivial `τ_5(s) ≠ s` and suppressed noise `≤ 4`.
private example :
    let B := basis7_11
    let hg : Odd 5 := by decide
    let s : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let e : Fin 2 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, -1, 1, 0]
    let ak : Fin 2 → Negacyclic (ZMod (B.Q * 13)) 4 :=
      ![Negacyclic.ofCoeffs ![3, 5, 7, 11], Negacyclic.ofCoeffs ![2, 4, 6, 8]]
    let autk : KeySwitchKey 4 (B.Q * 13) 2 := ⟨fun j =>
      ⟨ak j, ak j * castPoly s +
        ((13 * B.cofactorNat j : ℕ) : ZMod (B.Q * 13)) • castPoly (galoisAutomorph 5 hg s) +
        (2 : ZMod (B.Q * 13)) • castPoly (e j)⟩⟩
    let ct : Ciphertext 4 B.Q :=
      ⟨Negacyclic.ofCoeffs ![13, 29, 41, 53], Negacyclic.ofCoeffs ![7, 19, 31, 61]⟩
    galoisAutomorph 5 hg s ≠ s ∧
      ∃ q_err : Negacyclic ℤ 4,
        (rnsHybridAutomorphKeySwitch B 2 13 5 hg autk ct).phase (castPoly s) =
          galoisAutomorph 5 hg (ct.phase (castPoly s)) - (2 : ZMod B.Q) • castPoly q_err ∧
        ∀ i : Fin 4, |q_err.coeffs i| ≤ 4 := by
  intro B hg s e ak autk ct
  have hne : galoisAutomorph 5 hg s ≠ s := fun h => by
    have h1 := congrArg (fun p : Negacyclic ℤ 4 => p.coeffs 1) h
    have hv : (galoisAutomorph 5 hg s).coeffs 1 = 1 := by decide
    have hs1 : s.coeffs 1 = -1 := by decide
    omega
  have hbd4 : rnsHybridKSNoiseBound B 4 13 1 (∑ l : Fin 4, (s.coeffs l).natAbs) = 4 := by
    have hsum : (∑ j : Fin 2, B.q j / 2) = 8 := by decide
    have hsn : (∑ l : Fin 4, (s.coeffs l).natAbs) = 3 := by decide
    simp only [rnsHybridKSNoiseBound, hsum, hsn]
  refine ⟨hne, ?_⟩
  simpa only [hbd4, Nat.cast_ofNat] using phase_rnsHybridAutomorphKeySwitch_noise_le (B_ksk := 1)
    B 2 13 5 (by decide) (by decide) hg autk ct s e
    (fun j => by
      simp only [autk, Ciphertext.phase, Nat.cast_ofNat]
      ring)
    (fun _ i => by fin_cases i <;> decide)

-- Witness 3 (negative boundaries): (a) sharp `P = 2` suppression threshold via
-- `rnsHybridKSNoiseBound_lt_one_iff` (`sNorm = 30` gives `31 < 32`, while `sNorm = 31` fails strict
-- reduction `¬ (32 < 32)`); (b) when `¬ Nat.Coprime t P` (`t = 2, P = 2` on `B = [7, 11], d = 1`),
-- all other premises of `phase_rnsHybridKeySwitch_noise_le` hold yet no `q_err` satisfies both the
-- phase identity and `|q_err.coeffs 0| ≤ rnsHybridKSNoiseBound B 1 2 1 1 = 5`.
private example :
    let B := basis7_11
    let s₁ : Negacyclic ℤ 1 := 0
    let s₂ : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![1]
    let e : Fin 2 → Negacyclic ℤ 1 := ![0, Negacyclic.ofCoeffs ![1]]
    let ksk : KeySwitchKey 1 (B.Q * 2) 2 :=
      ⟨![⟨0, 0⟩, ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![3]⟩]⟩
    let ct : Ciphertext 1 B.Q := ⟨Negacyclic.ofCoeffs ![1], 0⟩
    rnsHybridKSNoiseBound B 4 2 1 30 < rnsHybridKSNoiseBound B 4 1 1 30 ∧
      ¬ (rnsHybridKSNoiseBound B 4 2 1 31 < rnsHybridKSNoiseBound B 4 1 1 31) ∧
      IsRNSHybridKSK B 2 2 s₁ s₂ ksk e ∧
      ¬ ∃ q_err : Negacyclic ℤ 1,
        (rnsHybridKeySwitch B 2 2 ksk ct).phase (castPoly s₂) =
          ct.phase (castPoly s₁) - (2 : ZMod B.Q) • castPoly q_err ∧
        |q_err.coeffs 0| ≤ (rnsHybridKSNoiseBound B 1 2 1 1 : ℕ) := by
  intro B s₁ s₂ e ksk ct
  have hsum8 : (∑ j : Fin 2, B.q j / 2) = 8 := by decide
  refine ⟨?_, ?_, ?_, fun ⟨q_err, hph, hbd⟩ => ?_⟩
  · rw [rnsHybridKSNoiseBound_lt_one_iff B 4 2 1 30 (by decide), hsum8]
    omega
  · rw [rnsHybridKSNoiseBound_lt_one_iff B 4 2 1 31 (by decide), hsum8]
    omega
  · intro j
    fin_cases j
    · simp [ksk, e, s₁, Ciphertext.phase]
    · ext r
      fin_cases r
      simp only [ksk, e, s₁, s₂, Ciphertext.phase, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul,
        Negacyclic.coeffs_mul, Pi.sub_apply, Pi.smul_apply, coeffs_mapPoly, Int.coe_castRingHom,
        smul_eq_mul, map_zero, smul_zero, zero_add]
      decide
  have h2inv : ((2 : ℕ) : ZMod 2)⁻¹ = 0 := by simpa only [ZMod.natCast_self] using ZMod.inv_zero 2
  have hi0 : B.invZMod 0 = 2 := by
    linear_combination 2 * B.cofactorNat_mul_invZMod 0 -
      B.invZMod 0 * (by decide : (B.cofactorNat 0 : ZMod (B.q 0)) * 2 = 1)
  have hi1 : B.invZMod 1 = 8 := by
    linear_combination 8 * B.cofactorNat_mul_invZMod 1 -
      B.invZMod 1 * (by decide : (B.cofactorNat 1 : ZMod (B.q 1)) * 8 = 1)
  have hval : (rnsHybridKeySwitch B 2 2 ksk ct).phase (castPoly s₂) =
      Negacyclic.ofCoeffs ![3] := by
    ext r
    fin_cases r
    simp only [rnsHybridKeySwitch, hybridKeySwitchWith, keySwitchWith, modDownPoly,
      bgvRNSModDownPolyInt, bgvRNSModDownInt, bgvRNSModDownDelta, rnsDigitDecomp,
      rnsCoeffCentered, rnsRingEquiv_apply, Fin.sum_univ_two, h2inv, hi0, hi1, ksk, ct, s₂,
      Ciphertext.phase, Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    decide
  have h0 := congrArg (fun p : Negacyclic (ZMod B.Q) 1 => p.coeffs 0) (hval.symm.trans hph)
  have hmod : ((2 * q_err.coeffs 0 + 3 : ℤ) : ZMod B.Q) = 0 := by
    simp only [Ciphertext.phase, map_zero, mul_zero, sub_zero, zero_sub, Negacyclic.coeffs_neg,
      Negacyclic.coeffs_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, castPoly, coeffs_mapPoly,
      Int.coe_castRingHom, Matrix.cons_val_zero, ct, s₁] at h0
    push_cast
    linear_combination h0
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ B.Q).mp hmod
  rw [show B.Q = 77 by decide] at hm
  simp only [rnsHybridKSNoiseBound, hsum8] at hbd
  obtain ⟨_, _⟩ := abs_le.mp hbd
  omega

end Cslib.Crypto.RLWE
