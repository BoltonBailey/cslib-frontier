/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Falcon.Concrete
public import CslibFrontier.Crypto.Quantum.QROM.GamePlaying
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Crypto.Quantum.QROM.O2H
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Falcon NTRU Trapdoor Algebra and Algebraic QROM Forgery-to-`ℓ₂`-SIS Bridge Steps

This module records **concrete finite, uncertified algebraic bridge steps** extending
`CslibFrontier.Crypto.Computational.Falcon.Verification` and
`CslibFrontier.Crypto.Computational.Falcon.Concrete` with three components, after [Falcon2020],
[GentryPeikertVaikuntanathan2008], [DFMS2019], and [AHU2019]:

1. **NTRU Trapdoor Algebra & Preimage Verification (`NTRUTrapdoor`, `trapdoorPreimage`,
   `verify_trapdoorPreimage`, `ntru_babai_exact_identity`)**:
   Formalizes the integer negacyclic ring reduction homomorphism `reduceHom P : Negacyclic ℤ P.n →+*
   Polynomial P`, NTRU trapdoor bases `(f, g, F, G)` satisfying the NTRU determinant equation
   `f * G - g * F = q` with public key `h = g * f⁻¹ mod q`, membership of all NTRU lattice vectors
   in `ker(falconVerificationMatrix P h)`, deterministic verification acceptance of any short
   shifted trapdoor preimage `(cInt - (z₁ * g + z₂ * G), z₁ * f + z₂ * F)`, and the exact Babai
   coordinate identity.
2. **Algebraic QROM Forgery-to-`ℓ₂`-SIS Bridge Steps (`falcon_qrom_forgery_to_ell2SIS_le`,
   `falcon_salted_qrom_forgery_to_ell2SIS_le`)**:
   Connects `O2H.o2h_salted_embedded_hiding` (zero `√τ` loss across `τ` distinct hidden-salt
   targets), `MeasureReprogram.dfms19_measure_and_reprogram` (`(2q + 1)²` loss), and
   `Falcon.Concrete.isEll2Solution_falconVerificationMatrix_of_verify_collision` (norm bound
   `2 * √P.squaredNormBound`) in canonical `Game.advantage` (`ℝ≥0`) spelling via
   `QROM.GamePlaying.fixedOracleGame`.
3. **Checked Parameter-Failure Witnesses (`advantage_falconForge_trivialNorm_eq_one`,
   `advantage_falconForge_qShift_zeroTarget_eq_one`)**:
   Concrete `0`-query quantum forgers achieving `Game.advantage = 1` whenever
   `P.n * (P.q / 2) ^ 2 ≤ P.squaredNormBound` (all-zero forgery on any target) or
   `P.q ^ 2 ≤ P.squaredNormBound` with `0 < P.n` (nonzero `q • e₀` forgery on zero target).

## Scope and model notes

* **Intermediate uncertified bridge step**: This file is not a full certified Falcon EUF-CMA
  endpoint (tracking `#5293`, `#4987`, `#5280`, `#5281`, `#5290`). Part 1 formalizes the exact
  NTRU lattice algebra and deterministic verification acceptance of short trapdoor preimages; it
  does not formalize FFT/LDL* tree sampling or discrete Gaussian rejection bounds.
* **Hidden-salt `τ`-target QROM forgery model**: Part 2 models a query-bounded sequential unitary
  QROM forger (`QuantumOracleAlg`) against a uniform random oracle `H : ι → Polynomial P` (or
  salted `H : Salt × Msg → Polynomial P`). In `falconSaltedQromForgeGame` and
  `falcon_salted_qrom_forgery_to_ell2SIS_le`, the adversary receives ONLY the `τ` hash outputs
  `y_j = H(salts j, msgs j)` while `salts` remains hidden from `A` (as required by
  `o2h_salted_embedded_hiding`), and must output a fresh forgery `(r*, m*) ∉ {(salts j, msgs j)}`
  passing `Falcon.verify P h (H (r*, m*)) s₂* = true`. In particular, `falconSaltedQromForgeGame`
  is a **hidden-salt `τ`-target QROM forgery game** and does **not** model public-salt Falcon
  signing queries `(salts j, s₂_j)`.
* **Algebraic DFMS19 extraction game**: `falconMrSisGame` and `falconSaltedMrSisGame` are
  algebraic DFMS19 branch-average (`MeasureReprogram.mrSimProb`) extraction games at a fixed public
  key `h` (not a packaged `SISParams.Solver`), parameterized by planted short preimages whose
  syndrome distribution is within total-variation distance `ε_syn` of uniform and whose conditional
  preimage-collision probability is at most `p_coll`. No asymptotic running-time or quantum-circuit
  certificate is claimed.

## Main definitions

* `Cslib.Crypto.Falcon.reduceHom`: ring homomorphism `Negacyclic ℤ P.n →+* Polynomial P`.
* `Cslib.Crypto.Falcon.NTRUTrapdoor`, `NTRUTrapdoor.publicKey`, `NTRUTrapdoor.latticeVec`,
  `NTRUTrapdoor.trapdoorPreimage`: NTRU trapdoor basis and shifted preimages.
* `Cslib.Crypto.Falcon.falconQromForgeGame`, `Cslib.Crypto.Falcon.falconMrSisGame`,
  `Cslib.Crypto.Falcon.falconSaltedQromForgeGame`, `Cslib.Crypto.Falcon.falconSaltedMrSisGame`:
  canonical Boolean `Game`s for QROM forgery and algebraic DFMS19 `ℓ₂`-SIS extraction.

## Main results

* `Cslib.Crypto.Falcon.NTRUTrapdoor.falconVerificationMatrix_mulVec_latticeVec`,
  `Cslib.Crypto.Falcon.NTRUTrapdoor.signingRelation_trapdoorPreimage`,
  `Cslib.Crypto.Falcon.NTRUTrapdoor.verify_trapdoorPreimage`,
  `Cslib.Crypto.Falcon.NTRUTrapdoor.ntru_babai_exact_identity`: NTRU trapdoor lattice and signing
  correctness theorems.
* `Cslib.Crypto.Falcon.falcon_qrom_forgery_to_ell2SIS_le`,
  `Cslib.Crypto.Falcon.falcon_salted_qrom_forgery_to_ell2SIS_le`: canonical `Game.advantage`
  algebraic QROM forgery-to-`ℓ₂`-SIS bridge steps.
* `Cslib.Crypto.Falcon.advantage_falconForge_trivialNorm_eq_one`,
  `Cslib.Crypto.Falcon.advantage_falconForge_qShift_zeroTarget_eq_one`: checked failure witnesses.

## References

* After [P.-A. Fouque et al., *FALCON: Fast-Fourier Lattice-Based Compact Signatures over
  NTRU*][Falcon2020], §§2.3, 3.8, 3.10.
* After [C. Gentry, C. Peikert, V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008], STOC 2008.
* After [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Security of the Fiat–Shamir Transformation in
  the Quantum Random-Oracle Model*][DFMS2019], CRYPTO 2019.
* After [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019.
-/

public section

namespace Cslib.Crypto.Falcon

open Finset Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.QROM Cslib.Probability
open scoped BigOperators ENNReal NNReal Matrix

/-! ### Section 1: NTRU Trapdoor Algebra & Short Preimage Verification -/

section NTRUTrapdoorAlgebra

/-- Coefficientwise reduction modulo `P.q` as a ring homomorphism
`Negacyclic ℤ P.n →+* Polynomial P`. -/
@[expose] def reduceHom (P : VerificationParams) : Negacyclic ℤ P.n →+* Polynomial P where
  toFun a := reduce P a.coeffs
  map_one' := by
    ext i
    simp [reduce, Negacyclic.coeffs_one]
  map_mul' a b := by
    ext i
    have hmul := congrFun (map_negacyclicMul (Int.castRingHom (ZMod P.q)) a.coeffs b.coeffs) i
    simpa [reduce, Negacyclic.coeffs_mul, Function.comp_def] using hmul
  map_zero' := by
    ext i
    simp [reduce]
  map_add' a b := by
    ext i
    simp [reduce]

/-- Evaluation of `reduceHom P` on a negacyclic integer polynomial agrees with `reduce P`. -/
@[simp] theorem reduceHom_apply (P : VerificationParams) (a : Negacyclic ℤ P.n) :
    reduceHom P a = reduce P a.coeffs :=
  rfl

/-- Evaluation of `reduceHom P` on `Negacyclic.ofCoeffs s` reduces directly to `reduce P s`. -/
@[simp] theorem reduceHom_ofCoeffs (P : VerificationParams) (s : IntegerPolynomial P) :
    reduceHom P (Negacyclic.ofCoeffs s) = reduce P s :=
  rfl

/-- Reduction modulo `P.q` sends the constant polynomial `P.q` to `0`. -/
theorem reduceHom_natCast_q (P : VerificationParams) :
    reduceHom P (P.q : Negacyclic ℤ P.n) = 0 := by
  rw [map_natCast]
  ext i
  rw [Negacyclic.coeffs_natCast]
  simp

/-- An NTRU trapdoor basis `(f, g, F, G)` over `ℤ[x]/(x^n + 1)` satisfying the NTRU determinant
equation `f * G - g * F = q` with `f` invertible modulo `q` (`reduceHom P f * fInv = 1`). -/
structure NTRUTrapdoor (P : VerificationParams) where
  /-- Short secret denominator polynomial `f`. -/
  f : Negacyclic ℤ P.n
  /-- Short secret numerator polynomial `g`. -/
  g : Negacyclic ℤ P.n
  /-- Completing NTRU basis polynomial `F`. -/
  F : Negacyclic ℤ P.n
  /-- Completing NTRU basis polynomial `G`. -/
  G : Negacyclic ℤ P.n
  /-- Modular inverse `f⁻¹ ∈ ℤ_q[x]/(x^n + 1)` of `f`. -/
  fInv : Polynomial P
  /-- Invertibility witness `f · f⁻¹ = 1 mod q`. -/
  f_mul_fInv : reduceHom P f * fInv = 1
  /-- NTRU equation `f · G - g · F = q` in `ℤ[x]/(x^n + 1)`. -/
  ntru_eq : f * G - g * F = (P.q : Negacyclic ℤ P.n)

namespace NTRUTrapdoor

variable {P : VerificationParams} (T : NTRUTrapdoor P)

/-- Public key `h = g · f⁻¹ mod (x^n + 1, q)` associated with an `NTRUTrapdoor`. -/
@[expose] def publicKey : Polynomial P :=
  reduceHom P T.g * T.fInv

/-- Fundamental public-key identity `f · h = g mod (x^n + 1, q)`. -/
theorem reduce_f_mul_publicKey : reduceHom P T.f * T.publicKey = reduceHom P T.g := by
  rw [publicKey, ← mul_assoc, mul_comm (reduceHom P T.f), mul_assoc, T.f_mul_fInv, mul_one]

/-- Second basis identity `F · h = G mod (x^n + 1, q)` derived from `f · G - g · F = q`. -/
theorem reduce_F_mul_publicKey : reduceHom P T.F * T.publicKey = reduceHom P T.G := by
  have hmod : reduceHom P T.f * reduceHom P T.G = reduceHom P T.g * reduceHom P T.F := by
    have h0 := congrArg (reduceHom P) T.ntru_eq
    rw [map_sub, map_mul, map_mul, reduceHom_natCast_q] at h0
    exact sub_eq_zero.mp h0
  calc reduceHom P T.F * T.publicKey
      = (reduceHom P T.g * reduceHom P T.F) * T.fInv := by rw [publicKey]; ring
    _ = (reduceHom P T.f * reduceHom P T.G) * T.fInv := by rw [← hmod]
    _ = reduceHom P T.G * (reduceHom P T.f * T.fInv) := by ring
    _ = reduceHom P T.G := by rw [T.f_mul_fInv, mul_one]

/-- First NTRU basis row `(g, -f)` satisfies `SigningRelation P T.publicKey 0`. -/
theorem signingRelation_basis_first :
    SigningRelation P T.publicKey 0 T.g.coeffs (-T.f.coeffs) := by
  change reduceHom P T.g + reduceHom P (-T.f) * T.publicKey = 0
  rw [map_neg, neg_mul, T.reduce_f_mul_publicKey, add_neg_cancel]

/-- Second NTRU basis row `(G, -F)` satisfies `SigningRelation P T.publicKey 0`. -/
theorem signingRelation_basis_second :
    SigningRelation P T.publicKey 0 T.G.coeffs (-T.F.coeffs) := by
  change reduceHom P T.G + reduceHom P (-T.F) * T.publicKey = 0
  rw [map_neg, neg_mul, T.reduce_F_mul_publicKey, add_neg_cancel]

/-- General NTRU lattice vector `z₁ · (g, -f) + z₂ · (G, -F)` generated by integer polynomials
`(z₁, z₂)`. -/
@[expose] def latticeVec (z₁ z₂ : Negacyclic ℤ P.n) :
    IntegerPolynomial P × IntegerPolynomial P :=
  ((z₁ * T.g + z₂ * T.G).coeffs, (-(z₁ * T.f + z₂ * T.F)).coeffs)

/-- Every NTRU lattice vector `T.latticeVec z₁ z₂` satisfies the homogeneous Falcon signing
relation `u + v · h = 0 mod q`. -/
theorem signingRelation_latticeVec (z₁ z₂ : Negacyclic ℤ P.n) :
    SigningRelation P T.publicKey 0 (T.latticeVec z₁ z₂).1 (T.latticeVec z₁ z₂).2 := by
  change reduceHom P (z₁ * T.g + z₂ * T.G) +
      reduceHom P (-(z₁ * T.f + z₂ * T.F)) * T.publicKey = 0
  rw [map_neg, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
  calc reduceHom P z₁ * reduceHom P T.g + reduceHom P z₂ * reduceHom P T.G +
        -(reduceHom P z₁ * reduceHom P T.f + reduceHom P z₂ * reduceHom P T.F) * T.publicKey
      = reduceHom P z₁ * (reduceHom P T.g - reduceHom P T.f * T.publicKey) +
        reduceHom P z₂ * (reduceHom P T.G - reduceHom P T.F * T.publicKey) := by ring
    _ = 0 := by
          rw [T.reduce_f_mul_publicKey, T.reduce_F_mul_publicKey, sub_self, sub_self]
          ring

/-- Every NTRU lattice vector lies in the kernel of `falconVerificationMatrix P T.publicKey`. -/
theorem falconVerificationMatrix_mulVec_latticeVec (z₁ z₂ : Negacyclic ℤ P.n) :
    falconVerificationMatrix P T.publicKey *ᵥ
      (Int.cast ∘ falconPairVec P (T.latticeVec z₁ z₂).1 (T.latticeVec z₁ z₂).2) = 0 := by
  rw [falconVerificationMatrix_mulVec_falconPairVec, T.signingRelation_latticeVec z₁ z₂]
  rfl

/-- Shifted NTRU trapdoor preimage `(s₁, s₂) = (cInt, 0) - (z₁, z₂) · [[g, -f], [G, -F]]`
for an integer lift `cInt` of target `c` and integer rounding coordinates `(z₁, z₂)`. -/
@[expose] def trapdoorPreimage (cInt z₁ z₂ : Negacyclic ℤ P.n) :
    IntegerPolynomial P × IntegerPolynomial P :=
  ((cInt - (z₁ * T.g + z₂ * T.G)).coeffs, (z₁ * T.f + z₂ * T.F).coeffs)

/-- **NTRU Trapdoor Signing Relation Theorem**: for any target `c : Polynomial P`, any integer lift
`cInt` with `reduceHom P cInt = c`, and any integer coordinates `z₁, z₂ : Negacyclic ℤ P.n`, the
trapdoor preimage `T.trapdoorPreimage cInt z₁ z₂` satisfies `SigningRelation P T.publicKey c`. -/
theorem signingRelation_trapdoorPreimage {c : Polynomial P} {cInt : Negacyclic ℤ P.n}
    (hc : reduceHom P cInt = c) (z₁ z₂ : Negacyclic ℤ P.n) :
    SigningRelation P T.publicKey c
      (T.trapdoorPreimage cInt z₁ z₂).1 (T.trapdoorPreimage cInt z₁ z₂).2 := by
  change reduceHom P (cInt - (z₁ * T.g + z₂ * T.G)) +
      reduceHom P (z₁ * T.f + z₂ * T.F) * T.publicKey = c
  rw [map_sub, hc, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
  calc c - (reduceHom P z₁ * reduceHom P T.g + reduceHom P z₂ * reduceHom P T.G) +
        (reduceHom P z₁ * reduceHom P T.f + reduceHom P z₂ * reduceHom P T.F) * T.publicKey
      = c + reduceHom P z₁ * (reduceHom P T.f * T.publicKey - reduceHom P T.g) +
        reduceHom P z₂ * (reduceHom P T.F * T.publicKey - reduceHom P T.G) := by ring
    _ = c := by
          rw [T.reduce_f_mul_publicKey, T.reduce_F_mul_publicKey, sub_self, sub_self]
          ring

/-- **NTRU Trapdoor Signing Verification Theorem**: any trapdoor preimage `(s₁, s₂)` generated from
the NTRU basis `(f, g, F, G)` whose squared Euclidean norm is at most `P.squaredNormBound` passes
Falcon Algorithm 16 verification `Falcon.verify P T.publicKey c s₂ = true`. -/
theorem verify_trapdoorPreimage {c : Polynomial P} {cInt : Negacyclic ℤ P.n}
    (hc : reduceHom P cInt = c) (z₁ z₂ : Negacyclic ℤ P.n)
    (hnorm : pairSquaredNorm P (T.trapdoorPreimage cInt z₁ z₂).1
      (T.trapdoorPreimage cInt z₁ z₂).2 ≤ P.squaredNormBound) :
    verify P T.publicKey c (T.trapdoorPreimage cInt z₁ z₂).2 = true :=
  verify_of_signingRelation_of_bound (T.signingRelation_trapdoorPreimage hc z₁ z₂) hnorm

/-- **Exact Babai / GPV Target-Coordinate Identity**: multiplying `(cInt, 0)` on the right by the
adjugate of the NTRU basis `[[g, -f], [G, -F]]` gives integer coordinates `(-cInt * F, cInt * f)`
satisfying `(-cInt * F) · (g, -f) + (cInt * f) · (G, -F) = (q · cInt, 0)`. -/
theorem ntru_babai_exact_identity (cInt : Negacyclic ℤ P.n) :
    (-cInt * T.F) * T.g + (cInt * T.f) * T.G = (P.q : Negacyclic ℤ P.n) * cInt ∧
      (-cInt * T.F) * (-T.f) + (cInt * T.f) * (-T.F) = 0 := by
  constructor
  · calc (-cInt * T.F) * T.g + (cInt * T.f) * T.G
        = (T.f * T.G - T.g * T.F) * cInt := by ring
      _ = (P.q : Negacyclic ℤ P.n) * cInt := by rw [T.ntru_eq]
  · ring

end NTRUTrapdoor

/-- Inline check of a concrete `NTRUTrapdoor` (`n = 2, q = 17`): public key `4 + 7x mod 17`,
preimage verification, lattice kernel membership, and exact Babai coordinate identity. -/
private example :
    let P : VerificationParams :=
      { n := 2, q := 17, squaredNormBound := 20, q_pos := by decide }
    let T : NTRUTrapdoor P :=
      { f := Negacyclic.ofCoeffs ![2, 1]
        g := Negacyclic.ofCoeffs ![1, 1]
        F := Negacyclic.ofCoeffs ![-1, 1]
        G := Negacyclic.ofCoeffs ![6, -3]
        fInv := Negacyclic.ofCoeffs ![14, 10]
        f_mul_fInv := by ext i; fin_cases i <;> decide
        ntru_eq := by ext i; rw [Negacyclic.coeffs_natCast]; fin_cases i <;> decide }
    let cInt : Negacyclic ℤ P.n := Negacyclic.ofCoeffs ![3, 1]
    let pre := T.trapdoorPreimage cInt 1 0
    T.publicKey = Negacyclic.ofCoeffs ![4, 7] ∧
      pairSquaredNorm P pre.1 pre.2 = 9 ∧
      verify P T.publicKey (reduceHom P cInt) pre.2 = true ∧
      falconVerificationMatrix P T.publicKey *ᵥ
        (Int.cast ∘ falconPairVec P
          (T.latticeVec 1 (-1)).1 (T.latticeVec 1 (-1)).2) = 0 ∧
      ((-cInt * T.F) * T.g + (cInt * T.f) * T.G =
          (P.q : Negacyclic ℤ P.n) * cInt) := by
  intro P T cInt pre
  exact ⟨by ext i; fin_cases i <;> decide, by decide,
    T.verify_trapdoorPreimage rfl 1 0 (by decide),
    T.falconVerificationMatrix_mulVec_latticeVec 1 (-1),
    (T.ntru_babai_exact_identity cInt).1⟩

end NTRUTrapdoorAlgebra

/-! ### Section 2: Salted Hash-and-Sign QROM Forgery-to-`ℓ₂`-SIS Bridge -/

section QROMBridge

/-- Acceptance set of a Falcon QROM forger against oracle `H : ι → Polynomial P`. -/
@[expose] def falconForgeAcc {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (P : VerificationParams) (h : Polynomial P)
    (outX : ι × V × W → ι) (outZ : ι × V × W → IntegerPolynomial P)
    (H : ι → Polynomial P) : Finset (ι × V × W) :=
  univ.filter fun p => verify P h (H (outX p)) (outZ p) = true

/-- Canonical Boolean QROM Falcon forgery `Game` (`PMF Bool`) for a fixed public key `h` and
subnormalized `QuantumOracleAlg A` (`‖A.init‖ ≤ 1`) over a uniform random oracle
`H : ι → Polynomial P`. -/
@[expose] noncomputable def falconQromForgeGame {ι V W : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    (P : VerificationParams) (h : Polynomial P)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → IntegerPolynomial P) : Game :=
  (Cslib.Probability.PMF.uniformOfFintype (ι → Polynomial P)).bind fun H =>
    fixedOracleGame step A hinit H (falconForgeAcc P h outX outZ H)

/-- Syndrome `s₁ + s₂ · h mod q` of an integer polynomial pair `(s₁, s₂)`. -/
@[expose] def falconSyndrome (P : VerificationParams) (h : Polynomial P)
    (s : IntegerPolynomial P × IntegerPolynomial P) : Polynomial P :=
  reduce P s.1 + reduce P s.2 * h

/-- Pointwise DFMS19 `ℓ₂`-SIS extraction probability on `(H, s₁, s₂)`: sums `mrSimProb` over all
challenge points `x₀ : ι` for outputs `z` producing a verified `SIS.IsEll2Solution` of
`falconVerificationMatrix P h` at norm bound `2 * √P.squaredNormBound`. -/
@[expose] noncomputable def falconMrSisProbAt {ι V W : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    (P : VerificationParams) (h : Polynomial P)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι)
    (outZ : ι × V × W → IntegerPolynomial P)
    (H : ι → Polynomial P) (s : IntegerPolynomial P × IntegerPolynomial P) : ℝ :=
  open Classical in
  let c := falconSyndrome P h s
  ∑ x₀ : ι, mrSimProb step A outX outZ
    (fun _ c' z => decide (SIS.IsEll2Solution (falconVerificationMatrix P h)
      (2 * Real.sqrt P.squaredNormBound)
      (falconPairVec P (reconstructFirst P h c' z - reconstructFirst P h c' s.2) (z - s.2))))
    H c x₀

/-- `falconMrSisProbAt` always lies in `[0, 1]` for subnormalized initial states `‖A.init‖ ≤ 1`. -/
theorem falconMrSisProbAt_mem_unitInterval {ι V W : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    (P : VerificationParams) (h : Polynomial P)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → IntegerPolynomial P)
    (H : ι → Polynomial P) (s : IntegerPolynomial P × IntegerPolynomial P) :
    0 ≤ falconMrSisProbAt P h step A outX outZ H s ∧
      falconMrSisProbAt P h step A outX outZ H s ≤ 1 :=
  ⟨sum_nonneg fun _ _ => mrSimProb_nonneg ..,
   (sum_mrSimProb_le_norm_sq step A outX outZ _ H _).trans
     (by nlinarith [norm_nonneg A.init, hinit])⟩

/-- Canonical Boolean algebraic DFMS19 branch-average (`mrSimProb`) `ℓ₂`-SIS extraction `Game`
(`PMF Bool`) at a fixed public key `h` (not a packaged `SISParams.Solver`): samples a uniform
oracle `H : ι → Polynomial P` and a planted preimage `u ← preimageLaw` and succeeds with
probability `falconMrSisProbAt P h step A outX outZ H (toPair u)`. -/
@[expose] noncomputable def falconMrSisGame {ι V W Pre : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    (P : VerificationParams) (h : Polynomial P)
    (preimageLaw : PMF Pre) (toPair : Pre → IntegerPolynomial P × IntegerPolynomial P)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → IntegerPolynomial P) : Game :=
  (Cslib.Probability.PMF.uniformOfFintype (ι → Polynomial P)).bind fun H =>
    preimageLaw.bind fun u =>
      Cslib.Probability.PMF.coin
        ⟨falconMrSisProbAt P h step A outX outZ H (toPair u),
         (falconMrSisProbAt_mem_unitInterval P h step A hinit outX outZ H (toPair u)).1,
         (falconMrSisProbAt_mem_unitInterval P h step A hinit outX outZ H (toPair u)).2⟩

private theorem falcon_preimage_branch_coll_le {ι V W Pre : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [Fintype Pre] [DecidableEq ι]
    (P : VerificationParams) (h : Polynomial P)
    (preimageLaw : PMF Pre) (toPair : Pre → IntegerPolynomial P × IntegerPolynomial P)
    (outX : ι × V × W → ι) (outZ : ι × V × W → IntegerPolynomial P)
    (ψ : Polynomial P → ValueState ι V W) (x₀ : ι) {p_coll : ℝ}
    (hcoll : ∀ (c : Polynomial P) (z : IntegerPolynomial P),
      (∑ u : Pre, if falconSyndrome P h (toPair u) = c ∧ (toPair u).2 = z
        then (preimageLaw u).toReal else 0) ≤
        p_coll * ((preimageLaw.map (falconSyndrome P h ∘ toPair)) c).toReal) :
    ∑ u : Pre, (preimageLaw u).toReal *
        measureProb (ψ (falconSyndrome P h (toPair u)))
          (mrAcc outX outZ (fun _ _ z => decide (z = (toPair u).2)) x₀
            (falconSyndrome P h (toPair u))) ≤
      p_coll * ∑ c : Polynomial P,
        ((preimageLaw.map (falconSyndrome P h ∘ toPair)) c).toReal *
          measureProb (ψ c) (univ.filter fun p => outX p = x₀) := by
  have hlhs :
      (∑ u : Pre, (preimageLaw u).toReal *
          measureProb (ψ (falconSyndrome P h (toPair u)))
            (mrAcc outX outZ (fun _ _ z => decide (z = (toPair u).2)) x₀
              (falconSyndrome P h (toPair u)))) =
        ∑ c : Polynomial P, ∑ p ∈ univ.filter (fun p => outX p = x₀),
          ‖(ψ c).ofLp p‖ ^ 2 *
            (∑ u : Pre, if falconSyndrome P h (toPair u) = c ∧ (toPair u).2 = outZ p
              then (preimageLaw u).toReal else 0) := by
    have h1 (u : Pre) :
        measureProb (ψ (falconSyndrome P h (toPair u)))
            (mrAcc outX outZ (fun _ _ z => decide (z = (toPair u).2)) x₀
              (falconSyndrome P h (toPair u))) =
          ∑ p ∈ univ.filter (fun p => outX p = x₀),
            if (toPair u).2 = outZ p then ‖(ψ (falconSyndrome P h (toPair u))).ofLp p‖ ^ 2
            else 0 := by
      rw [measureProb, ← sum_filter]
      congr 1; ext p; simp [mrAcc, eq_comm]
    calc _ = ∑ u : Pre, ∑ c : Polynomial P, ∑ p ∈ univ.filter (fun p => outX p = x₀),
              if falconSyndrome P h (toPair u) = c ∧ (toPair u).2 = outZ p
              then (preimageLaw u).toReal * ‖(ψ c).ofLp p‖ ^ 2 else 0 :=
            sum_congr rfl fun u _ => by
              rw [h1, mul_sum, sum_eq_single (falconSyndrome P h (toPair u))]
              · exact sum_congr rfl fun p _ => by simp only [true_and]; split_ifs <;> simp
              · intro c _ hc; exact sum_eq_zero fun _ _ => by simp [hc.symm]
              · intro hmem; exact absurd (mem_univ _) hmem
      _ = ∑ c : Polynomial P, ∑ p ∈ univ.filter (fun p => outX p = x₀),
            ∑ u : Pre, if falconSyndrome P h (toPair u) = c ∧ (toPair u).2 = outZ p
              then (preimageLaw u).toReal * ‖(ψ c).ofLp p‖ ^ 2 else 0 := by
            rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [hlhs]
  calc _ ≤ ∑ c : Polynomial P, ∑ p ∈ univ.filter (fun p => outX p = x₀),
            ‖(ψ c).ofLp p‖ ^ 2 *
              (p_coll * ((preimageLaw.map (falconSyndrome P h ∘ toPair)) c).toReal) :=
        sum_le_sum fun c _ => sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (hcoll c (outZ p)) (sq_nonneg _)
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [measureProb, mul_sum, mul_sum]
        exact sum_congr rfl fun _ _ => by ring

private theorem sum_mul_mrSimProb {ι V W α Z β : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [Fintype β] [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (H : ι → α) (x₀ : ι) (w : β → ℝ) (pred : β → ι → α → Z → Bool) (Θ : β → α) :
    (∑ b : β, w b * mrSimProb step A outX outZ (pred b) H (Θ b) x₀) =
      ((2 * A.queries + 1 : ℕ) : ℝ)⁻¹ *
        ((∑ b : β, w b * measureProb (A.run step H) (mrAcc outX outZ (pred b) x₀ (Θ b))) +
         (∑ t ∈ range A.queries, ∑ b : β,
            w b * measureProb (mrBranchBefore step A H x₀ (Θ b) t)
              (mrAcc outX outZ (pred b) x₀ (Θ b))) +
         (∑ t ∈ range A.queries, ∑ b : β,
            w b * measureProb (mrBranchAfter step A H x₀ (Θ b) t)
              (mrAcc outX outZ (pred b) x₀ (Θ b)))) := by
  calc _ = ∑ b : β, ((2 * A.queries + 1 : ℕ) : ℝ)⁻¹ *
            (w b * measureProb (A.run step H) (mrAcc outX outZ (pred b) x₀ (Θ b)) +
             (∑ t ∈ range A.queries,
                w b * measureProb (mrBranchBefore step A H x₀ (Θ b) t)
                  (mrAcc outX outZ (pred b) x₀ (Θ b))) +
             (∑ t ∈ range A.queries,
                w b * measureProb (mrBranchAfter step A H x₀ (Θ b) t)
                  (mrAcc outX outZ (pred b) x₀ (Θ b)))) :=
          sum_congr rfl fun b _ => by
            unfold mrSimProb
            simp_rw [mul_left_comm (w b), mul_add, mul_sum]
    _ = _ := by
          rw [← mul_sum, sum_add_distrib, sum_add_distrib]
          congr 1
          congr 1 <;> rw [sum_comm]

private theorem falcon_preimage_collision_at_le {ι V W Pre : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [Fintype Pre] [DecidableEq ι]
    (P : VerificationParams) (h : Polynomial P)
    (preimageLaw : PMF Pre) (toPair : Pre → IntegerPolynomial P × IntegerPolynomial P)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → IntegerPolynomial P)
    (H : ι → Polynomial P) {p_coll : ℝ}
    (hcoll : ∀ (c : Polynomial P) (z : IntegerPolynomial P),
      (∑ u : Pre, if falconSyndrome P h (toPair u) = c ∧ (toPair u).2 = z
        then (preimageLaw u).toReal else 0) ≤
        p_coll * ((preimageLaw.map (falconSyndrome P h ∘ toPair)) c).toReal)
    (x₀ : ι) :
    ∑ u : Pre, (preimageLaw u).toReal *
        mrSimProb step A outX outZ (fun _ _ z => decide (z = (toPair u).2)) H
          (falconSyndrome P h (toPair u)) x₀ ≤
      p_coll * ∑ c : Polynomial P,
        ((preimageLaw.map (falconSyndrome P h ∘ toPair)) c).toReal *
          mrSimProb step A outX outZ (fun _ _ _ => true) H c x₀ := by
  let syn := preimageLaw.map (falconSyndrome P h ∘ toPair)
  let go := falcon_preimage_branch_coll_le P h preimageLaw toPair outX outZ
  rw [sum_mul_mrSimProb step A outX outZ H x₀ (fun u => (preimageLaw u).toReal) _ _,
    sum_mul_mrSimProb step A outX outZ H x₀ (fun c => (syn c).toReal) _ _, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · simpa only [mrAcc, and_true] using go (fun _ => A.run step H) x₀ hcoll
  · rw [mul_sum]
    exact sum_le_sum fun t _ => by
      simpa only [mrAcc, and_true] using go (fun c => mrBranchBefore step A H x₀ c t) x₀ hcoll
  · rw [mul_sum]
    exact sum_le_sum fun t _ => by
      simpa only [mrAcc, and_true] using go (fun c => mrBranchAfter step A H x₀ c t) x₀ hcoll

private theorem falcon_preimage_collision_sum_le {ι V W Pre : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [Fintype Pre] [DecidableEq ι]
    (P : VerificationParams) (h : Polynomial P)
    (preimageLaw : PMF Pre) (toPair : Pre → IntegerPolynomial P × IntegerPolynomial P)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → IntegerPolynomial P)
    (H : ι → Polynomial P) {p_coll : ℝ}
    (hcoll : ∀ (c : Polynomial P) (z : IntegerPolynomial P),
      (∑ u : Pre, if falconSyndrome P h (toPair u) = c ∧ (toPair u).2 = z
        then (preimageLaw u).toReal else 0) ≤
        p_coll * ((preimageLaw.map (falconSyndrome P h ∘ toPair)) c).toReal) :
    ∑ u : Pre, (preimageLaw u).toReal *
        ∑ x₀ : ι, mrSimProb step A outX outZ
          (fun _ _ z => decide (z = (toPair u).2)) H (falconSyndrome P h (toPair u)) x₀ ≤
      p_coll := by
  let syn := preimageLaw.map (falconSyndrome P h ∘ toPair)
  have hp0 : 0 ≤ p_coll := by
    have hsum := sum_le_sum fun c (_ : c ∈ (univ : Finset (Polynomial P))) => hcoll c 0
    rw [← mul_sum, Cslib.Probability.PMF.sum_toReal, mul_one] at hsum
    exact (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity).trans hsum
  simp_rw [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun x₀ _ =>
    falcon_preimage_collision_at_le P h preimageLaw toPair step A outX outZ H hcoll x₀).trans ?_
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (Cslib.Probability.PMF.sum_mul_le syn _ 1 fun c =>
    (sum_mrSimProb_le_norm_sq step A outX outZ _ H c).trans
      (by nlinarith [norm_nonneg A.init, hinit])) hp0).trans_eq (mul_one _)

private theorem mrSimProb_le_add_of_imp {ι V W α Z : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [DecidableEq ι] (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (p p₁ p₂ : ι → α → Z → Bool) (H : ι → α) (Θ : α) (x₀ : ι)
    (himp : ∀ z, p x₀ Θ z = true → p₁ x₀ Θ z = true ∨ p₂ x₀ Θ z = true) :
    mrSimProb step A outX outZ p H Θ x₀ ≤
      mrSimProb step A outX outZ p₁ H Θ x₀ + mrSimProb step A outX outZ p₂ H Θ x₀ := by
  classical
  have hsub (ψ : ValueState ι V W) :
      measureProb ψ (mrAcc outX outZ p x₀ Θ) ≤
        measureProb ψ (mrAcc outX outZ p₁ x₀ Θ) + measureProb ψ (mrAcc outX outZ p₂ x₀ Θ) :=
    (measureProb_mono ψ (S := mrAcc outX outZ p x₀ Θ)
      (T := mrAcc outX outZ p₁ x₀ Θ ∪ mrAcc outX outZ p₂ x₀ Θ) fun y hy => by
        simp only [mrAcc, mem_filter, mem_univ, true_and, mem_union] at hy ⊢
        exact (himp (outZ y) hy.2).imp (⟨hy.1, ·⟩) (⟨hy.1, ·⟩)).trans
      (Finset.sum_union_le_of_nonneg fun _ _ => sq_nonneg _)
  unfold mrSimProb
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 := sum_le_sum fun t (_ : t ∈ range A.queries) => hsub (mrBranchBefore step A H x₀ Θ t)
  have h3 := sum_le_sum fun t (_ : t ∈ range A.queries) => hsub (mrBranchAfter step A H x₀ Θ t)
  rw [sum_add_distrib] at h2 h3
  linarith [hsub (A.run step H)]

private theorem falcon_mr_verify_le_sis_add_coll {ι V W : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    (P : VerificationParams) (h : Polynomial P)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (outX : ι × V × W → ι)
    (outZ : ι × V × W → IntegerPolynomial P)
    (H : ι → Polynomial P) (s : IntegerPolynomial P × IntegerPolynomial P)
    (hshort : pairSquaredNorm P s.1 s.2 ≤ P.squaredNormBound) :
    ∑ x₀ : ι, mrSimProb step A outX outZ (fun _ c z => verify P h c z) H
        (falconSyndrome P h s) x₀ ≤
      falconMrSisProbAt P h step A outX outZ H s +
        ∑ x₀ : ι, mrSimProb step A outX outZ (fun _ _ z => decide (z = s.2)) H
          (falconSyndrome P h s) x₀ := by
  classical
  rw [falconMrSisProbAt, ← sum_add_distrib]
  refine sum_le_sum fun x₀ _ =>
    mrSimProb_le_add_of_imp step A outX outZ _ _ _ H (falconSyndrome P h s) x₀ fun z hz => ?_
  by_cases heq : z = s.2
  · exact Or.inr (by simp [heq])
  · exact Or.inl (by
      simpa only [decide_eq_true_eq] using
        isEll2Solution_falconVerificationMatrix_of_verify_collision heq hz
          (verify_of_signingRelation_of_bound (c := falconSyndrome P h s) (s₁ := s.1) rfl hshort))

private theorem coe_advantage_falconQromForgeGame {ι V W : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    (P : VerificationParams) (h : Polynomial P)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → IntegerPolynomial P) :
    (Game.advantage (falconQromForgeGame P h step A hinit outX outZ) (PMF.pure false) : ℝ) =
      𝔼 H : ι → Polynomial P, measureProb (A.run step H) (falconForgeAcc P h outX outZ H) := by
  rw [Game.advantage_pure_false, Game.coe_succProbability, falconQromForgeGame,
    Cslib.Probability.PMF.bind_apply_toReal, expect_eq_sum_div_card, card_univ,
    div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun H _ => ?_
  rw [← Game.coe_succProbability, fixedOracleGame, succProbability_stateQromGame,
    Real.coe_toNNReal _ (measureProb_nonneg ..)]
  simp [Cslib.Probability.PMF.uniformOfFintype_apply]

private theorem coe_advantage_falconMrSisGame {ι V W Pre : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [Fintype Pre] [DecidableEq ι]
    (P : VerificationParams) (h : Polynomial P)
    (preimageLaw : PMF Pre) (toPair : Pre → IntegerPolynomial P × IntegerPolynomial P)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → IntegerPolynomial P) :
    (Game.advantage
      (falconMrSisGame P h preimageLaw toPair step A hinit outX outZ) (PMF.pure false) : ℝ) =
      𝔼 H : ι → Polynomial P,
        ∑ u : Pre,
          (preimageLaw u).toReal * falconMrSisProbAt P h step A outX outZ H (toPair u) := by
  rw [Game.advantage_pure_false, Game.coe_succProbability, falconMrSisGame]
  simp only [Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.coin_apply_toReal,
    ↓reduceIte, expect_eq_sum_div_card, card_univ, div_eq_inv_mul, mul_sum]
  exact sum_congr rfl fun H _ => by simp [Cslib.Probability.PMF.uniformOfFintype_apply]

private theorem falcon_mr_pointwise_le {ι V W Pre : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [Fintype Pre] [DecidableEq ι]
    (P : VerificationParams) (h : Polynomial P)
    (preimageLaw : PMF Pre) (toPair : Pre → IntegerPolynomial P × IntegerPolynomial P)
    (hshort : ∀ u ∈ preimageLaw.support,
      pairSquaredNorm P (toPair u).1 (toPair u).2 ≤ P.squaredNormBound)
    {ε_syn p_coll : ℝ}
    (hsyn : (1 / 2 : ℝ) * ∑ c : Polynomial P,
      |((preimageLaw.map (falconSyndrome P h ∘ toPair)) c).toReal -
        ((Cslib.Probability.PMF.uniformOfFintype (Polynomial P)) c).toReal| ≤ ε_syn)
    (hcoll : ∀ (c : Polynomial P) (z : IntegerPolynomial P),
      (∑ u : Pre, if falconSyndrome P h (toPair u) = c ∧ (toPair u).2 = z
        then (preimageLaw u).toReal else 0) ≤
        p_coll * ((preimageLaw.map (falconSyndrome P h ∘ toPair)) c).toReal)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → IntegerPolynomial P)
    (H : ι → Polynomial P) :
    (𝔼 c : Polynomial P,
        ∑ x₀ : ι, mrSimProb step A outX outZ (fun _ c' z => verify P h c' z) H c x₀) ≤
      (∑ u : Pre, (preimageLaw u).toReal * falconMrSisProbAt P h step A outX outZ H (toPair u)) +
        p_coll + ε_syn := by
  let U := Cslib.Probability.PMF.uniformOfFintype (Polynomial P)
  let f (c : Polynomial P) :=
    ∑ x₀ : ι, mrSimProb step A outX outZ (fun _ c' z => verify P h c' z) H c x₀
  have htv := Cslib.Probability.PMF.abs_sum_mul_sub_le_of_nonneg
    (preimageLaw.map (falconSyndrome P h ∘ toPair)) U f
    (fun _ => sum_nonneg fun _ _ => mrSimProb_nonneg ..)
    (fun c => (sum_mrSimProb_le_norm_sq step A outX outZ _ H c).trans
      (show ‖A.init‖ ^ 2 ≤ (1 : ℝ) by nlinarith [norm_nonneg A.init, hinit]))
  rw [one_mul, Cslib.Probability.PMF.dist_eq, div_eq_inv_mul, ← one_div] at htv
  have hunif : (𝔼 c : Polynomial P, f c) = ∑ c : Polynomial P, (U c).toReal * f c := by
    rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by simp [U, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hsplit : ∑ u : Pre, (preimageLaw u).toReal * f (falconSyndrome P h (toPair u)) ≤
      (∑ u : Pre, (preimageLaw u).toReal * falconMrSisProbAt P h step A outX outZ H (toPair u)) +
        p_coll :=
    (sum_le_sum fun u _ => by
      by_cases hu : u ∈ preimageLaw.support
      · rw [← mul_add]
        exact mul_le_mul_of_nonneg_left
          (falcon_mr_verify_le_sis_add_coll P h step A outX outZ H (toPair u) (hshort u hu))
          ENNReal.toReal_nonneg
      · simp [show preimageLaw u = 0 by simpa [PMF.mem_support_iff] using hu]).trans
      ((sum_add_distrib ..).le.trans (add_le_add le_rfl
        (falcon_preimage_collision_sum_le P h preimageLaw toPair step A hinit outX outZ H hcoll)))
  rw [Cslib.Probability.PMF.sum_map_mul] at htv
  dsimp only [Function.comp_apply] at htv
  change 𝔼 c : Polynomial P, f c ≤ _
  rw [hunif]
  linarith [(abs_sub_le_iff.mp htv).2, hsyn, hsplit]

/-- **Concrete Single-Instance Algebraic Falcon QROM Forgery-to-`ℓ₂`-SIS Bridge Step**
(after [Falcon2020], [GentryPeikertVaikuntanathan2008], [DFMS2019]; uncertified fixed-key
algebraic DFMS19 `mrSimProb` step, tracking `#5293`): for any fixed public key `h`, any `q`-query
quantum forger `A` (`‖A.init‖ ≤ 1`), and any finite short preimage distribution `preimageLaw`
(`toPair`) whose induced syndrome distribution is within total-variation distance `ε_syn` of
uniform and has conditional preimage-collision probability at most `p_coll`, the forgery advantage
satisfies
`Adv(falconQromForgeGame, false) ≤ (2q + 1)² · (Adv(falconMrSisGame, false) + p_coll + ε_syn)`. -/
theorem falcon_qrom_forgery_to_ell2SIS_le {ι V W Pre : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [Fintype Pre] [DecidableEq ι]
    (P : VerificationParams) (h : Polynomial P)
    (preimageLaw : PMF Pre) (toPair : Pre → IntegerPolynomial P × IntegerPolynomial P)
    (hshort : ∀ u ∈ preimageLaw.support,
      pairSquaredNorm P (toPair u).1 (toPair u).2 ≤ P.squaredNormBound)
    {ε_syn p_coll : ℝ}
    (hsyn : (1 / 2 : ℝ) * ∑ c : Polynomial P,
      |((preimageLaw.map (falconSyndrome P h ∘ toPair)) c).toReal -
        ((Cslib.Probability.PMF.uniformOfFintype (Polynomial P)) c).toReal| ≤ ε_syn)
    (hcoll : ∀ (c : Polynomial P) (z : IntegerPolynomial P),
      (∑ u : Pre, if falconSyndrome P h (toPair u) = c ∧ (toPair u).2 = z
        then (preimageLaw u).toReal else 0) ≤
        p_coll * ((preimageLaw.map (falconSyndrome P h ∘ toPair)) c).toReal)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → IntegerPolynomial P) :
    (Game.advantage
      (falconQromForgeGame P h step A hinit outX outZ) (PMF.pure false) : ℝ) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 *
        ((Game.advantage
            (falconMrSisGame P h preimageLaw toPair step A hinit outX outZ)
            (PMF.pure false) : ℝ) +
          p_coll + ε_syn) := by
  have hmr := dfms19_measure_and_reprogram step A outX outZ (fun _ c z => verify P h c z)
  rw [Fintype.expect_prod_type] at hmr
  rw [coe_advantage_falconQromForgeGame, coe_advantage_falconMrSisGame]
  calc _ ≤ ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 *
            (𝔼 H : ι → Polynomial P, 𝔼 c : Polynomial P,
              ∑ x₀ : ι, mrSimProb step A outX outZ (fun _ c' z => verify P h c' z) H c x₀) := hmr
    _ ≤ ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 *
          (𝔼 H : ι → Polynomial P,
            ((∑ u : Pre,
                (preimageLaw u).toReal * falconMrSisProbAt P h step A outX outZ H (toPair u)) +
              p_coll + ε_syn)) :=
        mul_le_mul_of_nonneg_left (expect_le_expect fun H _ =>
          falcon_mr_pointwise_le P h preimageLaw toPair hshort hsyn hcoll
            step A hinit outX outZ H) (sq_nonneg _)
    _ = _ := by
        congr 1
        simp_rw [Finset.expect_add_distrib, Finset.expect_const univ_nonempty]

/-- Domain-separation embedding `(j, r) ↦ (r, msgs j)` for `τ` distinct messages. -/
@[expose] def saltedEmb {τ : ℕ} {Salt Msg : Type*} (msgs : Fin τ ↪ Msg) :
    Fin τ × Salt ↪ Salt × Msg where
  toFun p := (p.2, msgs p.1)
  inj' := by
    rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (msgs.injective h.2) h.1

/-- Fresh hidden-salt forgery acceptance set: `(r*, m*) = outX p` is distinct from all `τ`
hidden-salt target points `(salts j, msgs j)` and passes
`Falcon.verify P h (H (r*, m*)) (outZ p) = true`. -/
@[expose] def falconSaltedFreshAcc {τ : ℕ} {Salt Msg V W : Type*}
    [Fintype Salt] [Fintype Msg] [Fintype V] [Fintype W] [DecidableEq Salt] [DecidableEq Msg]
    (P : VerificationParams) (h : Polynomial P) (msgs : Fin τ ↪ Msg)
    (outX : (Salt × Msg) × V × W → Salt × Msg)
    (outZ : (Salt × Msg) × V × W → IntegerPolynomial P)
    (H : Salt × Msg → Polynomial P) (salts : Fin τ → Salt) :
    Finset ((Salt × Msg) × V × W) :=
  univ.filter fun p =>
    (∀ j : Fin τ, outX p ≠ (salts j, msgs j)) ∧ verify P h (H (outX p)) (outZ p) = true

/-- Canonical Boolean **hidden-salt `τ`-target QROM Falcon forgery `Game`**: samples uniform `H`
and `τ` uniform salts `salts`, gives the static `q`-query forger `A` (`‖(A y).init‖ ≤ 1`) ONLY the
hash outputs `y j = H (salts j, msgs j)` (keeping `salts` hidden from `A`, NOT modeling public-salt
signing queries `(salts j, s₂_j)`), and accepts iff `A` outputs a fresh valid Falcon forgery
outside the hidden-salt target points `{(salts j, msgs j)}`. -/
@[expose] noncomputable def falconSaltedQromForgeGame {τ : ℕ} {Salt Msg V W : Type*}
    [Fintype Salt] [Nonempty Salt] [Fintype Msg] [Fintype V] [Fintype W]
    [DecidableEq Salt] [DecidableEq Msg]
    (P : VerificationParams) (h : Polynomial P) (msgs : Fin τ ↪ Msg)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → Polynomial P) → QuantumOracleAlg (Salt × Msg) V W)
    (hinit : ∀ y, ‖(A y).init‖ ≤ 1)
    (outX : (Salt × Msg) × V × W → Salt × Msg)
    (outZ : (Salt × Msg) × V × W → IntegerPolynomial P) : Game :=
  (Cslib.Probability.PMF.uniformOfFintype (Salt × Msg → Polynomial P)).bind fun H =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin τ → Salt)).bind fun salts =>
      fixedOracleGame step (A (fun j => H (salts j, msgs j))) (hinit _) H
        (falconSaltedFreshAcc P h msgs outX outZ H salts)

/-- Canonical Boolean algebraic DFMS19 branch-average (`mrSimProb`) `ℓ₂`-SIS extraction `Game` at
a fixed public key `h` (not a packaged `SISParams.Solver`): averages `falconMrSisGame` over fresh
independent uniform target tuples `y : Fin τ → Polynomial P`. -/
@[expose] noncomputable def falconSaltedMrSisGame {τ : ℕ} {Salt Msg V W Pre : Type*}
    [Fintype Salt] [Fintype Msg] [Fintype V] [Fintype W]
    [DecidableEq Salt] [DecidableEq Msg]
    (P : VerificationParams) (h : Polynomial P)
    (preimageLaw : PMF Pre) (toPair : Pre → IntegerPolynomial P × IntegerPolynomial P)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → Polynomial P) → QuantumOracleAlg (Salt × Msg) V W)
    (hinit : ∀ y, ‖(A y).init‖ ≤ 1)
    (outX : (Salt × Msg) × V × W → Salt × Msg)
    (outZ : (Salt × Msg) × V × W → IntegerPolynomial P) : Game :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin τ → Polynomial P)).bind fun y =>
    falconMrSisGame P h preimageLaw toPair step (A y) (hinit y) outX outZ

private theorem coe_advantage_falconSaltedQromForgeGame {τ : ℕ} {Salt Msg V W : Type*}
    [Fintype Salt] [Nonempty Salt] [Fintype Msg] [Fintype V] [Fintype W]
    [DecidableEq Salt] [DecidableEq Msg]
    (P : VerificationParams) (h : Polynomial P) (msgs : Fin τ ↪ Msg)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → Polynomial P) → QuantumOracleAlg (Salt × Msg) V W)
    (hinit : ∀ y, ‖(A y).init‖ ≤ 1)
    (outX : (Salt × Msg) × V × W → Salt × Msg)
    (outZ : (Salt × Msg) × V × W → IntegerPolynomial P) :
    (Game.advantage
      (falconSaltedQromForgeGame P h msgs step A hinit outX outZ) (PMF.pure false) : ℝ) =
      𝔼 H : Salt × Msg → Polynomial P, 𝔼 salts : Fin τ → Salt,
        measureProb ((A (fun j => H (salts j, msgs j))).run step H)
          (falconSaltedFreshAcc P h msgs outX outZ H salts) := by
  rw [Game.advantage_pure_false, Game.coe_succProbability, falconSaltedQromForgeGame]
  simp only [Cslib.Probability.PMF.bind_apply_toReal, expect_eq_sum_div_card, card_univ,
    div_eq_inv_mul, mul_sum, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  refine sum_congr rfl fun H _ => sum_congr rfl fun salts _ => congrArg _ (congrArg _ ?_)
  rw [← Game.coe_succProbability, fixedOracleGame, succProbability_stateQromGame,
    Real.coe_toNNReal _ (measureProb_nonneg ..)]

private theorem falconSalted_swap_le {τ : ℕ} {Salt Msg V W : Type*}
    [Fintype Salt] [Fintype Msg] [Fintype V] [Fintype W]
    [DecidableEq Salt] [DecidableEq Msg]
    (P : VerificationParams) (h : Polynomial P) (msgs : Fin τ ↪ Msg)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → Polynomial P) → QuantumOracleAlg (Salt × Msg) V W)
    (outX : (Salt × Msg) × V × W → Salt × Msg)
    (outZ : (Salt × Msg) × V × W → IntegerPolynomial P) :
    (𝔼 H : Salt × Msg → Polynomial P, 𝔼 salts : Fin τ → Salt,
        measureProb ((A (fun j => H (salts j, msgs j))).run step H)
          (falconSaltedFreshAcc P h msgs outX outZ H salts)) ≤
      𝔼 H : Salt × Msg → Polynomial P, 𝔼 y : Fin τ → Polynomial P, 𝔼 salts : Fin τ → Salt,
        measureProb ((A y).run step (reprogSaltedOracle (saltedEmb msgs) salts H y))
          (falconForgeAcc P h outX outZ H) := by
  rw [Finset.expect_comm]
  refine (expect_le_expect fun salts _ => ?_).trans_eq (by
    rw [Finset.expect_comm]
    exact expect_congr rfl fun _ _ => Finset.expect_comm _ _ _)
  let e := Function.Involutive.toPerm _
    (reprogSalted_involutive (α := Polynomial P) (saltedEmb msgs) salts)
  calc _ = 𝔼 p : (Salt × Msg → Polynomial P) × (Fin τ → Polynomial P),
          measureProb ((A (fun j => p.1 (salts j, msgs j))).run step p.1)
            (falconSaltedFreshAcc P h msgs outX outZ p.1 salts) :=
        (Fintype.expect_comp_fst _).symm
    _ = 𝔼 p : (Salt × Msg → Polynomial P) × (Fin τ → Polynomial P),
          measureProb ((A p.2).run step (reprogSaltedOracle (saltedEmb msgs) salts p.1 p.2))
            (falconSaltedFreshAcc P h msgs outX outZ
              (reprogSaltedOracle (saltedEmb msgs) salts p.1 p.2) salts) :=
        (Fintype.expect_equiv e _ _ fun p => by
          have hy : (fun j => (e p).1 (salts j, msgs j)) = p.2 :=
            funext fun j => reprogSaltedOracle_at (saltedEmb msgs) salts p.1 p.2 j
          change measureProb ((A p.2).run step (e p).1) _ = _
          rw [hy]
          rfl).symm
    _ ≤ 𝔼 p : (Salt × Msg → Polynomial P) × (Fin τ → Polynomial P),
          measureProb ((A p.2).run step (reprogSaltedOracle (saltedEmb msgs) salts p.1 p.2))
            (falconForgeAcc P h outX outZ p.1) :=
        expect_le_expect fun p _ => measureProb_mono _ fun x hx => by
          simp only [falconSaltedFreshAcc, falconForgeAcc, mem_filter, mem_univ, true_and] at hx ⊢
          rw [reprogSaltedOracle_of_ne (saltedEmb msgs) salts p.1 p.2
            (fun j heq => hx.1 j heq.symm)] at hx
          exact hx.2
    _ = _ := Fintype.expect_prod_type _

private theorem falconSalted_o2h_le {τ : ℕ} {Salt Msg V W : Type*}
    [Fintype Salt] [Nonempty Salt] [Fintype Msg] [Fintype V] [Fintype W]
    [DecidableEq Salt] [DecidableEq Msg]
    (P : VerificationParams) (h : Polynomial P) (msgs : Fin τ ↪ Msg)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → Polynomial P) → QuantumOracleAlg (Salt × Msg) V W) (q : ℕ)
    (hq : ∀ y, (A y).queries ≤ q) (hinit : ∀ y, ‖(A y).init‖ ≤ 1)
    (outX : (Salt × Msg) × V × W → Salt × Msg)
    (outZ : (Salt × Msg) × V × W → IntegerPolynomial P) :
    (𝔼 H : Salt × Msg → Polynomial P, 𝔼 y : Fin τ → Polynomial P, 𝔼 salts : Fin τ → Salt,
        measureProb ((A y).run step (reprogSaltedOracle (saltedEmb msgs) salts H y))
          (falconForgeAcc P h outX outZ H)) ≤
      (𝔼 y : Fin τ → Polynomial P,
        (Game.advantage (falconQromForgeGame P h step (A y) (hinit y) outX outZ)
          (PMF.pure false) : ℝ)) +
        2 * (q : ℝ) / Real.sqrt (Fintype.card Salt) := by
  refine (expect_le_expect fun H _ => expect_le_expect
    (g := fun y => measureProb ((A y).run step H) (falconForgeAcc P h outX outZ H) +
      2 * (q : ℝ) / Real.sqrt (Fintype.card Salt)) fun y _ => ?_).trans_eq ?_
  · have hb := o2h_salted_embedded_hiding (saltedEmb msgs) step (A y) (hinit y) H
      (fun s => reprogSaltedOracle (saltedEmb msgs) s H y)
      (fun s _ => reprogSaltedOracle_of_ne (saltedEmb msgs) s H y) (falconForgeAcc P h outX outZ H)
    rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul, mul_sum]
    linarith [(abs_sub_le_iff.mp hb).1, div_le_div_of_nonneg_right
      (show 2 * ((A y).queries : ℝ) ≤ 2 * q by exact_mod_cast Nat.mul_le_mul_left 2 (hq y))
      (Real.sqrt_nonneg (Fintype.card Salt : ℝ))]
  · simp_rw [Finset.expect_add_distrib, Finset.expect_const univ_nonempty]
    rw [Finset.expect_comm]
    exact congrArg (· + _) (expect_congr rfl fun y _ =>
      (coe_advantage_falconQromForgeGame P h step (A y) (hinit y) outX outZ).symm)

private theorem coe_advantage_falconSaltedMrSisGame {τ : ℕ} {Salt Msg V W Pre : Type*}
    [Fintype Salt] [Fintype Msg] [Fintype V] [Fintype W] [DecidableEq Salt] [DecidableEq Msg]
    (P : VerificationParams) (h : Polynomial P)
    (preimageLaw : PMF Pre) (toPair : Pre → IntegerPolynomial P × IntegerPolynomial P)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → Polynomial P) → QuantumOracleAlg (Salt × Msg) V W)
    (hinit : ∀ y, ‖(A y).init‖ ≤ 1)
    (outX : (Salt × Msg) × V × W → Salt × Msg)
    (outZ : (Salt × Msg) × V × W → IntegerPolynomial P) :
    (Game.advantage
      (falconSaltedMrSisGame P h preimageLaw toPair step A hinit outX outZ)
      (PMF.pure false) : ℝ) =
      𝔼 y : Fin τ → Polynomial P,
        (Game.advantage
          (falconMrSisGame P h preimageLaw toPair step (A y) (hinit y) outX outZ)
          (PMF.pure false) : ℝ) := by
  rw [Game.advantage_pure_false, Game.coe_succProbability, falconSaltedMrSisGame]
  simp only [Cslib.Probability.PMF.bind_apply_toReal, expect_eq_sum_div_card, card_univ,
    div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Game.advantage_pure_false, Game.coe_succProbability]
  simp [Cslib.Probability.PMF.uniformOfFintype_apply]

/-- **Concrete Hidden-Salt `τ`-Target QROM Forgery-to-`ℓ₂`-SIS Bridge Step** (after [Falcon2020],
[GentryPeikertVaikuntanathan2008], [DFMS2019], [AHU2019]; uncertified fixed-key algebraic DFMS19
`mrSimProb` step, tracking `#5293`): for a hidden-salt `τ`-target QROM forger `A`
(`‖(A y).init‖ ≤ 1`) receiving `y_j = H(salts j, msgs j)` without observing `salts`, combines
`O2H.o2h_salted_embedded_hiding` (`2 * q / √|Salt|`, zero `√τ` loss) with
`falcon_qrom_forgery_to_ell2SIS_le` (`(2q + 1)²` DFMS19 extraction + `p_coll` + `ε_syn`) in
canonical `Game.advantage` (`ℝ≥0`) spelling. -/
theorem falcon_salted_qrom_forgery_to_ell2SIS_le {τ : ℕ} {Salt Msg V W Pre : Type*}
    [Fintype Salt] [Nonempty Salt] [Fintype Msg] [Fintype V] [Fintype W] [Fintype Pre]
    [DecidableEq Salt] [DecidableEq Msg]
    (P : VerificationParams) (h : Polynomial P) (msgs : Fin τ ↪ Msg)
    (preimageLaw : PMF Pre) (toPair : Pre → IntegerPolynomial P × IntegerPolynomial P)
    (hshort : ∀ u ∈ preimageLaw.support,
      pairSquaredNorm P (toPair u).1 (toPair u).2 ≤ P.squaredNormBound)
    {ε_syn p_coll : ℝ}
    (hsyn : (1 / 2 : ℝ) * ∑ c : Polynomial P,
      |((preimageLaw.map (falconSyndrome P h ∘ toPair)) c).toReal -
        ((Cslib.Probability.PMF.uniformOfFintype (Polynomial P)) c).toReal| ≤ ε_syn)
    (hcoll : ∀ (c : Polynomial P) (z : IntegerPolynomial P),
      (∑ u : Pre, if falconSyndrome P h (toPair u) = c ∧ (toPair u).2 = z
        then (preimageLaw u).toReal else 0) ≤
        p_coll * ((preimageLaw.map (falconSyndrome P h ∘ toPair)) c).toReal)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → Polynomial P) → QuantumOracleAlg (Salt × Msg) V W) (q : ℕ)
    (hq : ∀ y, (A y).queries ≤ q) (hinit : ∀ y, ‖(A y).init‖ ≤ 1)
    (outX : (Salt × Msg) × V × W → Salt × Msg)
    (outZ : (Salt × Msg) × V × W → IntegerPolynomial P) :
    (Game.advantage
      (falconSaltedQromForgeGame P h msgs step A hinit outX outZ) (PMF.pure false) : ℝ) ≤
      2 * (q : ℝ) / Real.sqrt (Fintype.card Salt) +
        ((2 * q + 1 : ℕ) : ℝ) ^ 2 *
          ((Game.advantage
              (falconSaltedMrSisGame P h preimageLaw toPair step A hinit outX outZ)
              (PMF.pure false) : ℝ) +
            p_coll + ε_syn) := by
  have hmr_avg :
      (𝔼 y : Fin τ → Polynomial P,
          (Game.advantage (falconQromForgeGame P h step (A y) (hinit y) outX outZ)
            (PMF.pure false) : ℝ)) ≤
        ((2 * q + 1 : ℕ) : ℝ) ^ 2 *
          ((Game.advantage
              (falconSaltedMrSisGame P h preimageLaw toPair step A hinit outX outZ)
              (PMF.pure false) : ℝ) + p_coll + ε_syn) := by
    refine (expect_le_expect (g := fun y => ((2 * q + 1 : ℕ) : ℝ) ^ 2 *
      ((Game.advantage (falconMrSisGame P h preimageLaw toPair step (A y) (hinit y) outX outZ)
        (PMF.pure false) : ℝ) + p_coll + ε_syn)) fun y _ => ?_).trans_eq ?_
    · have h1 := falcon_qrom_forgery_to_ell2SIS_le P h preimageLaw toPair hshort hsyn hcoll
        step (A y) (hinit y) outX outZ
      have hnn : 0 ≤ (Game.advantage
          (falconMrSisGame P h preimageLaw toPair step (A y) (hinit y) outX outZ)
          (PMF.pure false) : ℝ) + p_coll + ε_syn := by
        have h0 : (0 : ℝ) ≤ Game.advantage (falconQromForgeGame P h step (A y) (hinit y) outX outZ)
            (PMF.pure false) := NNReal.coe_nonneg _
        have hpos : (0 : ℝ) < ((2 * (A y).queries + 1 : ℕ) : ℝ) ^ 2 := by positivity
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (Nat.mul_le_mul_left 2 (hq y))) 2) hnn)
    · rw [← Finset.mul_expect, coe_advantage_falconSaltedMrSisGame]
      simp_rw [Finset.expect_add_distrib, Finset.expect_const univ_nonempty]
  linarith [coe_advantage_falconSaltedQromForgeGame P h msgs step A hinit outX outZ,
    falconSalted_swap_le P h msgs step A outX outZ,
    falconSalted_o2h_le P h msgs step A q hq hinit outX outZ, hmr_avg]

end QROMBridge

/-! ### Section 3: Checked Parameter-Failure Witnesses -/

section FailureWitnesses

/-- **Checked Failure Witness 1 (oversized norm bound `P.n * (P.q / 2) ^ 2 ≤ P.squaredNormBound`)**:
a `0`-query quantum forger always outputting `s₂ = 0` achieves `Game.advantage = 1` against
`falconQromForgeGame` for EVERY public key `h` and EVERY oracle `H`. -/
theorem advantage_falconForge_trivialNorm_eq_one {ι V W : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (P : VerificationParams) (hb : P.n * (P.q / 2) ^ 2 ≤ P.squaredNormBound)
    (h : Polynomial P)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (i₀ : ι) (v₀ : V) (w₀ : W) :
    let A : QuantumOracleAlg ι V W :=
      { queries := 0, init := ket (i₀, v₀, w₀), unitary := fun _ => LinearIsometry.id }
    Game.advantage
      (falconQromForgeGame P h step A (norm_ket _).le (fun _ => i₀) (fun _ => 0))
      (PMF.pure false) = 1 := by
  intro A
  have hacc (H : ι → Polynomial P) :
      falconForgeAcc P h (fun _ : ι × V × W => i₀) (fun _ => 0) H = univ := by
    ext p
    simp [falconForgeAcc, verify_zero_eq_true_of_squaredNormBound_ge hb]
  ext
  rw [coe_advantage_falconQromForgeGame P h step A (norm_ket _).le (fun _ => i₀) (fun _ => 0)]
  simp only [hacc, measureProb_univ, A.norm_run, Finset.expect_const univ_nonempty, NNReal.coe_one]
  simp [A, norm_ket]

/-- **Checked Failure Witness 2 (`P.q ^ 2 ≤ P.squaredNormBound` with `0 < P.n`, zero target)**:
a `0`-query quantum forger outputting the nonzero `q`-multiple shift `s₂ = q • e₀` passes
`Falcon.verify P h 0 s₂ = true` and achieves `Game.advantage = 1` on the zero-target game. -/
theorem advantage_falconForge_qShift_zeroTarget_eq_one {ι V W : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (P : VerificationParams) (hn : 0 < P.n) (hb : P.q ^ 2 ≤ P.squaredNormBound)
    (h : Polynomial P)
    (step : Polynomial P → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (i₀ : ι) (v₀ : V) (w₀ : W) :
    let s₂ : IntegerPolynomial P := fun j => if j = ⟨0, hn⟩ then (P.q : ℤ) else 0
    let A : QuantumOracleAlg ι V W :=
      { queries := 0, init := ket (i₀, v₀, w₀), unitary := fun _ => LinearIsometry.id }
    s₂ ≠ 0 ∧
      Game.advantage
        (fixedOracleGame step A (norm_ket _).le (fun _ => (0 : Polynomial P))
          (falconForgeAcc P h (fun _ => i₀) (fun _ => s₂) (fun _ => 0)))
        (PMF.pure false) = 1 := by
  intro s₂ A
  have hne : s₂ ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp only [s₂, ↓reduceIte, Pi.zero_apply, Nat.cast_eq_zero] at this
    exact P.q_pos.ne' this
  have hred : reduce P s₂ = 0 := by
    ext j
    by_cases hj : j = ⟨0, hn⟩ <;> simp [reduce, s₂, hj]
  have hrel : SigningRelation P h 0 0 s₂ := by
    rw [SigningRelation, hred, zero_mul, add_zero]
    ext j
    simp [reduce]
  have hnorm : pairSquaredNorm P 0 s₂ ≤ P.squaredNormBound := by
    have hsum : ∑ j : Fin P.n, (s₂ j).natAbs ^ 2 = P.q ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, hn⟩ (fun j _ hj => by simp [s₂, hj])
        (fun h => absurd (mem_univ _) h)]
      simp [s₂]
    simpa [pairSquaredNorm, hsum] using hb
  have hv : verify P h 0 s₂ = true := verify_of_signingRelation_of_bound hrel hnorm
  refine ⟨hne, ?_⟩
  ext
  rw [Game.advantage_pure_false, fixedOracleGame, succProbability_stateQromGame,
    Real.coe_toNNReal _ (measureProb_nonneg ..)]
  have hacc : falconForgeAcc P h (fun _ : ι × V × W => i₀) (fun _ => s₂) (fun _ => 0) = univ := by
    ext p
    simp [falconForgeAcc, hv]
  rw [hacc, measureProb_univ, A.norm_run, norm_ket, one_pow, NNReal.coe_one]

end FailureWitnesses

end Cslib.Crypto.Falcon
