/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Falcon.Concrete
public import CslibFrontier.Crypto.Computational.Falcon.NTRUTrapdoorQROM
public import CslibFrontier.Crypto.Game.Notation
public import CslibFrontier.Crypto.Quantum.QROM.ProductMeasureReprogram
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect

/-!
# NTRU Kernel Converse and Key-Conditioned Single-Stage QROM Step for FALCON

Intermediate algebraic and QROM reduction components toward `#18367` on canonical
`Cslib.Crypto.Falcon.{Verification, Concrete, NTRUTrapdoorQROM}`, following Jackson & Miller (2026),
*Bounding the Security of the FALCON Signature Scheme in the Quantum Random Oracle Model*
([JacksonMiller2026], IACR ePrint 2026/3034 / `arXiv:2611.33666v2`, revised 2026-12-14).

## Scope and model notes

* **Intermediate single-stage step (not full multi-query EUF-CMA)**:
  `falcon_qrom_keyPairConditioned_unconditional_le` (and its public-key-only corollary
  `falcon_qrom_keyConditioned_unconditional_le`) applies `mrRealGame_le_trapdoorMRSimGame`,
  joint `(pk, sk)` good-event conditioning, and canonical `Adv[·, ·]` NTRU key-switching to a
  single-stage unitary `QuantumOracleAlg` making at most `q` random-oracle queries and **zero**
  signing-oracle queries, using the algebraic branch average `mrSimProb` from
  `MeasureReprogram.lean`. It does not model interactive salted signing queries, freshness checks,
  `SampleD` Rényi loss, or the full multi-hop EUF-CMA endpoint of [JacksonMiller2026], Theorem 1.

## Main definitions

* `Cslib.Crypto.Falcon.QROM.FalconRISISRelation`: single-target Hermite-form R-ISIS relation
  `s₁ + s₂ · h ≡ c mod q` with `‖(s₁, s₂)‖² ≤ P.squaredNormBound`.

## Main results

* `Cslib.Crypto.Falcon.exists_q_mul_of_reduceHom_eq_zero`: kernel elements of `reduceHom P` are
  divisible by `P.q` in `Negacyclic ℤ P.n`.
* `Cslib.Crypto.Falcon.NTRUTrapdoor.signingRelation_zero_iff_exists_coords`,
  `Cslib.Crypto.Falcon.NTRUTrapdoor.falconVerificationMatrix_mulVec_eq_zero_iff_exists_coords`,
  `Cslib.Crypto.Falcon.NTRUTrapdoor.coords_unique`,
  `Cslib.Crypto.Falcon.NTRUTrapdoor.exists_nonzero_coords_of_verify_collision`: converse direction
  and uniqueness of the NTRU unimodular kernel lattice equivalence ([JacksonMiller2026], Lemma 9,
  pp. 17–18), connecting canonical `NTRUTrapdoor.latticeVec` and
  `isEll2Solution_falconVerificationMatrix_of_verify_collision`.
* `Cslib.Crypto.Falcon.QROM.verify_eq_true_iff_exists_risis`,
  `Cslib.Crypto.Falcon.QROM.falconRISIS_iff_matrix_eq`: exact equivalence between `Falcon.verify`,
  Hermite-form R-ISIS, and `falconVerificationMatrix` ([JacksonMiller2026], Definition 16, p. 10).
* `Cslib.Crypto.Falcon.QROM.falcon_qrom_keyPairConditioned_unconditional_le`,
  `Cslib.Crypto.Falcon.QROM.falcon_qrom_keyConditioned_unconditional_le`: joint `(pk, sk)` and
  public-key-only good-key-conditioned single-stage QROM bounds on canonical `Falcon.verify P`
  (cf. [JacksonMiller2026], Lemmas 11–13, pp. 20–21).
* `Cslib.Crypto.Falcon.QROM.jm26_computational_threshold`: computational threshold inequality
  `(4 · 2^c + 1)^2 · 4 · adv ≤ 2^{-c}` for all `c : ℕ` when `adv ≤ 2^{-(3c + 7)}` (disclosing the
  factor-of-4 typo in printed Eq. (84) of [JacksonMiller2026], p. 26).

## References

* [K. A. Jackson and C. A. Miller, *Bounding the security of the FALCON signature scheme in the
  quantum random oracle model*][JacksonMiller2026], IACR ePrint 2026/3034 (`arXiv:2611.33666v2`,
  revised 2026-12-14).
* [P.-A. Fouque et al., *FALCON: Fast-Fourier Lattice-Based Compact Signatures over
  NTRU*][Falcon2020], Round 3 submission, v1.2.
-/

public section

open Finset Cslib Cslib.Crypto Cslib.Crypto.Falcon Cslib.Crypto.QROM Cslib.Probability Cslib.Quantum
open scoped BigOperators ENNReal NNReal Matrix Cslib.Probability.PMF

/-! ### Section 1: NTRU Kernel Equivalence Converse and Collision Extraction -/

namespace Cslib.Crypto.Falcon

section NTRUKernelConverse

private theorem coeffs_natCast_q_mul {P : VerificationParams} (z : Negacyclic ℤ P.n) (i : Fin P.n) :
    ((P.q : Negacyclic ℤ P.n) * z).coeffs i = (P.q : ℤ) * z.coeffs i := by
  rw [show (P.q : Negacyclic ℤ P.n) = algebraMap ℤ (Negacyclic ℤ P.n) (P.q : ℤ) by simp,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Negacyclic.coeffs_smul,
    Pi.smul_apply, smul_eq_mul]

/-- Any element in the kernel of `reduceHom P` is divisible by `P.q` in `Negacyclic ℤ P.n`. -/
theorem exists_q_mul_of_reduceHom_eq_zero (P : VerificationParams) (x : Negacyclic ℤ P.n)
    (hx : reduceHom P x = 0) :
    ∃ y : Negacyclic ℤ P.n, (P.q : Negacyclic ℤ P.n) * y = x := by
  have hdvd : ∀ i : Fin P.n, (P.q : ℤ) ∣ x.coeffs i := fun i => by
    have hi := congrArg (fun p : Polynomial P => p.coeffs i) hx
    simp only [reduceHom_apply, reduce_coeffs, Negacyclic.coeffs_zero, Pi.zero_apply] at hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x.coeffs i) P.q).mp hi
  refine ⟨Negacyclic.ofCoeffs fun i => x.coeffs i / (P.q : ℤ), ?_⟩
  ext i
  rw [coeffs_natCast_q_mul, Negacyclic.coeffs_ofCoeffs, Int.mul_ediv_cancel' (hdvd i)]

private theorem cancel_natCast_q {P : VerificationParams} {x y : Negacyclic ℤ P.n}
    (hxy : (P.q : Negacyclic ℤ P.n) * x = (P.q : Negacyclic ℤ P.n) * y) : x = y := by
  have hq : (P.q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr P.q_pos.ne'
  ext i
  have hi := congrArg (fun p : Negacyclic ℤ P.n => p.coeffs i) hxy
  rw [coeffs_natCast_q_mul, coeffs_natCast_q_mul] at hi
  exact mul_left_cancel₀ hq hi

namespace NTRUTrapdoor

variable {P : VerificationParams}

/-- **NTRU unimodular kernel lattice equivalence** ([JacksonMiller2026], Lemma 9, p. 17,
Eqs. (47)–(53)): an integer pair `(s₁, s₂)` lies in the `q`-ary verification kernel
`SigningRelation P T.publicKey 0 s₁ s₂` (`s₁ + s₂ · h ≡ 0 mod q`) if and only if `(s₁, s₂)` is an
integer negacyclic combination `T.latticeVec a b = (a * g + b * G, -(a * f + b * F))` of the NTRU
trapdoor basis. -/
theorem signingRelation_zero_iff_exists_coords (T : NTRUTrapdoor P)
    (s₁ s₂ : IntegerPolynomial P) :
    SigningRelation P T.publicKey 0 s₁ s₂ ↔
      ∃ a b : Negacyclic ℤ P.n, T.latticeVec a b = (s₁, s₂) := by
  constructor
  · intro hrel
    let u₁ : Negacyclic ℤ P.n := Negacyclic.ofCoeffs s₁
    let u₂ : Negacyclic ℤ P.n := Negacyclic.ofCoeffs s₂
    have hrel' : reduceHom P u₁ + reduceHom P u₂ * T.publicKey = 0 := hrel
    have hmod_b : reduceHom P (u₁ * T.f + u₂ * T.g) = 0 := by
      simp only [map_add, map_mul, ← T.reduce_f_mul_publicKey]
      linear_combination reduceHom P T.f * hrel'
    have hmod_a : reduceHom P (u₁ * T.F + u₂ * T.G) = 0 := by
      simp only [map_add, map_mul, ← T.reduce_F_mul_publicKey]
      linear_combination reduceHom P T.F * hrel'
    obtain ⟨b, hb⟩ := exists_q_mul_of_reduceHom_eq_zero P (u₁ * T.f + u₂ * T.g) hmod_b
    obtain ⟨a', ha'⟩ := exists_q_mul_of_reduceHom_eq_zero P (u₁ * T.F + u₂ * T.G) hmod_a
    refine ⟨-a', b, Prod.ext ?_ ?_⟩
    · have hu₁ : (-a') * T.g + b * T.G = u₁ := cancel_natCast_q <| by
        linear_combination -T.g * ha' + T.G * hb + u₁ * T.ntru_eq
      exact congrArg Negacyclic.coeffs hu₁
    · have hu₂ : -((-a') * T.f + b * T.F) = u₂ := cancel_natCast_q <| by
        linear_combination T.f * ha' - T.F * hb + u₂ * T.ntru_eq
      exact congrArg Negacyclic.coeffs hu₂
  · rintro ⟨a, b, hpair⟩
    have h := T.signingRelation_latticeVec a b
    rwa [hpair] at h

/-- Direct connection to canonical `falconVerificationMatrix P T.publicKey` and
`falconPairVec P s₁ s₂`: a flattened integer vector `(s₁, s₂)` lies in the `q`-ary parity-check
kernel of `falconVerificationMatrix P T.publicKey` iff it is generated by `T.latticeVec`. -/
theorem falconVerificationMatrix_mulVec_eq_zero_iff_exists_coords (T : NTRUTrapdoor P)
    (s₁ s₂ : IntegerPolynomial P) :
    falconVerificationMatrix P T.publicKey *ᵥ (Int.cast ∘ falconPairVec P s₁ s₂) = 0 ↔
      ∃ a b : Negacyclic ℤ P.n, T.latticeVec a b = (s₁, s₂) :=
  (falconVerificationMatrix_mulVec_eq_zero_iff P T.publicKey s₁ s₂).trans
    (T.signingRelation_zero_iff_exists_coords s₁ s₂)

/-- The NTRU trapdoor coordinates `(a, b)` generating a lattice vector `T.latticeVec a b` are
unique. -/
theorem coords_unique (T : NTRUTrapdoor P) {a₁ b₁ a₂ b₂ : Negacyclic ℤ P.n}
    (h : T.latticeVec a₁ b₁ = T.latticeVec a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : a₁ * T.g + b₁ * T.G = a₂ * T.g + b₂ * T.G :=
    Negacyclic.coeffs_injective (congrArg Prod.fst h)
  have h2 : a₁ * T.f + b₁ * T.F = a₂ * T.f + b₂ * T.F :=
    neg_injective (Negacyclic.coeffs_injective (congrArg Prod.snd h))
  have hcramer (x₁ x₂ u v : Negacyclic ℤ P.n)
      (hL : (T.f * T.G - T.g * T.F) * x₁ = (a₁ * T.f + b₁ * T.F) * u + (a₁ * T.g + b₁ * T.G) * v)
      (hR : (T.f * T.G - T.g * T.F) * x₂ = (a₂ * T.f + b₂ * T.F) * u + (a₂ * T.g + b₂ * T.G) * v) :
      x₁ = x₂ :=
    cancel_natCast_q (by rw [← T.ntru_eq, hL, hR, h1, h2])
  exact ⟨hcramer a₁ a₂ T.G (-T.F) (by ring) (by ring),
    hcramer b₁ b₂ (-T.g) T.f (by ring) (by ring)⟩

/-- **Shared-target signature collision to nonzero NTRU trapdoor coordinates**: combining
canonical `isEll2Solution_falconVerificationMatrix_of_verify_collision` with
`falconVerificationMatrix_mulVec_eq_zero_iff_exists_coords`, any two distinct accepted signatures
`s₂ ≠ s₂'` for the same `(T.publicKey, c)` yield a nonzero NTRU lattice coordinate pair
`(a, b) ≠ (0, 0)` whose `T.latticeVec` image equals the reconstructed difference
`(reconstructFirst P T.publicKey c s₂ - reconstructFirst P T.publicKey c s₂', s₂ - s₂')` and
satisfies the `2 * √P.squaredNormBound` Euclidean SIS bound. -/
theorem exists_nonzero_coords_of_verify_collision (T : NTRUTrapdoor P) {c : Polynomial P}
    {s₂ s₂' : IntegerPolynomial P} (hne : s₂ ≠ s₂')
    (hv : verify P T.publicKey c s₂ = true) (hv' : verify P T.publicKey c s₂' = true) :
    ∃ a b : Negacyclic ℤ P.n, (a ≠ 0 ∨ b ≠ 0) ∧
      T.latticeVec a b =
        (reconstructFirst P T.publicKey c s₂ - reconstructFirst P T.publicKey c s₂', s₂ - s₂') ∧
      SIS.IsEll2Solution (falconVerificationMatrix P T.publicKey)
        (2 * Real.sqrt P.squaredNormBound)
        (falconPairVec P
          (reconstructFirst P T.publicKey c s₂ - reconstructFirst P T.publicKey c s₂')
          (s₂ - s₂')) := by
  have hsol := isEll2Solution_falconVerificationMatrix_of_verify_collision hne hv hv'
  obtain ⟨a, b, hab⟩ :=
    (T.falconVerificationMatrix_mulVec_eq_zero_iff_exists_coords _ _).mp hsol.2.2
  have hnz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    push Not at h0
    have hzero : T.latticeVec a b = (0, 0) := by
      simp [latticeVec, h0.1, h0.2]
    have hs₂ : s₂ - s₂' = 0 := congrArg Prod.snd (hab.symm.trans hzero)
    exact hne (sub_eq_zero.mp hs₂)
  exact ⟨a, b, hnz, hab, hsol⟩

end NTRUTrapdoor

end NTRUKernelConverse

end Cslib.Crypto.Falcon

/-! ### Section 2: Hermite-Form Single-Target R-ISIS Relation and NTRU Learning -/

namespace Cslib.Crypto.Falcon.QROM

section RISISAndNTRU

/-- Single-target Hermite-form R-ISIS relation for FALCON ([JacksonMiller2026], Definition 16,
p. 10): `(s₁, s₂)` satisfies `s₁ + s₂ · h ≡ c mod q` and `‖(s₁, s₂)‖² ≤ P.squaredNormBound`. -/
@[expose] def FalconRISISRelation (P : VerificationParams) (h c : Polynomial P)
    (s₁ s₂ : IntegerPolynomial P) : Prop :=
  SigningRelation P h c s₁ s₂ ∧ pairSquaredNorm P s₁ s₂ ≤ P.squaredNormBound

/-- **Exact equivalence between `Falcon.verify` and Hermite-form R-ISIS**:
Algorithm 16 accepts `s₂` against `(h, c)` if and only if there exists an integer polynomial `s₁`
such that `(s₁, s₂)` is a valid R-ISIS solution for `(h, c)`. -/
theorem verify_eq_true_iff_exists_risis (P : VerificationParams) (h c : Polynomial P)
    (s₂ : IntegerPolynomial P) :
    verify P h c s₂ = true ↔ ∃ s₁ : IntegerPolynomial P, FalconRISISRelation P h c s₁ s₂ :=
  ⟨fun hv => ⟨reconstructFirst P h c s₂, signingRelation_reconstructFirst P h c s₂,
      (verify_eq_true_iff P h c s₂).mp hv⟩,
   fun ⟨_, hrel, hnorm⟩ => verify_of_signingRelation_of_bound hrel hnorm⟩

/-- Equivalence between `FalconRISISRelation` and the flattened matrix-vector equation
`falconVerificationMatrix P h *ᵥ (s₁, s₂) = c.coeffs` with squared `ℓ₂`-norm bound. -/
theorem falconRISIS_iff_matrix_eq (P : VerificationParams) (h c : Polynomial P)
    (s₁ s₂ : IntegerPolynomial P) :
    FalconRISISRelation P h c s₁ s₂ ↔
      falconVerificationMatrix P h *ᵥ (Int.cast ∘ falconPairVec P s₁ s₂) = c.coeffs ∧
        (∑ k : Fin (2 * P.n), (falconPairVec P s₁ s₂ k : ℝ) ^ 2) ≤ (P.squaredNormBound : ℝ) := by
  rw [FalconRISISRelation, SigningRelation, falconVerificationMatrix_mulVec_falconPairVec,
    sum_sq_falconPairVec, Nat.cast_le]
  exact and_congr ⟨fun hEq => by rw [hEq], fun hEq => Negacyclic.ext hEq⟩ Iff.rfl

end RISISAndNTRU

/-! ### Section 3: Key-Conditioned Single-Stage QROM Reduction on `Falcon.verify` -/

section KeyConditionedQROM

private theorem toReal_filter_map_fst_mul_le {PK SK : Type*} (keyGen : PMF (PK × SK))
    (Good : Set (PK × SK)) (hgood : ∃ kp ∈ Good, kp ∈ keyGen.support) (h : PK) :
    Pr[keyGen, Good] * (((keyGen.filter Good hgood).map Prod.fst) h).toReal ≤
      ((keyGen.map Prod.fst) h).toReal := by
  have hle : ((keyGen.filter Good hgood).map Prod.fst) h * keyGen.toOuterMeasure Good ≤
      (keyGen.map Prod.fst) h := by
    rw [← PMF.toOuterMeasure_apply_singleton _ h, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_filter_mul_eq_inter,
      ← PMF.toOuterMeasure_apply_singleton _ h, PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.measure_mono Set.inter_subset_right
  have hle' := ENNReal.toReal_mono (PMF.apply_ne_top _ h) hle
  rw [ENNReal.toReal_mul, mul_comm] at hle'
  exact hle'

/-- **Joint `(pk, sk)` good-key-conditioned single-stage QROM reduction on `Falcon.verify P`**
(combining `mrRealGame_le_trapdoorMRSimGame`, joint key-pair conditioning without requiring
`[Fintype SK]` so `SK` may be an infinite trapdoor type such as `NTRUTrapdoor P`, and canonical
`Adv[·, ·]` NTRU key switching against `PMF.uniformOfFintype (Polynomial P)`, cf.
[JacksonMiller2026], Lemmas 11–13, pp. 20–21):
for a key-pair generation law `keyGen : PMF (Polynomial P × SK)` conditioned on a joint good-key
event `Good : Set (Polynomial P × SK)` (e.g., trapdoor Gram–Schmidt norm within bound) with
positive probability `p_good := Pr[keyGen, Good]`, every single-stage unitary `QuantumOracleAlg`
family `A` making at most `q` random-oracle queries (and zero signing queries) satisfies
`Pr[Real QROM | Good] ≤ (2q + 1)² · (p_good⁻¹ · (Pr[Ideal-Key Trapdoor MR-Sim] + Adv^NTRU) + δ) +`
`4(q + 1)√δ`, where `keyGenPK := keyGen.map Prod.fst` is the unconditional public-key marginal
(using the algebraic branch average `mrSimProb` from `MeasureReprogram.lean`). -/
theorem falcon_qrom_keyPairConditioned_unconditional_le
    (P : VerificationParams) {SK ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (keyGen : PMF (Polynomial P × SK)) (Good : Set (Polynomial P × SK))
    (hgood : ∃ kp ∈ Good, kp ∈ keyGen.support)
    (A : Polynomial P → QuantumOracleAlg ι (Polynomial P) W)
    (hinit : ∀ h, ‖(A h).init‖ ≤ 1) {q : ℕ}
    (hq : ∀ kp ∈ Good, kp ∈ keyGen.support → (A kp.1).queries ≤ q)
    (outX : Polynomial P → ι × Polynomial P × W → ι)
    (outSig : Polynomial P → ι × Polynomial P × W → IntegerPolynomial P)
    (ν : Polynomial P → PMF (Polynomial P)) {δ : ℝ≥0}
    (hδ : ∀ kp ∈ Good, kp ∈ keyGen.support →
      CloseTo (ν kp.1) (PMF.uniformOfFintype (Polynomial P)) δ) :
    let simGame (h : Polynomial P) : Game :=
      trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
        (fun _ c s₂ => verify P h c s₂) (ν h)
    let keyGenPK : PMF (Polynomial P) := keyGen.map Prod.fst
    Pr[((keyGen.filter Good hgood).map Prod.fst).bind fun h =>
        mrRealGame addStep (A h) (hinit h) (outX h) (outSig h)
          (fun _ c s₂ => verify P h c s₂)] ≤
      (((2 * q + 1 : ℕ) : ℝ) ^ 2) *
          ((Pr[keyGen, Good])⁻¹ *
            (Pr[(PMF.uniformOfFintype (Polynomial P)).bind simGame] +
              (Adv[keyGenPK.bind simGame,
                (PMF.uniformOfFintype (Polynomial P)).bind simGame] : ℝ)) + (δ : ℝ)) +
        4 * ((q + 1 : ℕ) : ℝ) * Real.sqrt (δ : ℝ) := by
  intro simGame keyGenPK
  set F : PMF (Polynomial P) := (keyGen.filter Good hgood).map Prod.fst
  set U := PMF.uniformOfFintype (Polynomial P)
  have hp_pos : 0 < Pr[keyGen, Good] :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff keyGen Good).mpr hgood
  have havg :
      Pr[F.bind fun h => mrRealGame addStep (A h) (hinit h) (outX h) (outSig h)
            (fun _ c s₂ => verify P h c s₂)] ≤
        (((2 * q + 1 : ℕ) : ℝ) ^ 2) * (Pr[F.bind simGame] + (δ : ℝ)) +
          4 * ((q + 1 : ℕ) : ℝ) * Real.sqrt (δ : ℝ) := by
    rw [Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.bind_apply_toReal]
    have haff := Cslib.Probability.PMF.sum_affine F
      ((((2 * q + 1 : ℕ) : ℝ) ^ 2) * (δ : ℝ) + 4 * ((q + 1 : ℕ) : ℝ) * Real.sqrt (δ : ℝ))
      (((2 * q + 1 : ℕ) : ℝ) ^ 2) (fun h => Pr[simGame h])
    have hsum :
        ∑ h : Polynomial P, (F h).toReal *
            Pr[mrRealGame addStep (A h) (hinit h) (outX h) (outSig h)
              (fun _ c s₂ => verify P h c s₂)] ≤
          ∑ h : Polynomial P, (F h).toReal *
            (((((2 * q + 1 : ℕ) : ℝ) ^ 2) * (δ : ℝ) +
              4 * ((q + 1 : ℕ) : ℝ) * Real.sqrt (δ : ℝ)) +
              (((2 * q + 1 : ℕ) : ℝ) ^ 2) * Pr[simGame h]) :=
      sum_le_sum fun h _ => by
        by_cases hh : h ∈ F.support
        · obtain ⟨kp, hkp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
          obtain ⟨hG, hS⟩ := (PMF.mem_support_filter_iff hgood).mp hkp
          have hmr := NNReal.coe_le_coe.mpr (mrRealGame_le_trapdoorMRSimGame (A kp.1) (hinit kp.1)
            (hq kp hG hS) (outX kp.1) (outSig kp.1) (fun _ c s₂ => verify P kp.1 c s₂)
            (ν kp.1) (hδ kp hG hS))
          simp only [Game.coe_succProbability, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
            NNReal.coe_natCast, NNReal.coe_ofNat, Real.coe_sqrt] at hmr
          exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hh]
          simp
    linarith
  have hcond : Pr[keyGen, Good] * Pr[F.bind simGame] ≤
      Pr[U.bind simGame] + (Adv[keyGenPK.bind simGame, U.bind simGame] : ℝ) := by
    have hle : Pr[keyGen, Good] * Pr[F.bind simGame] ≤ Pr[keyGenPK.bind simGame] := by
      rw [Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.bind_apply_toReal,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun h _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (toReal_filter_map_fst_mul_le keyGen Good hgood h) ENNReal.toReal_nonneg
    have hadv : |Pr[keyGenPK.bind simGame] - Pr[U.bind simGame]| =
        (Adv[keyGenPK.bind simGame, U.bind simGame] : ℝ) :=
      (Game.coe_advantage _ _).symm
    linarith [hle, hadv, le_abs_self (Pr[keyGenPK.bind simGame] - Pr[U.bind simGame])]
  have hdiv : Pr[F.bind simGame] ≤
      (Pr[keyGen, Good])⁻¹ * (Pr[U.bind simGame] +
        (Adv[keyGenPK.bind simGame, U.bind simGame] : ℝ)) := by
    rw [inv_mul_eq_div, le_div_iff₀' hp_pos]
    exact hcond
  nlinarith [sq_nonneg ((2 * q + 1 : ℕ) : ℝ)]

/-- **Public-key-conditioned single-stage QROM reduction on `Falcon.verify P`**: specialization of
`falcon_qrom_keyPairConditioned_unconditional_le` to `SK = Unit` when the good-key event `Good`
depends only on the public key `h : Polynomial P` (cf. [JacksonMiller2026], Lemmas 11–13,
pp. 20–21). -/
theorem falcon_qrom_keyConditioned_unconditional_le
    (P : VerificationParams) {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (keyGenPK : PMF (Polynomial P)) (Good : Set (Polynomial P))
    (hgood : ∃ pk ∈ Good, pk ∈ keyGenPK.support)
    (A : Polynomial P → QuantumOracleAlg ι (Polynomial P) W)
    (hinit : ∀ h, ‖(A h).init‖ ≤ 1) {q : ℕ}
    (hq : ∀ h ∈ Good, h ∈ keyGenPK.support → (A h).queries ≤ q)
    (outX : Polynomial P → ι × Polynomial P × W → ι)
    (outSig : Polynomial P → ι × Polynomial P × W → IntegerPolynomial P)
    (ν : Polynomial P → PMF (Polynomial P)) {δ : ℝ≥0}
    (hδ : ∀ h ∈ Good, h ∈ keyGenPK.support →
      CloseTo (ν h) (PMF.uniformOfFintype (Polynomial P)) δ) :
    let simGame (h : Polynomial P) : Game :=
      trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
        (fun _ c s₂ => verify P h c s₂) (ν h)
    Pr[(keyGenPK.filter Good hgood).bind fun h =>
        mrRealGame addStep (A h) (hinit h) (outX h) (outSig h)
          (fun _ c s₂ => verify P h c s₂)] ≤
      (((2 * q + 1 : ℕ) : ℝ) ^ 2) *
          ((Pr[keyGenPK, Good])⁻¹ *
            (Pr[(PMF.uniformOfFintype (Polynomial P)).bind simGame] +
              (Adv[keyGenPK.bind simGame,
                (PMF.uniformOfFintype (Polynomial P)).bind simGame] : ℝ)) + (δ : ℝ)) +
        4 * ((q + 1 : ℕ) : ℝ) * Real.sqrt (δ : ℝ) := by
  let keyGen : PMF (Polynomial P × Unit) := keyGenPK.map (·, ())
  let Good' : Set (Polynomial P × Unit) := Prod.fst ⁻¹' Good
  have hgood' : ∃ kp ∈ Good', kp ∈ keyGen.support := by
    obtain ⟨pk, hG, hS⟩ := hgood
    exact ⟨(pk, ()), hG, (PMF.mem_support_map_iff _ _ _).mpr ⟨pk, hS, rfl⟩⟩
  have hsupp : ∀ kp ∈ keyGen.support, kp.1 ∈ keyGenPK.support := by
    rintro kp hkp
    obtain ⟨pk, hpk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkp
    exact hpk
  have hmain := falcon_qrom_keyPairConditioned_unconditional_le P keyGen Good' hgood' A hinit
    (fun kp hG hS => hq kp.1 hG (hsupp kp hS)) outX outSig ν
    (fun kp hG hS => hδ kp.1 hG (hsupp kp hS))
  have hF : (keyGen.filter Good' hgood').map Prod.fst = keyGenPK.filter Good hgood := by
    rw [Cslib.Probability.PMF.filter_map keyGenPK (·, ()) Good' hgood' hgood, PMF.map_comp]
    exact PMF.map_id _
  have hPK : keyGen.map Prod.fst = keyGenPK := by
    rw [PMF.map_comp]
    exact PMF.map_id _
  have hPr : Pr[keyGen, Good'] = Pr[keyGenPK, Good] := by
    simp only [keyGen, Good', PMF.toOuterMeasure_map_apply]
    rfl
  simpa only [hF, hPK, hPr] using hmain

end KeyConditionedQROM

/-! ### Section 4: Computational Security Threshold -/

section ComputationalThreshold

/-- **Computational NTRU / R-ISIS security threshold** (cf. [JacksonMiller2026], Section 4.3.3,
Eqs. (84)–(85), p. 26): for every `c : ℕ`, `p_GS = 1/4` (`p_GS⁻¹ = 4`), and
`adv ≤ 2^{-(3c + 7)}`, `(4 · 2^c + 1)^2 · 4 · adv ≤ 2^{-c}`.
(Note: printed Eq. (84) of [JacksonMiller2026] writes `2^{-c} · 2^2 / (2^{c+2} + 1)^2`, multiplying
by `p_GS⁻¹ = 4` instead of dividing by it; `2^{-(3c + 7)}` is an exact sufficient condition for
every `c : ℕ`, since `(4 · 2^c + 1)^2 · 4 ≤ 128 · 4^c = 2^{2c + 7}` already at `c = 0`.) -/
theorem jm26_computational_threshold {c : ℕ} {adv : ℝ}
    (hadv : adv ≤ (2 : ℝ) ^ (-(3 * c + 7 : ℤ))) :
    (4 * (2 : ℝ) ^ c + 1) ^ 2 * 4 * adv ≤ (2 : ℝ) ^ (-(c : ℤ)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h2c : (1 : ℝ) ≤ (2 : ℝ) ^ c := one_le_pow₀ (by norm_num)
  have hsq : (4 * (2 : ℝ) ^ c + 1) ^ 2 * 4 ≤ (2 : ℝ) ^ (2 * c + 7 : ℤ) := by
    have hpow_eq : (2 : ℝ) ^ (2 * c + 7 : ℤ) = 128 * ((2 : ℝ) ^ c) ^ 2 := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℤ) by norm_num,
        ← zpow_natCast (2 : ℝ) c, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ h2.ne']
      congr 1; push_cast; ring
    rw [hpow_eq]
    nlinarith
  calc (4 * (2 : ℝ) ^ c + 1) ^ 2 * 4 * adv
      ≤ (4 * (2 : ℝ) ^ c + 1) ^ 2 * 4 * (2 : ℝ) ^ (-(3 * c + 7 : ℤ)) :=
        mul_le_mul_of_nonneg_left hadv (by positivity)
    _ ≤ (2 : ℝ) ^ (2 * c + 7 : ℤ) * (2 : ℝ) ^ (-(3 * c + 7 : ℤ)) :=
        mul_le_mul_of_nonneg_right hsq (zpow_nonneg h2.le _)
    _ = (2 : ℝ) ^ (-(c : ℤ)) := by
        rw [← zpow_add₀ h2.ne']
        congr 1; ring

end ComputationalThreshold

/-! ### Quantitative Non-Vacuity Witnesses -/

/-- Concrete `n = 1, q = 7` canonical `NTRUTrapdoor` `(f, g, F, G) = (2, 3, 1, 5)` (`fInv = 4`,
`publicKey = 5 mod 7`) verifying `signingRelation_zero_iff_exists_coords`, `coords_unique`,
`verify_eq_true_iff_exists_risis`, and `exists_nonzero_coords_of_verify_collision` on two distinct
accepted signatures `s₂ = 0` and `s₂' = -2` at target `c = 0`, alongside `c = 0`, SL1 (`c = 64`),
and SL4/5 (`c = 128`) computational-threshold witnesses. -/
private example :
    let P : VerificationParams := ⟨1, 7, 100, by decide⟩
    let cMod (k : ZMod 7) : Polynomial P := Negacyclic.ofCoeffs (fun _ => k)
    ∃ T : NTRUTrapdoor P,
      T.publicKey = cMod 5 ∧
      (∀ a b, T.latticeVec a b = T.latticeVec (Negacyclic.ofCoeffs (fun _ => 1)) 0 →
        a = Negacyclic.ofCoeffs (fun _ => 1) ∧ b = 0) ∧
      verify P T.publicKey 0 (fun _ => 0) = true ∧
      verify P T.publicKey 0 (fun _ => -2) = true ∧
      (∃ a b : Negacyclic ℤ P.n, (a ≠ 0 ∨ b ≠ 0) ∧
        T.latticeVec a b =
          (reconstructFirst P T.publicKey 0 (fun _ => 0) -
            reconstructFirst P T.publicKey 0 (fun _ => -2),
            (fun _ => (0 : ℤ)) - (fun _ => (-2 : ℤ)))) ∧
      (4 * (2 : ℝ) ^ (0 : ℕ) + 1) ^ 2 * 4 * (2 : ℝ) ^ (-(7 : ℤ)) ≤ (2 : ℝ) ^ (-(0 : ℤ)) ∧
      (4 * (2 : ℝ) ^ (64 : ℕ) + 1) ^ 2 * 4 * (2 : ℝ) ^ (-(199 : ℤ)) ≤ (2 : ℝ) ^ (-(64 : ℤ)) ∧
      (4 * (2 : ℝ) ^ (128 : ℕ) + 1) ^ 2 * 4 * (2 : ℝ) ^ (-(391 : ℤ)) ≤ (2 : ℝ) ^ (-(128 : ℤ)) := by
  intro P cMod
  let cInt (k : ℤ) : Negacyclic ℤ P.n := Negacyclic.ofCoeffs (fun _ => k)
  let T : NTRUTrapdoor P :=
    { f := cInt 2
      g := cInt 3
      F := cInt 1
      G := cInt 5
      fInv := cMod 4
      f_mul_fInv := by
        ext i
        fin_cases i
        decide
      ntru_eq := by
        ext i
        fin_cases i
        decide }
  have hpk : T.publicKey = cMod 5 := by
    ext i
    fin_cases i
    decide
  have hpair : T.latticeVec (cInt 1) 0 = (fun _ => 3, fun _ => -2) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      rfl
    · fin_cases i
      rfl
  have hpair0 : T.latticeVec 0 0 = (fun _ => 0, fun _ => 0) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      rfl
    · fin_cases i
      rfl
  have hv0 : verify P T.publicKey 0 (fun _ => 0) = true :=
    (verify_eq_true_iff_exists_risis P T.publicKey 0 (fun _ => 0)).mpr
      ⟨fun _ => 0, (T.signingRelation_zero_iff_exists_coords _ _).mpr ⟨0, 0, hpair0⟩, by decide⟩
  have hv2 : verify P T.publicKey 0 (fun _ => -2) = true :=
    (verify_eq_true_iff_exists_risis P T.publicKey 0 (fun _ => -2)).mpr
      ⟨fun _ => 3, (T.signingRelation_zero_iff_exists_coords _ _).mpr ⟨cInt 1, 0, hpair⟩, by decide⟩
  have hne : (fun _ : Fin P.n => (0 : ℤ)) ≠ (fun _ => -2) := fun h => by
    have := congrFun h ⟨0, by decide⟩
    norm_num at this
  obtain ⟨a, b, hnz, hab, _⟩ := T.exists_nonzero_coords_of_verify_collision hne hv0 hv2
  exact ⟨T, hpk, fun _ _ h => T.coords_unique h, hv0, hv2, ⟨a, b, hnz, hab⟩,
    jm26_computational_threshold (c := 0) le_rfl,
    jm26_computational_threshold (c := 64) le_rfl,
    jm26_computational_threshold (c := 128) le_rfl⟩

private theorem toReal_uniformOfFintype_fin4 (s : Set (Fin 4)) [DecidablePred (· ∈ s)] :
    ((PMF.uniformOfFintype (Fin 4)).toOuterMeasure s).toReal =
      ((if (0 : Fin 4) ∈ s then (1 : ℝ) else 0) + (if (1 : Fin 4) ∈ s then 1 else 0) +
        (if (2 : Fin 4) ∈ s then 1 else 0) + (if (3 : Fin 4) ∈ s then 1 else 0)) / 4 := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fin.sum_univ_four]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  split_ifs <;> ring

/-- Concrete `n = 1, q = 7` joint `(pk, sk)` good-key witness on three canonical `NTRUTrapdoor P`
values `(T₁, T₂, T₃)` where `T₁` and `T₂` share `publicKey = 4 mod 7` while `T₃` has
`publicKey = 5 mod 7`, and `Good_sk` bounds the secret trapdoor norm `‖(f, g)‖² ≤ 20`. Under
weights `(1/2, 1/4, 1/4)` on `(T₁, T₂, T₃)`, `Good_sk` depends nontrivially on `sk` (not expressible
as a preimage of any public-key event), `Pr[keyGen, Good_sk] = 3/4`, unconditional
`Pr[h = 4] = 3/4`, conditioned `Pr[h = 4 | Good_sk] = 2/3`, and
`falcon_qrom_keyPairConditioned_unconditional_le` applies directly over the infinite type
`SK = NTRUTrapdoor P`. -/
private example :
    let P : VerificationParams := ⟨1, 7, 100, by decide⟩
    let cMod (k : ZMod 7) : Polynomial P := Negacyclic.ofCoeffs (fun _ => k)
    let Good_sk : Set (Polynomial P × NTRUTrapdoor P) :=
      {kp | pairSquaredNorm P kp.2.f.coeffs kp.2.g.coeffs ≤ 20}
    ∃ (T₁ T₂ T₃ : NTRUTrapdoor P),
      T₁.publicKey = cMod 4 ∧ T₂.publicKey = cMod 4 ∧ T₃.publicKey = cMod 5 ∧
      (¬ ∃ GoodPK : Set (Polynomial P), Good_sk = Prod.fst ⁻¹' GoodPK) ∧
      let draw : Fin 4 → Polynomial P × NTRUTrapdoor P
        | 0 => (T₁.publicKey, T₁)
        | 1 => (T₁.publicKey, T₁)
        | 2 => (T₂.publicKey, T₂)
        | 3 => (T₃.publicKey, T₃)
      let keyGen : PMF (Polynomial P × NTRUTrapdoor P) := (PMF.uniformOfFintype (Fin 4)).map draw
      ∃ (hgood : ∃ kp ∈ Good_sk, kp ∈ keyGen.support),
        Pr[keyGen, Good_sk] = (3 / 4 : ℝ) ∧
        ((keyGen.map Prod.fst) (cMod 4)).toReal = (3 / 4 : ℝ) ∧
        (((keyGen.filter Good_sk hgood).map Prod.fst) (cMod 4)).toReal = (2 / 3 : ℝ) ∧
        ∀ (A : Polynomial P → QuantumOracleAlg Unit (Polynomial P) Unit)
          (hinit : ∀ h, ‖(A h).init‖ ≤ 1)
          (outX : Polynomial P → Unit × Polynomial P × Unit → Unit)
          (outSig : Polynomial P → Unit × Polynomial P × Unit → IntegerPolynomial P),
          (∀ kp ∈ Good_sk, kp ∈ keyGen.support → (A kp.1).queries ≤ 0) →
          let simGame (h : Polynomial P) : Game :=
            trapdoorMRSimGame addStep (A h) (hinit h) (outX h) (outSig h)
              (fun _ c s₂ => verify P h c s₂) (PMF.uniformOfFintype (Polynomial P))
          Pr[((keyGen.filter Good_sk hgood).map Prod.fst).bind fun h =>
              mrRealGame addStep (A h) (hinit h) (outX h) (outSig h)
                (fun _ c s₂ => verify P h c s₂)] ≤
            (4 / 3 : ℝ) *
              (Pr[(PMF.uniformOfFintype (Polynomial P)).bind simGame] +
                (Adv[(keyGen.map Prod.fst).bind simGame,
                  (PMF.uniformOfFintype (Polynomial P)).bind simGame] : ℝ)) := by
  classical
  intro P cMod Good_sk
  let cInt (k : ℤ) : Negacyclic ℤ P.n := Negacyclic.ofCoeffs fun _ => k
  let mkT (f g F G : ℤ) (hf : (reduceHom P (cInt f) * cMod 4).coeffs 0 = 1)
      (heq : (cInt f * cInt G - cInt g * cInt F).coeffs 0 = (P.q : Negacyclic ℤ P.n).coeffs 0) :
      NTRUTrapdoor P := ⟨cInt f, cInt g, cInt F, cInt G, cMod 4,
    Negacyclic.ext (funext fun i => Subsingleton.elim i 0 ▸ hf),
    Negacyclic.ext (funext fun i => Subsingleton.elim i 0 ▸ heq)⟩
  let T₁ := mkT 2 1 1 4 (by decide) (by decide)
  let T₂ := mkT 9 1 2 1 (by decide) (by decide)
  let T₃ := mkT 2 3 1 5 (by decide) (by decide)
  have hpk (T : NTRUTrapdoor P) (k : ZMod 7) (h : T.publicKey.coeffs 0 = k) :
      T.publicKey = cMod k := Negacyclic.ext (funext fun i => Subsingleton.elim i 0 ▸ h)
  have hpk₁ : T₁.publicKey = cMod 4 := hpk T₁ 4 (by decide)
  have hpk₂ : T₂.publicKey = cMod 4 := hpk T₂ 4 (by decide)
  have hpk₃ : T₃.publicKey = cMod 5 := hpk T₃ 5 (by decide)
  let ok (T : NTRUTrapdoor P) := pairSquaredNorm P T.f.coeffs T.g.coeffs ≤ 20
  have hG₁ : ∀ h, (h, T₁) ∈ Good_sk := fun _ => (by decide : ok T₁)
  have hG₂ : ∀ h, (h, T₂) ∉ Good_sk := fun _ => (by decide : ¬ ok T₂)
  have hG₃ : ∀ h, (h, T₃) ∈ Good_sk := fun _ => (by decide : ok T₃)
  have hsep : ¬ ∃ GoodPK : Set (Polynomial P), Good_sk = Prod.fst ⁻¹' GoodPK := by
    rintro ⟨GoodPK, hEq⟩
    exact (show cMod 4 ∉ GoodPK by simpa [hEq] using hG₂ (cMod 4))
      (by simpa [hEq] using hG₁ (cMod 4))
  let draw : Fin 4 → Polynomial P × NTRUTrapdoor P
    | 0 => (T₁.publicKey, T₁) | 1 => (T₁.publicKey, T₁)
    | 2 => (T₂.publicKey, T₂) | 3 => (T₃.publicKey, T₃)
  let keyGen : PMF (Polynomial P × NTRUTrapdoor P) := (PMF.uniformOfFintype (Fin 4)).map draw
  have hgood : ∃ kp ∈ Good_sk, kp ∈ keyGen.support :=
    ⟨(T₁.publicKey, T₁), hG₁ _, (PMF.mem_support_map_iff _ _ _).mpr ⟨0, by simp, rfl⟩⟩
  have hPrGood : Pr[keyGen, Good_sk] = (3 / 4 : ℝ) := by
    rw [show Pr[keyGen, Good_sk] = (keyGen.toOuterMeasure Good_sk).toReal from rfl,
      PMF.toOuterMeasure_map_apply, toReal_uniformOfFintype_fin4]
    simp only [Set.mem_preimage, draw, hG₁, hG₂, hG₃, ↓reduceIte]
    norm_num
  have hne54 : cMod 5 ≠ cMod 4 := fun h => absurd (congrArg (·.coeffs 0) h) (by decide)
  have hUncond : ((keyGen.map Prod.fst) (cMod 4)).toReal = (3 / 4 : ℝ) := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_map_apply, toReal_uniformOfFintype_fin4]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, draw, hpk₁, hpk₂, hpk₃, hne54, ↓reduceIte]
    norm_num
  have hCond : (((keyGen.filter Good_sk hgood).map Prod.fst) (cMod 4)).toReal = (2 / 3 : ℝ) := by
    have hmul : (((keyGen.filter Good_sk hgood).map Prod.fst) (cMod 4) *
        keyGen.toOuterMeasure Good_sk).toReal = (1 / 2 : ℝ) := by
      rw [← PMF.toOuterMeasure_apply_singleton _ (cMod 4), PMF.toOuterMeasure_map_apply,
        Cslib.Probability.PMF.toOuterMeasure_filter_mul_eq_inter,
        PMF.toOuterMeasure_map_apply, toReal_uniformOfFintype_fin4]
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff, draw, hG₁, hG₂,
        hpk₁, hpk₂, hpk₃, hne54, and_true, and_false, ↓reduceIte]
      norm_num
    rw [ENNReal.toReal_mul, show (keyGen.toOuterMeasure Good_sk).toReal = _ from hPrGood] at hmul
    linarith
  refine ⟨T₁, T₂, T₃, hpk₁, hpk₂, hpk₃, hsep, hgood, hPrGood, hUncond, hCond,
    fun A hinit outX outSig hq => ?_⟩
  simpa only [hPrGood, NNReal.coe_zero, Real.sqrt_zero, mul_zero, add_zero, Nat.mul_zero,
    zero_add, Nat.cast_one, one_pow, one_mul, show ((3 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num] using
    falcon_qrom_keyPairConditioned_unconditional_le P keyGen Good_sk hgood A hinit hq outX outSig
      (fun _ => PMF.uniformOfFintype (Polynomial P)) (fun _ _ _ => CloseTo.refl _)

end Cslib.Crypto.Falcon.QROM
