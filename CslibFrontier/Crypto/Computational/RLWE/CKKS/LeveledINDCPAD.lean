/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging
import CslibFrontier.Foundations.Data.List.Forall2
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noise-Flooded IND-CPA^D Simulation Bound for Leveled CKKS

Lifts the fresh-encryption, symmetric-key noise-flooding instantiation in
`CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean` (`PK = Unit`, `Op = Empty`)
to a leveled, evaluation-key-bearing CKKS scheme ([CheonKimKimSong2017]) supporting addition,
subtraction, plaintext-constant multiplication, relinearized multiplication, level-down
rescaling, and Galois-automorphism rotation (`τ_5`, giving cyclic 1-slot rotation when `m ≥ 1`),
following the noise-flooding `IND-CPA^D` analysis approach of [LiMicciancio2021]:

1. **Parameters, keys, operations, and budget-tracked messages** (`LeveledFloodParams`,
   `LeveledEvalKeys`, `LeveledOp`, `TrackedMeta`, `AdmissibleMsg`, `LeveledCt`, `polyNormInf`,
   `freshMeta`, `admissibleMeta`, `rawStepMeta`, `stepMeta`, `evalPlain`, `evalCt`): computable
   metadata and plaintext semantics tracking level `ℓ ∈ Fin (L + 1)`, coefficientwise `ℓ_∞`
   message bound `msgBd`, and coefficientwise `ℓ_∞` phase error bound `errBd`, rejecting
   arity/level mismatches, level-`0` rescaling, error-budget overflow (`errBd > maxErrBd`), and
   modulus wrap-around (`2 * (msgBd + errBd) ≥ moduli level`) with `none`, reusing
   `Cslib.Crypto.RLWE.roundScalePoly` for rescaling.
2. **Leveled noise-flooded scheme and tracked invariants** (`ckksLeveledFloodedScheme`,
   `ckksLeveledIdealDec`, `ValidEvalKeys`, `ValidPair`): exposed `ApproxHEScheme` carrying
   per-level relinearization (`s ^ 2 → s`) and rotation (`τ_5(s) → s`) keys in `PK`, sampling
   key-switching keys independently conditional on `s` via `Cslib.Crypto.RLWE.kskLaw` and
   `Cslib.Probability.PMF.pi` (drawing both fresh and key-switching errors from `errorIntLaw`), and
   decrypting via `ckksFloodedDecComp` (returning `none` on rejected `none` ciphertexts).
   `ValidEvalKeys` and `ValidPair` are public and exposed so external clients can unfold the scheme
   and chain fresh encryptions through `evalCt` into `ckksLeveledFlooded_dec_error_le`.
3. **Invariant preservation, simulation bound, and paired approximate correctness**
   (`mulRelin_phase_coeff_error_le`, `rescale_roundScalePoly_phase_error_le`, `validPair_eval`,
   `indCPADAdvantage_ckksLeveledFlooded_le`, `ckksLeveledFlooded_dec_error_le`):
   for any `q_D`-decryption-query adversary `A`, the two-world `IND-CPA^D` advantage is bounded by
   `indCPADSimAdvantage + 2 * q_D * (2 ^ m * maxErrBd / (2 * smudgeBd + 1))`, paired with
   coefficientwise (`≤ errBd + smudgeBd`) and complex-slot `CKKS.decode`
   (`≤ 2 ^ m * (errBd + smudgeBd) / Δ`) approximate-correctness bounds across fresh encryptions and
   all supported homomorphic operation chains (relying on `centerLiftPoly` mapping into
   `(-q / 2, q / 2]` for `q > 0`).

## Scope

* This module establishes a concrete statistical-simulation step
  `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` (matching `indCPADSimGame_eq_indCPAGame_toPassiveAdversary`
  in `CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean`), not an end-to-end
  computational `IND-CPA^D` security theorem. Turning this inequality into a computational bound
  requires three things not proved here:
  1. Restricting `Enc(m₀, m₁)` queries to equal public metadata (both `some` with
     `x₀.info = x₁.info`, i.e., identical `level`, `msgBd`, and `errBd`, or both `none`). Because
     `ApproxHEScheme` fixes a single message type `M = Option (AdmissibleMsg P)` and
     `INDCPADAdversary` places no restriction on `Enc(m₀, m₁)`, while `enc` returns `none` on
     `none` and `some ⟨x.info, …⟩` (exposing `x.info` in the clear) on `some x`, an unrestricted
     adversary querying `Enc(none, some x)` or `Enc(some x₀, some x₁)` with `x₀.info ≠ x₁.info`
     achieves `indCPADAdvantage = indCPADSimAdvantage = 1` with `0` decryption queries (making the
     inequality hold trivially as `1 ≤ 1 + …`). Contrast `ckksFloodedFreshScheme`, whose messages
     carry no metadata or `Option` tag because `Op = Empty`.
  2. An `IsOraclePPT` witness for `toPassiveAdversary` (since `INDCPADAdversary` is an unbounded
     `ProbOracleComp` adversary).
  3. Circular/KDM and RLWE security assumptions for the relinearization and rotation keys `rlk`
     and `rk` and fresh ciphertexts to bound `indCPADSimAdvantage`.
* `evalPlain` and `evalCt` share the computable budget- and no-wrap-gated transition `stepMeta`,
  rejecting invalid arities, level mismatches, level-`0` rescaling, budget overflows, and
  wrap-around with `none`. `dec` outputs un-decoded integer polynomials
  `Option (Negacyclic ℤ (2 ^ m))` (paired with complex-slot `CKKS.decode` error bounds in
  `ckksLeveledFlooded_dec_error_le`).
* Fresh encryption in `ckksLeveledFloodedScheme` is symmetric-key (`PK` holds only evaluation keys
  `rlk`/`rk`, with no encryption public key) and works on any `some x` of type
  `Option (AdmissibleMsg P)` (since `AdmissibleMsg P` certifies `P.freshErrBd ≤ x.info.errBd`,
  `x.info.errBd ≤ P.maxErrBd`, `2 * (x.info.msgBd + x.info.errBd) < P.moduli x.info.level`, and
  `‖x.poly‖_∞ ≤ x.info.msgBd`); canonical fresh inputs use `freshMeta P` at top level `Fin.last L`.
  `P.moduli` is not required to be monotone; `m = 0` gives `Fin 0` complex slots, and `m = 1` gives
  a single slot on which `τ_5` is the identity.
* **Global-budget precision-regime constraint:** because `mulRelin` is exposed separately from
  `rescale` and gated against one global `P.maxErrBd`, while `dec` adds one global `P.smudgeBd`
  regardless of level or scale, whenever `P.freshErrBd ≥ 1`, `q_D ≥ 1`, admissible `u₁, u₂` satisfy
  `stepMeta P .mulRelin [u₁, u₂] = some u_mul`, and the simulation slack satisfies
  `2 * q_D * (2 ^ m * P.maxErrBd) / (2 * P.smudgeBd + 1) < 1`, we have
  `P.smudgeBd > max u₁.msgBd u₂.msgBd` (and `P.smudgeBd > u_rs.msgBd` for any constant-scale
  rescaling `q ≥ M * q'` with `M = u₁.msgBd = u₂.msgBd`). Scaling the smudging radius by public
  `info.errBd` or fusing `mulRescale` is left out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.LeveledFloodParams`, `Cslib.Crypto.RLWE.CKKS.LeveledEvalKeys`,
  `Cslib.Crypto.RLWE.CKKS.LeveledOp`: leveled CKKS parameters, per-level evaluation keys, and
  supported homomorphic operations.
* `Cslib.Crypto.RLWE.CKKS.TrackedMeta`, `Cslib.Crypto.RLWE.CKKS.AdmissibleMsg`,
  `Cslib.Crypto.RLWE.CKKS.LeveledCt`: public level/budget metadata, bound-certified messages, and
  metadata-tagged ciphertexts.
* `Cslib.Crypto.RLWE.CKKS.polyNormInf`, `Cslib.Crypto.RLWE.CKKS.freshMeta`,
  `Cslib.Crypto.RLWE.CKKS.admissibleMeta`, `Cslib.Crypto.RLWE.CKKS.rawStepMeta`,
  `Cslib.Crypto.RLWE.CKKS.stepMeta`, `Cslib.Crypto.RLWE.CKKS.stepMeta_some_iff`,
  `Cslib.Crypto.RLWE.CKKS.evalPlain`, `Cslib.Crypto.RLWE.CKKS.evalCt`: computable budget
  tracking (with `@[simp]` characterization `stepMeta_some_iff`) and leveled evaluation.
* `Cslib.Crypto.RLWE.CKKS.ckksLeveledFloodedScheme`,
  `Cslib.Crypto.RLWE.CKKS.ckksLeveledIdealDec`, `Cslib.Crypto.RLWE.CKKS.ValidEvalKeys`,
  `Cslib.Crypto.RLWE.CKKS.ValidPair`: exposed leveled noise-flooded CKKS `ApproxHEScheme`,
  plaintext-only decryption simulator, and public evaluation-key / ciphertext-message invariants.

## Main results

* `Cslib.Crypto.RLWE.CKKS.mulRelin_phase_coeff_error_le`,
  `Cslib.Crypto.RLWE.CKKS.rescale_roundScalePoly_phase_error_le`: standalone coefficientwise
  phase error bounds for `mulRelin` and `CKKS.rescale` against `roundScalePoly`.
* `Cslib.Crypto.RLWE.CKKS.validPair_eval`: preservation of `ValidPair` across all supported
  homomorphic operations.
* `Cslib.Crypto.RLWE.CKKS.indCPADAdvantage_ckksLeveledFlooded_le`: concrete noise-flooding
  `IND-CPA^D` statistical-simulation bound for leveled, evaluation-key-bearing CKKS.
* `Cslib.Crypto.RLWE.CKKS.ckksLeveledFlooded_dec_error_le`: paired coefficientwise and
  complex-slot `CKKS.decode` approximate-correctness bounds for any tracked ciphertext/message
  pair produced by fresh encryption and homomorphic evaluation chains.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021, LNCS, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Crypto.RLWE.ThresholdFHE Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### 1. Parameters, Evaluation Keys, Operations, and Budget Tracking -/

/-- Parameters for a leveled noise-flooded CKKS scheme over `Negacyclic ℤ (2 ^ m)` with `L + 1`
modulus levels `0, 1, …, L`. -/
structure LeveledFloodParams (m L : ℕ) where
  /-- Ciphertext modulus at each level `ℓ ∈ Fin (L + 1)`. -/
  moduli : Fin (L + 1) → ℕ
  /-- Positivity of every level modulus. -/
  moduli_pos : ∀ ℓ : Fin (L + 1), 0 < moduli ℓ
  /-- Base exponent `b` of the `2 ^ b` key-switching gadget. -/
  b : ℕ
  /-- Number of gadget digits used at every level. -/
  ksLen : ℕ
  /-- Gadget completeness `moduli ℓ ≤ 2 ^ (ksLen * b)` at every level. -/
  q_le_gadget : ∀ ℓ : Fin (L + 1), moduli ℓ ≤ 2 ^ (ksLen * b)
  /-- Coefficientwise `ℓ_∞` bound on the integer secret key polynomial `s`. -/
  secretBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on fresh encryption error polynomials. -/
  freshErrBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on key-switching key error polynomials. -/
  kskBd : ℕ
  /-- Coefficientwise `ℓ_∞` bound on canonical fresh plaintext polynomials. -/
  freshMsgBd : ℕ
  /-- Maximum admissible tracked ciphertext error bound before evaluation rejects with `none`. -/
  maxErrBd : ℕ
  /-- Uniform box smudging radius applied during flooded decryption. -/
  smudgeBd : ℕ

/-- Per-level relinearization (`s ^ 2 → s`) and Galois-automorphism rotation (`τ_5(s) → s`,
giving cyclic 1-slot rotation when `m ≥ 1`) evaluation keys. -/
structure LeveledEvalKeys (d L ksLen : ℕ) (moduli : Fin (L + 1) → ℕ) where
  /-- Per-level relinearization key switching `s ^ 2` to `s`. -/
  rlk : ∀ ℓ : Fin (L + 1), KeySwitchKey d (moduli ℓ) ksLen
  /-- Per-level rotation key switching `τ_5(s)` to `s`. -/
  rk : ∀ ℓ : Fin (L + 1), KeySwitchKey d (moduli ℓ) ksLen

/-- Homomorphic operations supported by the leveled CKKS scheme. -/
inductive LeveledOp (d : ℕ) : Type
  /-- Homomorphic addition of two ciphertexts at the same level. -/
  | add
  /-- Homomorphic subtraction of two ciphertexts at the same level. -/
  | sub
  /-- Homomorphic multiplication with relinearization at the same level. -/
  | mulRelin
  /-- Level-down rescaling from level `ℓ + 1` to level `ℓ`. -/
  | rescale
  /-- Galois-automorphism rotation (`τ_5`, cyclic 1-slot rotation when `m ≥ 1`). -/
  | rotate
  /-- Multiplication by a public integer polynomial constant `c`. -/
  | mulConst (c : Negacyclic ℤ d)

/-- Public level and `ℓ_∞` magnitude/error budget metadata attached to a tracked message or
ciphertext. -/
structure TrackedMeta (L : ℕ) where
  /-- Current modulus level `ℓ ∈ Fin (L + 1)`. -/
  level : Fin (L + 1)
  /-- Coefficientwise `ℓ_∞` upper bound on the underlying integer plaintext polynomial. -/
  msgBd : ℕ
  /-- Coefficientwise `ℓ_∞` upper bound on the underlying integer phase error polynomial. -/
  errBd : ℕ
  deriving DecidableEq

/-- Canonical top-level metadata for a fresh encryption: level `Fin.last L`, plaintext bound
`P.freshMsgBd`, and error bound `P.freshErrBd`. -/
@[expose] def freshMeta {m L : ℕ} (P : LeveledFloodParams m L) : TrackedMeta L :=
  ⟨Fin.last L, P.freshMsgBd, P.freshErrBd⟩

/-- Check that metadata respects `P.freshErrBd ≤ errBd ≤ P.maxErrBd` and has no wrap-around modulo
`P.moduli info.level`. -/
@[expose] def admissibleMeta {m L : ℕ} (P : LeveledFloodParams m L) (info : TrackedMeta L) :
    Bool :=
  decide (P.freshErrBd ≤ info.errBd ∧ info.errBd ≤ P.maxErrBd ∧
    2 * (info.msgBd + info.errBd) < P.moduli info.level)

/-- A plaintext polynomial certified to match its admissible level and `ℓ_∞` budget metadata. -/
structure AdmissibleMsg {m L : ℕ} (P : LeveledFloodParams m L) where
  /-- Public level and `ℓ_∞` message/error metadata. -/
  info : TrackedMeta L
  /-- Underlying integer negacyclic plaintext polynomial. -/
  poly : Negacyclic ℤ (2 ^ m)
  /-- Coefficientwise `ℓ_∞` bound matching `info.msgBd`. -/
  bound : ∀ i : Fin (2 ^ m), |poly.coeffs i| ≤ (info.msgBd : ℤ)
  /-- Error-budget and no-wrap admissibility guard. -/
  admissible : admissibleMeta P info = true

instance {m L : ℕ} {P : LeveledFloodParams m L} : DecidableEq (AdmissibleMsg P) :=
  fun a b => decidable_of_iff (a.info = b.info ∧ a.poly = b.poly)
    ⟨fun ⟨hi, hp⟩ => by cases a; cases b; cases hi; cases hp; rfl,
     fun h => ⟨congrArg AdmissibleMsg.info h, congrArg AdmissibleMsg.poly h⟩⟩

/-- A leveled RLWE ciphertext tagged with its public level and budget metadata. -/
structure LeveledCt (d L : ℕ) (moduli : Fin (L + 1) → ℕ) where
  /-- Public level and `ℓ_∞` message/error metadata. -/
  info : TrackedMeta L
  /-- RLWE ciphertext over `Negacyclic (ZMod (moduli info.level)) d`. -/
  ct : Ciphertext d (moduli info.level)

/-- Coefficientwise `ℓ_∞` norm of an integer negacyclic polynomial, computed in `ℕ`. -/
@[expose] def polyNormInf {d : ℕ} (p : Negacyclic ℤ d) : ℕ :=
  Finset.univ.sup fun i => (p.coeffs i).natAbs

/-- Metadata transition before budget and no-wrap gating. -/
@[expose] def rawStepMeta {m L : ℕ} (P : LeveledFloodParams m L)
    (op : LeveledOp (2 ^ m)) (inputs : List (TrackedMeta L)) : Option (TrackedMeta L) :=
  let d := 2 ^ m
  match op, inputs with
  | .add, [u₁, u₂] | .sub, [u₁, u₂] =>
      if u₁.level = u₂.level then
        some ⟨u₁.level, u₁.msgBd + u₂.msgBd, u₁.errBd + u₂.errBd⟩
      else none
  | .mulRelin, [u₁, u₂] =>
      if u₁.level = u₂.level then
        let ksBd := P.ksLen * d * (2 ^ P.b - 1) * P.kskBd
        some ⟨u₁.level, d * u₁.msgBd * u₂.msgBd,
          max P.freshErrBd
            (d * (u₁.msgBd * u₂.errBd + u₂.msgBd * u₁.errBd + u₁.errBd * u₂.errBd) + ksBd)⟩
      else none
  | .rescale, [u] =>
      if h : 0 < u.level.val then
        let ℓ : Fin (L + 1) := ⟨u.level.val - 1, by omega⟩
        let q := P.moduli u.level
        let q' := P.moduli ℓ
        some ⟨ℓ,
          (2 * q' * u.msgBd + q) / (2 * q),
          max P.freshErrBd ((2 * q' * u.errBd + q * (2 + d * P.secretBd)) / (2 * q))⟩
      else none
  | .rotate, [u] =>
      let ksBd := P.ksLen * d * (2 ^ P.b - 1) * P.kskBd
      some ⟨u.level, u.msgBd, u.errBd + ksBd⟩
  | .mulConst c, [u] =>
      let cBd := polyNormInf c
      some ⟨u.level, d * cBd * u.msgBd, max P.freshErrBd (d * cBd * u.errBd)⟩
  | _, _ => none

/-- Budget- and no-wrap-gated metadata transition for `LeveledOp`. -/
@[expose] def stepMeta {m L : ℕ} (P : LeveledFloodParams m L)
    (op : LeveledOp (2 ^ m)) (inputs : List (TrackedMeta L)) : Option (TrackedMeta L) :=
  (rawStepMeta P op inputs).filter (admissibleMeta P)

/-- Semantic characterization of `stepMeta P op us = some info`. -/
@[simp] theorem stepMeta_some_iff {m L : ℕ} {P : LeveledFloodParams m L}
    {op : LeveledOp (2 ^ m)} {us : List (TrackedMeta L)} {info : TrackedMeta L} :
    stepMeta P op us = some info ↔
      rawStepMeta P op us = some info ∧ admissibleMeta P info = true :=
  Option.filter_eq_some_iff

private theorem abs_polyNormInf_le {d : ℕ} (p : Negacyclic ℤ d) (i : Fin d) :
    |p.coeffs i| ≤ (polyNormInf p : ℤ) := by
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (Finset.le_sup (f := fun j => (p.coeffs j).natAbs) (Finset.mem_univ i))

private theorem abs_scale_real_le {q q' M : ℕ} {z : ℤ} (hz : |z| ≤ (M : ℤ)) :
    |((q' : ℝ) / (q : ℝ)) * (z : ℝ)| ≤ ((q' : ℝ) / (q : ℝ)) * (M : ℝ) := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz) (by positivity)

private theorem abs_roundScalePoly_sub_le {d q : ℕ} (hq : 0 < q) (q' : ℕ)
    (p : Negacyclic ℤ d) (i : Fin d) :
    |((roundScalePoly q' q p).coeffs i : ℝ) -
      ((q' : ℝ) / (q : ℝ)) * (p.coeffs i : ℝ)| ≤ 1 / 2 := by
  have herr : 2 * |(q : ℤ) * (roundScalePoly q' q p).coeffs i - (q' : ℤ) * p.coeffs i| ≤
      (q : ℤ) := by
    simpa only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] using two_mul_abs_roundScalePoly_error_le hq q' p i
  have herrR : 2 * |(q : ℝ) * ((roundScalePoly q' q p).coeffs i : ℝ) -
      (q' : ℝ) * (p.coeffs i : ℝ)| ≤ (q : ℝ) := by exact_mod_cast herr
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [show (q : ℝ) * ((roundScalePoly q' q p).coeffs i : ℝ) - (q' : ℝ) * (p.coeffs i : ℝ) =
      (q : ℝ) * (((roundScalePoly q' q p).coeffs i : ℝ) -
        ((q' : ℝ) / (q : ℝ)) * (p.coeffs i : ℝ)) by field_simp,
    abs_mul, abs_of_pos hqR] at herrR
  nlinarith

private theorem abs_int_le_ediv_of_real_bound {q num : ℕ} (hq : 0 < q) {z : ℤ}
    (h : |(z : ℝ)| ≤ (num : ℝ) / (2 * (q : ℝ))) :
    |z| ≤ ((num / (2 * q) : ℕ) : ℤ) := by
  have hmulR : (2 * (q : ℝ)) * |(z : ℝ)| ≤ (num : ℝ) :=
    (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hmulZ : |z| * (2 * (q : ℤ)) ≤ (num : ℤ) := by
    rw [mul_comm]
    exact_mod_cast hmulR
  exact ((Int.le_ediv_iff_mul_le (by omega)).mpr hmulZ).trans_eq (by push_cast; rfl)

private theorem abs_roundScalePoly_le {d q' q M : ℕ} (hq : 0 < q) {p : Negacyclic ℤ d}
    (hp : ∀ i, |p.coeffs i| ≤ (M : ℤ)) (i : Fin d) :
    |(roundScalePoly q' q p).coeffs i| ≤ (((2 * q' * M + q) / (2 * q) : ℕ) : ℤ) := by
  have herr := two_mul_abs_roundScalePoly_error_le hq q' p i
  simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at herr
  have htri := abs_sub_abs_le_abs_sub ((q : ℤ) * (roundScalePoly q' q p).coeffs i)
    ((q' : ℤ) * p.coeffs i)
  rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hq), abs_mul, abs_of_nonneg (Int.natCast_nonneg q')]
    at htri
  have hz : (q' : ℤ) * |p.coeffs i| ≤ (q' : ℤ) * (M : ℤ) :=
    mul_le_mul_of_nonneg_left (hp i) (Int.natCast_nonneg q')
  have hmul : |(roundScalePoly q' q p).coeffs i| * ((2 * q : ℕ) : ℤ) ≤
      ((2 * q' * M + q : ℕ) : ℤ) := by
    push_cast
    nlinarith
  exact ((Int.le_ediv_iff_mul_le (by omega)).mpr hmul).trans_eq (Int.natCast_ediv _ _).symm

/-- Plaintext semantics of a leveled CKKS operation on `Option`-wrapped admissible messages.
Returns `none` on `none` inputs, wrong arity, level mismatch, level-`0` rescaling, budget overflow,
or modulus wrap-around. -/
@[expose] def evalPlain {m L : ℕ} (P : LeveledFloodParams m L)
    (op : LeveledOp (2 ^ m)) (inputs : List (Option (AdmissibleMsg P))) :
    Option (AdmissibleMsg P) :=
  let mkPlain (op' : LeveledOp (2 ^ m)) (us : List (TrackedMeta L))
      (p : TrackedMeta L → Negacyclic ℤ (2 ^ m))
      (hp : ∀ info, rawStepMeta P op' us = some info →
        ∀ i : Fin (2 ^ m), |(p info).coeffs i| ≤ (info.msgBd : ℤ)) : Option (AdmissibleMsg P) :=
    match h : stepMeta P op' us with
    | some info =>
        have ⟨hr, hadm⟩ := stepMeta_some_iff.mp h
        some ⟨info, p info, hp info hr, hadm⟩
    | none => none
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      mkPlain .add [x₁.info, x₂.info] (fun _ => x₁.poly + x₂.poly) fun info hr i => by
        dsimp only [rawStepMeta] at hr
        split at hr
        · cases hr
          rw [Nat.cast_add, Negacyclic.coeffs_add, Pi.add_apply]
          exact (abs_add_le _ _).trans (add_le_add (x₁.bound i) (x₂.bound i))
        · cases hr
  | .sub, [some x₁, some x₂] =>
      mkPlain .sub [x₁.info, x₂.info] (fun _ => x₁.poly - x₂.poly) fun info hr i => by
        dsimp only [rawStepMeta] at hr
        split at hr
        · cases hr
          rw [Nat.cast_add, Negacyclic.coeffs_sub, Pi.sub_apply]
          exact (abs_sub _ _).trans (add_le_add (x₁.bound i) (x₂.bound i))
        · cases hr
  | .mulRelin, [some x₁, some x₂] =>
      mkPlain .mulRelin [x₁.info, x₂.info] (fun _ => x₁.poly * x₂.poly) fun info hr i => by
        dsimp only [rawStepMeta] at hr
        split at hr
        · cases hr
          exact Negacyclic.abs_mul_coeffs_le x₁.bound x₂.bound i
        · cases hr
  | .rescale, [some x] =>
      mkPlain .rescale [x.info]
        (fun info => roundScalePoly (P.moduli info.level) (P.moduli x.info.level) x.poly)
        fun info hr i => by
        dsimp only [rawStepMeta] at hr
        split at hr
        · cases hr
          exact abs_roundScalePoly_le (P.moduli_pos x.info.level) x.bound i
        · cases hr
  | .rotate, [some x] =>
      mkPlain .rotate [x.info] (fun _ => galoisAutomorph 5 odd_five x.poly) fun info hr i => by
        dsimp only [rawStepMeta] at hr
        cases hr
        exact abs_galoisAutomorph_le odd_five ((Nat.coprime_two_right.mpr odd_five).pow_right m)
          x.bound i
  | .mulConst c, [some x] =>
      mkPlain (.mulConst c) [x.info] (fun _ => c * x.poly) fun info hr i => by
        dsimp only [rawStepMeta] at hr
        cases hr
        exact Negacyclic.abs_mul_coeffs_le (abs_polyNormInf_le c) x.bound i
  | _, _ => none

/-- Homomorphic ciphertext evaluation under `pk`, applying the exact same `stepMeta` gate as
`evalPlain`. -/
@[expose] def evalCt {m L : ℕ} (P : LeveledFloodParams m L)
    (pk : LeveledEvalKeys (2 ^ m) L P.ksLen P.moduli)
    (op : LeveledOp (2 ^ m)) (inputs : List (Option (LeveledCt (2 ^ m) L P.moduli))) :
    Option (LeveledCt (2 ^ m) L P.moduli) :=
  match op, inputs with
  | .add, [some c₁, some c₂] =>
      match stepMeta P .add [c₁.info, c₂.info] with
      | some info =>
          if h₁ : c₁.info.level = info.level then
            if h₂ : c₂.info.level = info.level then
              some ⟨info, (h₁ ▸ c₁.ct) + (h₂ ▸ c₂.ct)⟩
            else none
          else none
      | none => none
  | .sub, [some c₁, some c₂] =>
      match stepMeta P .sub [c₁.info, c₂.info] with
      | some info =>
          if h₁ : c₁.info.level = info.level then
            if h₂ : c₂.info.level = info.level then
              some ⟨info, (h₁ ▸ c₁.ct) - (h₂ ▸ c₂.ct)⟩
            else none
          else none
      | none => none
  | .mulRelin, [some c₁, some c₂] =>
      match stepMeta P .mulRelin [c₁.info, c₂.info] with
      | some info =>
          if h₁ : c₁.info.level = info.level then
            if h₂ : c₂.info.level = info.level then
              some ⟨info, mulRelin P.b P.ksLen (pk.rlk info.level) (h₁ ▸ c₁.ct) (h₂ ▸ c₂.ct)⟩
            else none
          else none
      | none => none
  | .rescale, [some c] =>
      match stepMeta P .rescale [c.info] with
      | some info =>
          some ⟨info, CKKS.rescale (P.moduli c.info.level) (P.moduli info.level) c.ct⟩
      | none => none
  | .rotate, [some c] =>
      match stepMeta P .rotate [c.info] with
      | some info =>
          if h : c.info.level = info.level then
            some ⟨info, CKKS.rotate P.b P.ksLen (pk.rk info.level) (h ▸ c.ct)⟩
          else none
      | none => none
  | .mulConst c0, [some c] =>
      match stepMeta P (.mulConst c0) [c.info] with
      | some info =>
          if h : c.info.level = info.level then
            some ⟨info, Ciphertext.mulConst (castPoly c0) (h ▸ c.ct)⟩
          else none
      | none => none
  | _, _ => none

/-! ### 2. Scheme Definition and Decryption Simulator -/

/-- Leveled, evaluation-key-bearing noise-flooded CKKS `ApproxHEScheme` over
`Option (AdmissibleMsg P)`. Encryption `enc` is symmetric-key (`PK` holds only evaluation keys
`rlk`/`rk`, no encryption public key). Key generation samples `s ← secretLaw` and, conditional on
`s`, samples per-level relinearization (`s ^ 2 → s`) and rotation (`τ_5(s) → s`) keys independently
via `kskLaw` and `PMF.pi` with errors pushed forward from `errorIntLaw` (which also supplies fresh
errors). `P.moduli` need not be monotone; `m = 0` yields `Fin 0` complex slots and `m = 1` yields 1
slot where `τ_5` is the identity. -/
@[expose] noncomputable def ckksLeveledFloodedScheme {m L : ℕ} (P : LeveledFloodParams m L)
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    ApproxHEScheme (Option (AdmissibleMsg P)) (Option (LeveledCt (2 ^ m) L P.moduli))
      (LeveledEvalKeys (2 ^ m) L P.ksLen P.moduli) (Negacyclic ℤ (2 ^ m))
      (LeveledOp (2 ^ m)) (Option (Negacyclic ℤ (2 ^ m))) where
  keyGen :=
    letI : ∀ ℓ : Fin (L + 1), NeZero (P.moduli ℓ) := fun ℓ => ⟨(P.moduli_pos ℓ).ne'⟩
    secretLaw.bind fun s =>
      let rlkLaw := Cslib.Probability.PMF.pi fun ℓ : Fin (L + 1) =>
        let sℓ : Negacyclic (ZMod (P.moduli ℓ)) (2 ^ m) := castPoly s
        kskLaw P.ksLen P.b (errorIntLaw.map (castPoly (q := P.moduli ℓ))) sℓ (sℓ ^ 2)
      let rkLaw := Cslib.Probability.PMF.pi fun ℓ : Fin (L + 1) =>
        let sℓ : Negacyclic (ZMod (P.moduli ℓ)) (2 ^ m) := castPoly s
        kskLaw P.ksLen P.b (errorIntLaw.map (castPoly (q := P.moduli ℓ))) sℓ
          (galoisAutomorph 5 odd_five sℓ)
      (rlkLaw.bind fun rlk => rkLaw.map fun rk => LeveledEvalKeys.mk rlk rk).map fun pk =>
        ⟨pk, s⟩
  enc _ s msg :=
    match msg with
    | none => PMF.pure none
    | some x =>
        let _ : NeZero (P.moduli x.info.level) := ⟨(P.moduli_pos x.info.level).ne'⟩
        let sℓ : Negacyclic (ZMod (P.moduli x.info.level)) (2 ^ m) := castPoly s
        (PMF.uniformOfFintype (Negacyclic (ZMod (P.moduli x.info.level)) (2 ^ m))).bind fun a =>
          errorIntLaw.map fun e => some ⟨x.info, CKKS.encrypt sℓ a x.poly e⟩
  evalPlain := evalPlain P
  evalCt := evalCt P
  dec s ct :=
    match ct with
    | none => PMF.pure none
    | some lct => (ProbComp.eval (ckksFloodedDecComp P.smudgeBd (castPoly s) lct.ct)).map some

/-- Plaintext-only flooded decryption simulator for `ckksLeveledFloodedScheme`, returning `none`
on rejected `none` messages and sampling `ckksIdealDecComp P.smudgeBd` otherwise. -/
@[expose] noncomputable def ckksLeveledIdealDec {m L : ℕ} (P : LeveledFloodParams m L)
    (_pk : LeveledEvalKeys (2 ^ m) L P.ksLen P.moduli)
    (msg : Option (AdmissibleMsg P)) : PMF (Option (Negacyclic ℤ (2 ^ m))) :=
  match msg with
  | none => PMF.pure none
  | some x => (ProbComp.eval (ckksIdealDecComp P.smudgeBd ⟨x.poly, x.bound⟩)).map some

/-! ### 3. Tracked Invariant, Approximate Correctness, and IND-CPA^D Simulation Bound -/

/-- Well-formedness and `ℓ_∞` error-bound invariant for a secret key `s` and its per-level
relinearization and rotation evaluation keys `pk`. -/
@[expose] def ValidEvalKeys {m L : ℕ} (P : LeveledFloodParams m L)
    (pk : LeveledEvalKeys (2 ^ m) L P.ksLen P.moduli) (s : Negacyclic ℤ (2 ^ m)) : Prop :=
  (∀ i : Fin (2 ^ m), |s.coeffs i| ≤ (P.secretBd : ℤ)) ∧
  (∀ ℓ : Fin (L + 1), ∃ e_r : Fin P.ksLen → Negacyclic ℤ (2 ^ m),
    IsKSK P.b (castPoly s) (castPoly s ^ 2) (pk.rlk ℓ) e_r ∧
    ∀ j i, |(e_r j).coeffs i| ≤ (P.kskBd : ℤ)) ∧
  (∀ ℓ : Fin (L + 1), ∃ e_k : Fin P.ksLen → Negacyclic ℤ (2 ^ m),
    IsKSK P.b (castPoly s) (galoisAutomorph 5 odd_five (castPoly s)) (pk.rk ℓ) e_k ∧
    ∀ j i, |(e_k j).coeffs i| ≤ (P.kskBd : ℤ))

/-- Phase-error tracking invariant pairing an optional admissible message with an optional leveled
ciphertext under secret key `s`. -/
@[expose] def ValidPair {m L : ℕ} (P : LeveledFloodParams m L) (s : Negacyclic ℤ (2 ^ m))
    (msg : Option (AdmissibleMsg P)) (ct : Option (LeveledCt (2 ^ m) L P.moduli)) : Prop :=
  match msg, ct with
  | none, none => True
  | some x, some lct =>
      lct.info = x.info ∧
      ∃ e : Negacyclic ℤ (2 ^ m),
        lct.ct.phase (castPoly s) = castPoly (x.poly + e) ∧
        ∀ i : Fin (2 ^ m), |e.coeffs i| ≤ (x.info.errBd : ℤ)
  | some _, none => False
  | none, some _ => False

private theorem isKSK_of_mem_support {d q b ksLen kskBd : ℕ} [NeZero q]
    {errorIntLaw : PMF (Negacyclic ℤ d)}
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (kskBd : ℤ))
    {s target : Negacyclic (ZMod q) d} {ksk : KeySwitchKey d q ksLen}
    (hmem : ksk ∈ (kskLaw ksLen b (errorIntLaw.map (castPoly (q := q))) s target).support) :
    ∃ e : Fin ksLen → Negacyclic ℤ d, IsKSK b s target ksk e ∧
      ∀ j i, |(e j).coeffs i| ≤ (kskBd : ℤ) := by
  rw [kskLaw, PMF.mem_support_map_iff] at hmem
  obtain ⟨f, hf, rfl⟩ := hmem
  have hcoord : ∀ j, ∃ e ∈ errorIntLaw.support,
      (⟨(f j).1, (f j).2⟩ : Ciphertext d q).phase s =
        (2 ^ (j.val * b) : ZMod q) • target + castPoly e := fun j => by
    have hj := (mem_support_pi_iff _ f).mp hf j
    supp_cases hj with ⟨a, e', he', hfj⟩
    obtain ⟨e, he, rfl⟩ := he'
    refine ⟨e, he, ?_⟩
    rw [hfj]
    dsimp only [Ciphertext.phase]
    ring
  choose e he hph using hcoord
  exact ⟨e, hph, fun j i => hksk (e j) (he j) i⟩

private theorem validEvalKeys_of_mem_support {m L : ℕ} (P : LeveledFloodParams m L)
    {secretLaw errorIntLaw : PMF (Negacyclic ℤ (2 ^ m))}
    (hs : ∀ s ∈ secretLaw.support, ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ (P.secretBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ i : Fin (2 ^ m), |e.coeffs i| ≤ (P.kskBd : ℤ))
    {kp : KeyPair (LeveledEvalKeys (2 ^ m) L P.ksLen P.moduli) (Negacyclic ℤ (2 ^ m))}
    (hkp : kp ∈ (ckksLeveledFloodedScheme P secretLaw errorIntLaw).keyGen.support) :
    ValidEvalKeys P kp.pk kp.sk := by
  dsimp only [ckksLeveledFloodedScheme] at hkp
  supp_cases hkp with ⟨s, hs_mem, pk, hpk_mem, rfl⟩
  obtain ⟨rlk, hrlk_mem, rk, hrk_mem, rfl⟩ := hpk_mem
  let _ : ∀ ℓ : Fin (L + 1), NeZero (P.moduli ℓ) := fun ℓ => ⟨(P.moduli_pos ℓ).ne'⟩
  rw [mem_support_pi_iff] at hrlk_mem hrk_mem
  exact ⟨hs s hs_mem, fun ℓ => isKSK_of_mem_support hksk (hrlk_mem ℓ),
    fun ℓ => isKSK_of_mem_support hksk (hrk_mem ℓ)⟩

private theorem cast_ct_phase {d L : ℕ} {moduli : Fin (L + 1) → ℕ}
    {ℓ₁ ℓ₂ : Fin (L + 1)} (h : ℓ₁ = ℓ₂) (s : Negacyclic ℤ d)
    (ct : Ciphertext d (moduli ℓ₁)) (v : Negacyclic ℤ d)
    (hph : ct.phase (castPoly s) = castPoly v) :
    (h ▸ ct).phase (castPoly s) = castPoly v := by
  subst h; exact hph

private theorem validPair_sameLevel_bin {m L : ℕ} {P : LeveledFloodParams m L}
    {s : Negacyclic ℤ (2 ^ m)} {info : TrackedMeta L}
    {x₁ x₂ : AdmissibleMsg P} {c₁ c₂ : LeveledCt (2 ^ m) L P.moduli}
    {h₁ : c₁.info.level = info.level} {h₂ : c₂.info.level = info.level}
    {p : Negacyclic ℤ (2 ^ m)} {hp hadm}
    {f : Ciphertext (2 ^ m) (P.moduli info.level) → Ciphertext (2 ^ m) (P.moduli info.level) →
      Ciphertext (2 ^ m) (P.moduli info.level)}
    (hv₁ : ValidPair P s (some x₁) (some c₁)) (hv₂ : ValidPair P s (some x₂) (some c₂))
    (hbody : ∀ (a b : Ciphertext (2 ^ m) (P.moduli info.level)) (e₁ e₂ : Negacyclic ℤ (2 ^ m)),
      a.phase (castPoly s) = castPoly (x₁.poly + e₁) →
      b.phase (castPoly s) = castPoly (x₂.poly + e₂) →
      (∀ i, |e₁.coeffs i| ≤ (x₁.info.errBd : ℤ)) →
      (∀ i, |e₂.coeffs i| ≤ (x₂.info.errBd : ℤ)) →
      ∃ e, (f a b).phase (castPoly s) = castPoly (p + e) ∧
        ∀ i, |e.coeffs i| ≤ (info.errBd : ℤ)) :
    ValidPair P s (some ⟨info, p, hp, hadm⟩) (some ⟨info, f (h₁ ▸ c₁.ct) (h₂ ▸ c₂.ct)⟩) := by
  obtain ⟨_, e₁, hph₁, he₁⟩ := hv₁
  obtain ⟨_, e₂, hph₂, he₂⟩ := hv₂
  exact ⟨rfl, hbody _ _ e₁ e₂ (cast_ct_phase h₁ s _ _ hph₁) (cast_ct_phase h₂ s _ _ hph₂) he₁ he₂⟩

private theorem validPair_sameLevel_un {m L : ℕ} {P : LeveledFloodParams m L}
    {s : Negacyclic ℤ (2 ^ m)} {info : TrackedMeta L}
    {x : AdmissibleMsg P} {c : LeveledCt (2 ^ m) L P.moduli}
    {h : c.info.level = info.level} {p : Negacyclic ℤ (2 ^ m)} {hp hadm}
    {f : Ciphertext (2 ^ m) (P.moduli info.level) → Ciphertext (2 ^ m) (P.moduli info.level)}
    (hv : ValidPair P s (some x) (some c))
    (hbody : ∀ (a : Ciphertext (2 ^ m) (P.moduli info.level)) (e : Negacyclic ℤ (2 ^ m)),
      a.phase (castPoly s) = castPoly (x.poly + e) →
      (∀ i, |e.coeffs i| ≤ (x.info.errBd : ℤ)) →
      ∃ e', (f a).phase (castPoly s) = castPoly (p + e') ∧
        ∀ i, |e'.coeffs i| ≤ (info.errBd : ℤ)) :
    ValidPair P s (some ⟨info, p, hp, hadm⟩) (some ⟨info, f (h ▸ c.ct)⟩) := by
  obtain ⟨_, e, hph, he⟩ := hv
  exact ⟨rfl, hbody _ e (cast_ct_phase h s _ _ hph) he⟩

/-- Standalone coefficientwise phase-error bound for `mulRelin` given bounded integer plaintexts
`p₁, p₂`, bounded phase errors `e₁, e₂`, and a bounded relinearization key `rlk`. -/
theorem mulRelin_phase_coeff_error_le {d b ksLen kskBd q M₁ M₂ E₁ E₂ : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ksLen * b)) (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q ksLen)
    (e_r : Fin ksLen → Negacyclic ℤ d) (hrlk : IsKSK b (castPoly s) (castPoly s ^ 2) rlk e_r)
    (hre : ∀ j i, |(e_r j).coeffs i| ≤ (kskBd : ℤ)) {a ct_b : Ciphertext d q}
    {p₁ p₂ e₁ e₂ : Negacyclic ℤ d} (hp₁ : a.phase (castPoly s) = castPoly (p₁ + e₁))
    (hp₂ : ct_b.phase (castPoly s) = castPoly (p₂ + e₂))
    (hm₁ : ∀ i, |p₁.coeffs i| ≤ (M₁ : ℤ)) (hm₂ : ∀ i, |p₂.coeffs i| ≤ (M₂ : ℤ))
    (he₁ : ∀ i, |e₁.coeffs i| ≤ (E₁ : ℤ)) (he₂ : ∀ i, |e₂.coeffs i| ≤ (E₂ : ℤ)) :
    ∃ e, (mulRelin b ksLen rlk a ct_b).phase (castPoly s) = castPoly (p₁ * p₂ + e) ∧
      ∀ i, |e.coeffs i| ≤ ((d * (M₁ * E₂ + M₂ * E₁ + E₁ * E₂) +
        ksLen * d * (2 ^ b - 1) * kskBd : ℕ) : ℤ) := by
  obtain ⟨hph, hbd⟩ := relin_phase_and_noise_le b ksLen kskBd hq (castPoly s) rlk e_r hrlk hre
    (tensorMul a ct_b)
  refine ⟨p₁ * e₂ + p₂ * e₁ + e₁ * e₂ + polyDecomp b ksLen (a.mask * ct_b.mask) ⬝ᵥ e_r, ?_, ?_⟩
  · rw [mulRelin, hph, phase_tensorMul, hp₁, hp₂, ← map_mul, ← map_add]
    exact congrArg castPoly (by
      dsimp only [tensorMul]
      ring)
  · intro i
    have h1 := abs_le.mp (Negacyclic.abs_mul_coeffs_le hm₁ he₂ i)
    have h2 := abs_le.mp (Negacyclic.abs_mul_coeffs_le hm₂ he₁ i)
    have h3 := abs_le.mp (Negacyclic.abs_mul_coeffs_le he₁ he₂ i)
    have h4 := abs_le.mp (hbd i)
    simp only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add, Nat.cast_mul, tensorMul]
      at h1 h2 h3 h4 ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Standalone coefficientwise phase-error bound for `CKKS.rescale` relative to
`roundScalePoly q' q p`: for `0 < q`, bounded secret `s`, and bounded phase error `e`, the
rescaled ciphertext has integer phase `roundScalePoly q' q p + e'` with
`|e'_i| ≤ (2 * q' * E + q * (2 + d * B_s)) / (2 * q)`. -/
theorem rescale_roundScalePoly_phase_error_le {d q q' B_s E : ℕ} [NeZero q]
    (s p e : Negacyclic ℤ d) (ct : Ciphertext d q)
    (hs_bd : ∀ i : Fin d, |s.coeffs i| ≤ (B_s : ℤ))
    (hph : ct.phase (castPoly s) = castPoly (p + e))
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (E : ℤ)) :
    ∃ e', (CKKS.rescale q q' ct).phase (castPoly s) = castPoly (roundScalePoly q' q p + e') ∧
      ∀ i, |e'.coeffs i| ≤ (((2 * q' * E + q * (2 + d * B_s)) / (2 * q) : ℕ) : ℤ) := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨0, Negacyclic.ext (funext fun i => i.elim0), fun i => i.elim0⟩
  have hq_pos : 0 < q := NeZero.pos q
  obtain ⟨v', e_rs, hv'_ph, hv'_eq, he_rs, _⟩ := CKKS.rescale_phase_error_le hd s ct (p + e) hph
  refine ⟨v' - roundScalePoly q' q p, by rwa [add_sub_cancel], fun i =>
    abs_int_le_ediv_of_real_bound hq_pos ?_⟩
  have hveq := congrArg (fun r : Negacyclic ℝ d => r.coeffs i) hv'_eq
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, coeffs_mapPoly, Int.coe_castRingHom, Int.cast_add, mul_add] at hveq
  have hsum_s : ∑ l : Fin d, |(s.coeffs l : ℝ)| ≤ (d : ℝ) * B_s := by
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun l => |(s.coeffs l : ℝ)|) B_s
        fun l _ => by exact_mod_cast hs_bd l
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hcalc : 1 / 2 + ((q' : ℝ) / q) * E + (1 + (d : ℝ) * B_s) / 2 =
      ((2 * q' * E + q * (2 + d * B_s) : ℕ) : ℝ) / (2 * (q : ℝ)) := by
    push_cast
    field_simp
    ring
  rw [Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub, abs_le]
  have h1 := abs_le.mp (abs_roundScalePoly_sub_le hq_pos q' p i)
  have h2 := abs_le.mp (abs_scale_real_le (q := q) (q' := q') (he i))
  have h3 := abs_le.mp (he_rs i)
  constructor <;> linarith

private theorem validPair_eval_rescale {m L : ℕ} (P : LeveledFloodParams m L)
    (pk : LeveledEvalKeys (2 ^ m) L P.ksLen P.moduli) {s : Negacyclic ℤ (2 ^ m)}
    (hs_bd : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ (P.secretBd : ℤ)) {x : AdmissibleMsg P}
    {c : LeveledCt (2 ^ m) L P.moduli} (hv : ValidPair P s (some x) (some c)) :
    ValidPair P s (evalPlain P .rescale [some x]) (evalCt P pk .rescale [some c]) := by
  obtain ⟨hc, e, hph, he⟩ := hv
  rcases c with ⟨ci, cct⟩
  dsimp only [evalPlain, evalCt] at hc hph ⊢
  cases hc
  split
  next info hs =>
    obtain ⟨_, hinfo⟩ := Option.dite_none_right_eq_some.mp (stepMeta_some_iff.mp hs).1
    cases hinfo
    let _ : NeZero (P.moduli x.info.level) := ⟨(P.moduli_pos x.info.level).ne'⟩
    obtain ⟨e', hph', hbd'⟩ := rescale_roundScalePoly_phase_error_le s x.poly e cct hs_bd hph he
    simp only [hs, ValidPair, true_and]
    exact ⟨e', hph', fun i => (hbd' i).trans (Int.ofNat_le.mpr (le_max_right _ _))⟩
  next hs => simp only [hs, ValidPair]

private theorem validPair_eval_rotate {m L : ℕ} (P : LeveledFloodParams m L)
    (pk : LeveledEvalKeys (2 ^ m) L P.ksLen P.moduli) {s : Negacyclic ℤ (2 ^ m)}
    {x : AdmissibleMsg P} {c : LeveledCt (2 ^ m) L P.moduli}
    (hrk_key : ∀ ℓ, ∃ e_k : Fin P.ksLen → Negacyclic ℤ (2 ^ m),
      IsKSK P.b (castPoly s) (galoisAutomorph 5 odd_five (castPoly s)) (pk.rk ℓ) e_k ∧
      ∀ j i, |(e_k j).coeffs i| ≤ (P.kskBd : ℤ))
    (hv : ValidPair P s (some x) (some c)) :
    ValidPair P s (evalPlain P .rotate [some x]) (evalCt P pk .rotate [some c]) := by
  dsimp only [evalPlain, evalCt]
  split
  next info hs =>
    cases Option.some.inj (stepMeta_some_iff.mp hs).1
    simp only [hv.1, hs, ↓reduceDIte]
    refine validPair_sameLevel_un hv fun a e hph he => ?_
    let _ : NeZero (P.moduli x.info.level) := ⟨(P.moduli_pos x.info.level).ne'⟩
    obtain ⟨e_k, hrk, hke⟩ := hrk_key x.info.level
    obtain ⟨hks_ph, hks_bd⟩ := phase_automorphKeySwitch_noise_le P.b P.ksLen P.kskBd
      (P.q_le_gadget _) 5 odd_five (castPoly s) (pk.rk _) e_k hrk hke a
    have hg := abs_galoisAutomorph_le odd_five ((Nat.coprime_two_right.mpr odd_five).pow_right m) he
    exact ⟨_, by rw [CKKS.rotate_eq, hks_ph, hph, ← mapPoly_galoisAutomorph, map_add, ← map_sub,
      add_sub_assoc], fun i => (abs_sub _ _).trans (by exact_mod_cast add_le_add (hg i) (hks_bd i))⟩
  next hs => simp only [hv.1, hs, ValidPair]

/-- Preservation of `ValidPair` across any homomorphic operation `op : LeveledOp (2 ^ m)`. -/
theorem validPair_eval {m L : ℕ} (P : LeveledFloodParams m L)
    {pk : LeveledEvalKeys (2 ^ m) L P.ksLen P.moduli} {s : Negacyclic ℤ (2 ^ m)}
    (hpk : ValidEvalKeys P pk s) (op : LeveledOp (2 ^ m))
    (ms : List (Option (AdmissibleMsg P))) (cts : List (Option (LeveledCt (2 ^ m) L P.moduli)))
    (h : List.Forall₂ (ValidPair P s) ms cts) :
    ValidPair P s (evalPlain P op ms) (evalCt P pk op cts) := by
  rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  · cases op <;> trivial
  · rename_i a b
    cases a <;> cases b <;> try first | exact h1.elim | (cases op <;> trivial)
    rename_i x c
    cases op with
    | rescale => exact validPair_eval_rescale P pk hpk.1 h1
    | rotate => exact validPair_eval_rotate P pk hpk.2.2 h1
    | mulConst c0 =>
      dsimp only [evalPlain, evalCt]
      split
      next info hs =>
        cases Option.some.inj (stepMeta_some_iff.mp hs).1
        simp only [h1.1, hs, ↓reduceDIte]
        exact validPair_sameLevel_un h1 fun _ e hph he => ⟨c0 * e,
          by rw [Ciphertext.phase_mulConst, hph, ← map_mul, mul_add],
          fun i => (Negacyclic.abs_mul_coeffs_le (abs_polyNormInf_le c0) he i).trans
            (Int.ofNat_le.mpr (le_max_right _ _))⟩
      next hs => simp only [h1.1, hs, ValidPair]
    | _ => trivial
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      try first | exact h1.elim | exact h2.elim | (cases op <;> trivial)
    rename_i x₁ x₂ c₁ c₂
    cases op <;> dsimp only [evalPlain, evalCt] <;> first | trivial | split
    · next hs =>
      obtain ⟨hl, hinfo⟩ := Option.ite_none_right_eq_some.mp (stepMeta_some_iff.mp hs).1
      cases hinfo
      simp only [h1.1, h2.1, hs, hl.symm, ↓reduceDIte]
      exact validPair_sameLevel_bin h1 h2 fun _ _ e₁ e₂ hp₁ hp₂ he₁ he₂ => ⟨e₁ + e₂,
        by rw [Ciphertext.phase_add, hp₁, hp₂, ← map_add, add_add_add_comm],
        fun i => (abs_add_le _ _).trans (by exact_mod_cast add_le_add (he₁ i) (he₂ i))⟩
    · next hs => simp only [h1.1, h2.1, hs, ValidPair]
    · next hs =>
      obtain ⟨hl, hinfo⟩ := Option.ite_none_right_eq_some.mp (stepMeta_some_iff.mp hs).1
      cases hinfo
      simp only [h1.1, h2.1, hs, hl.symm, ↓reduceDIte]
      exact validPair_sameLevel_bin h1 h2 fun _ _ e₁ e₂ hp₁ hp₂ he₁ he₂ => ⟨e₁ - e₂,
        by rw [Ciphertext.phase_sub, hp₁, hp₂, ← map_sub, add_sub_add_comm],
        fun i => (abs_sub _ _).trans (by exact_mod_cast add_le_add (he₁ i) (he₂ i))⟩
    · next hs => simp only [h1.1, h2.1, hs, ValidPair]
    · next hs =>
      obtain ⟨hl, hinfo⟩ := Option.ite_none_right_eq_some.mp (stepMeta_some_iff.mp hs).1
      cases hinfo
      simp only [h1.1, h2.1, hs, hl.symm, ↓reduceDIte]
      refine validPair_sameLevel_bin h1 h2 fun a b e₁ e₂ hp₁ hp₂ he₁ he₂ => ?_
      let _ : NeZero (P.moduli x₁.info.level) := ⟨(P.moduli_pos x₁.info.level).ne'⟩
      obtain ⟨e_r, hrlk, hre⟩ := hpk.2.1 x₁.info.level
      obtain ⟨e, hph, hbd⟩ := mulRelin_phase_coeff_error_le (P.q_le_gadget _) s (pk.rlk _)
        e_r hrlk hre hp₁ hp₂ x₁.bound x₂.bound he₁ he₂
      exact ⟨e, hph, fun i => (hbd i).trans (Int.ofNat_le.mpr (le_max_right _ _))⟩
    · next hs => simp only [h1.1, h2.1, hs, ValidPair]
  · cases op <;> simp only [evalPlain, evalCt, ValidPair]

private theorem admissible_nowrap_real {m L : ℕ} {P : LeveledFloodParams m L}
    (x : AdmissibleMsg P) {ℓ : Fin (L + 1)} (hlv : ℓ = x.info.level)
    {e : Negacyclic ℤ (2 ^ m)} (he : ∀ i : Fin (2 ^ m), |e.coeffs i| ≤ (x.info.errBd : ℤ))
    (i : Fin (2 ^ m)) :
    |((x.poly + e).coeffs i : ℝ)| < (P.moduli ℓ : ℝ) / 2 := by
  have hadm := of_decide_eq_true x.admissible
  rw [hlv, Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
  cast_linarith [x.bound i, he i, hadm.2.2, abs_add_le (x.poly.coeffs i : ℝ) (e.coeffs i : ℝ)]

/-- Paired approximate correctness for `ckksLeveledFloodedScheme`: for any admissible message `x`
and ciphertext `lct` satisfying the tracked phase invariant at level `x.info.level` (preserved by
fresh encryption and all supported `add`/`sub`/`mulConst`/`rotate`/`mulRelin`/`rescale` chains),
every supported flooded decryption output `y` satisfies coefficientwise error
`≤ x.info.errBd + P.smudgeBd` and, for `0 < Δ`, complex-slot `CKKS.decode` error
`≤ 2 ^ m * (x.info.errBd + P.smudgeBd) / Δ`. Note that because unfused `mulRelin` is gated against
one global `P.maxErrBd` and `dec` adds one global `P.smudgeBd`, whenever `P.freshErrBd ≥ 1`,
`q_D ≥ 1`, and `2 * q_D * (2 ^ m * P.maxErrBd) / (2 * P.smudgeBd + 1) < 1`, we have
`P.smudgeBd > max M₁ M₂` for any accepted `mulRelin` operation (and `P.smudgeBd > u_rs.msgBd` for
any constant-scale rescaling `q ≥ M * q'`); see `## Scope`. -/
theorem ckksLeveledFlooded_dec_error_le {m L : ℕ} (P : LeveledFloodParams m L)
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (s : Negacyclic ℤ (2 ^ m)) (x : AdmissibleMsg P) (lct : LeveledCt (2 ^ m) L P.moduli)
    (hlv : lct.info.level = x.info.level)
    (e : Negacyclic ℤ (2 ^ m)) (hph : lct.ct.phase (castPoly s) = castPoly (x.poly + e))
    (he : ∀ i : Fin (2 ^ m), |e.coeffs i| ≤ (x.info.errBd : ℤ))
    {y : Option (Negacyclic ℤ (2 ^ m))}
    (hy : y ∈ ((ckksLeveledFloodedScheme P secretLaw errorIntLaw).dec s (some lct)).support) :
    ∃ yp : Negacyclic ℤ (2 ^ m), y = some yp ∧
      (∀ i : Fin (2 ^ m), |(yp - x.poly).coeffs i| ≤ (x.info.errBd : ℤ) + (P.smudgeBd : ℤ)) ∧
      (∀ {Δ : ℝ}, 0 < Δ → ∀ j : Fin (2 ^ m / 2),
        ‖CKKS.decode (pow_ne_zero m two_ne_zero) Δ yp j -
          CKKS.decode (pow_ne_zero m two_ne_zero) Δ x.poly j‖ ≤
          ((2 ^ m : ℕ) : ℝ) * ((x.info.errBd : ℝ) + (P.smudgeBd : ℝ)) / Δ) := by
  dsimp only [ckksLeveledFloodedScheme] at hy
  rw [PMF.mem_support_map_iff] at hy
  obtain ⟨yp, hyp, rfl⟩ := hy
  have hnw := admissible_nowrap_real x hlv he
  have hcoef := ckksFloodedDecComp_coeff_error_le (castPoly s) lct.ct x.poly e hph hnw he hyp
  exact ⟨yp, rfl, hcoef, fun hΔ j =>
    ckksFloodedDecComp_decode_error_le (pow_ne_zero m two_ne_zero) hΔ
      (castPoly s) lct.ct x.poly e hph hnw he hyp j⟩

private theorem mem_of_mapM_getElem? {α : Type} {entries : List α} {idxs : List ℕ} {es : List α}
    (hmap : idxs.mapM (fun i => entries[i]?) = some es) : ∀ e ∈ es, e ∈ entries := fun _ he => by
  obtain ⟨_, _, hi⟩ := (List.mapM_eq_some_iff_forall₂.mp hmap).flip.exists_mem_of_mem he
  exact List.mem_of_getElem? hi

/-- Concrete noise-flooding `IND-CPA^D` statistical-simulation bound for the leveled,
evaluation-key-bearing CKKS scheme `ckksLeveledFloodedScheme`: for any `q_D`-decryption-query
adversary `A`, the two-world `IND-CPA^D` advantage is bounded by `indCPADSimAdvantage` (matching
the passive game law of `toPassiveAdversary` via `indCPADSimGame_eq_indCPAGame_toPassiveAdversary`)
plus `2 * q_D * (2 ^ m * maxErrBd / (2 * smudgeBd + 1))`. This is a statistical-simulation step,
not an end-to-end computational `IND-CPA^D` theorem: `enc` exposes `x.info` and the `Option` tag
in the clear, so an unrestricted adversary querying `Enc` with unequal metadata or mismatched
`Option` tags achieves `indCPADAdvantage = indCPADSimAdvantage = 1` with `0` decryption queries
(making this inequality hold trivially as `1 ≤ 1 + …`). An end-to-end computational statement
requires (a) restricting `Enc` queries to equal public metadata (both `none`, or both `some` with
`x₀.info = x₁.info`), which `INDCPADAdversary` does not itself enforce (though a `Prop` predicate on
`A`, analogous to `DecQueryBounded`, can express it), (b) an `IsOraclePPT` witness for
`toPassiveAdversary`, and (c) circular/KDM and RLWE security assumptions for `rlk`/`rk` and fresh
ciphertexts. -/
theorem indCPADAdvantage_ckksLeveledFlooded_le {m L : ℕ} (P : LeveledFloodParams m L)
    (secretLaw errorIntLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hs : ∀ s ∈ secretLaw.support, ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ (P.secretBd : ℤ))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ i : Fin (2 ^ m), |e.coeffs i| ≤ (P.freshErrBd : ℤ))
    (hksk : ∀ e ∈ errorIntLaw.support, ∀ i : Fin (2 ^ m), |e.coeffs i| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (AdmissibleMsg P)) (Option (LeveledCt (2 ^ m) L P.moduli))
      (LeveledEvalKeys (2 ^ m) L P.ksLen P.moduli) (LeveledOp (2 ^ m))
      (Option (Negacyclic ℤ (2 ^ m))))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (ckksLeveledFloodedScheme P secretLaw errorIntLaw) A ≤
      indCPADSimAdvantage (ckksLeveledFloodedScheme P secretLaw errorIntLaw)
        (ckksLeveledIdealDec P) A +
      2 * (q_D : ℝ≥0) * (((2 ^ m : ℝ≥0) * P.maxErrBd) / (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  let Inv : LeveledEvalKeys (2 ^ m) L P.ksLen P.moduli → Negacyclic ℤ (2 ^ m) → Bool →
      INDCPADState (Option (AdmissibleMsg P)) (Option (LeveledCt (2 ^ m) L P.moduli)) → Prop :=
    fun pk s b st => ValidEvalKeys P pk s ∧
      ∀ entry ∈ st.entries, ValidPair P s (if b then entry.msg1 else entry.msg0) entry.ct
  let δ : ℝ≥0 := ((2 ^ m : ℝ≥0) * P.maxErrBd) / (2 * P.smudgeBd + 1 : ℝ≥0)
  refine indCPADAdvantage_le_sim_add_two_mul
    (ckksLeveledFloodedScheme P secretLaw errorIntLaw) (ckksLeveledIdealDec P) Inv δ ?_ A hq
  refine ⟨fun _ kp hkp => ⟨validEvalKeys_of_mem_support P hs hksk hkp, fun _ hm => by simp at hm⟩,
    fun b kp _ st m₀ m₁ ct hst hct => ⟨hst.1, fun entry hmem => ?_⟩,
    fun b kp _ st op idxs es hst hmap => ⟨hst.1, fun entry hmem => ?_⟩,
    fun b kp _ st idx entry hst hidx heq => ?_⟩
  · rcases List.mem_append.mp hmem with hmem | hmem
    · exact hst.2 entry hmem
    · rw [List.mem_singleton.mp hmem]
      dsimp only [ckksLeveledFloodedScheme] at hct
      cases hm : (if b then m₁ else m₀) with
      | none =>
        rw [hm] at hct
        rw [(PMF.mem_support_pure_iff _ _).mp hct]
        trivial
      | some x =>
        rw [hm] at hct
        supp_cases hct with ⟨a, e, he, rfl⟩
        exact ⟨rfl, e, CKKS.phase_encrypt _ _ _ _,
          fun i => (hfresh e he i).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩
  · rcases List.mem_append.mp hmem with hmem | hmem
    · exact hst.2 entry hmem
    · rw [List.mem_singleton.mp hmem]
      dsimp only [ckksLeveledFloodedScheme]
      have hmb : (if b then evalPlain P op (es.map INDCPADEntry.msg1)
          else evalPlain P op (es.map INDCPADEntry.msg0)) =
          evalPlain P op (es.map fun e => if b then e.msg1 else e.msg0) := by cases b <;> rfl
      rw [hmb]
      exact validPair_eval P hst.1 op _ _ (List.forall₂_map_left_iff.mpr
        (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun e he =>
          hst.2 e (mem_of_mapM_getElem? hmap e he))))
  · have hvp := hst.2 entry (List.mem_of_getElem? hidx)
    rw [show (if b then entry.msg1 else entry.msg0) = entry.msg0 by cases b <;> simp [heq]] at hvp
    cases h0 : entry.msg0 with
    | none =>
      cases hc : entry.ct <;> rw [h0, hc] at hvp
      · exact (CloseTo.refl _).mono zero_le
      · exact hvp.elim
    | some x =>
      cases hc : entry.ct with
      | none =>
        rw [h0, hc] at hvp
        exact hvp.elim
      | some lct =>
        rw [h0, hc] at hvp
        obtain ⟨hlv, e, hph, he⟩ := hvp
        have hnw := admissible_nowrap_real x (congrArg TrackedMeta.level hlv) he
        refine ((closeTo_ckksFloodedDec_ideal (B_sm := P.smudgeBd) (castPoly kp.sk) lct.ct
          ⟨x.poly, x.bound⟩ e hph hnw he).map some).mono (ENNReal.coe_le_coe.mpr ?_)
        simpa only [δ, Nat.cast_pow, Nat.cast_ofNat] using
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (of_decide_eq_true x.admissible).2.1) (Nat.cast_nonneg (2 ^ m)))
            zero_le

/-! ### 4. Concrete Multi-Level Positive and Negative Witnesses -/

-- Concrete witness parameters; note `smudgeBd = 65536 > freshMsgBd = 16` (and `> u4.msgBd = 4`),
-- placing this instance outside the precision-preserving `errBd + smudgeBd < msgBd` regime (see
-- `## Scope`).
private def witnessParams : LeveledFloodParams 1 1 where
  moduli := ![65536, 16777216]
  moduli_pos := fun ℓ => by fin_cases ℓ <;> decide
  b := 8
  ksLen := 3
  q_le_gadget := fun ℓ => by fin_cases ℓ <;> decide
  secretBd := 1
  freshErrBd := 1
  kskBd := 1
  freshMsgBd := 16
  maxErrBd := 2048
  smudgeBd := 65536

private def witnessMsg0 : AdmissibleMsg witnessParams :=
  ⟨freshMeta witnessParams, 1, fun i => by fin_cases i <;> decide, by decide⟩

private def witnessMsg1 : AdmissibleMsg witnessParams :=
  ⟨freshMeta witnessParams, Negacyclic.ofCoeffs ![2, 0],
    fun i => by fin_cases i <;> decide, by decide⟩

-- Positive witness 1: 4-op chain `fresh → add → mulRelin → rescale → rotate` tracks
-- level `1 → 0`, stays within `maxErrBd = 2048`, and keeps
-- `2 * 1 * (2 * maxErrBd / (2 * smudgeBd + 1)) < 1/10`.
private example :
    let u0 := freshMeta witnessParams
    let u1 := stepMeta witnessParams .add [u0, u0]
    let u2 := u1.bind fun a => stepMeta witnessParams .mulRelin [a, u0]
    let u3 := u2.bind fun a => stepMeta witnessParams .rescale [a]
    let u4 := u3.bind fun a => stepMeta witnessParams .rotate [a]
    u1 = some ⟨1, 32, 2⟩ ∧
    u2 = some ⟨1, 1024, 1662⟩ ∧
    u3 = some ⟨0, 4, 8⟩ ∧
    u4 = some ⟨0, 4, 1538⟩ ∧
    (2 : ℝ≥0) * 1 * (((2 ^ 1 : ℝ≥0) * witnessParams.maxErrBd) /
      (2 * witnessParams.smudgeBd + 1 : ℝ≥0)) < 1 / 10 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [witnessParams]

-- Positive witness 2: closed concrete instantiation of `indCPADAdvantage_ckksLeveledFlooded_le`
-- with `polyUniformPMF 2 1` secret/error laws, distinct equal-metadata messages
-- `witnessMsg0 ≠ witnessMsg1`, and a 1-decryption-query adversary that queries
-- `Enc(m₀, m₁)` (idx 0), `Enc(m₁, m₀)` (idx 1), `Eval(.add, [0, 1])` (idx 2, matching
-- `msg0 = msg1 = some x2` with constant term `1 + 2 = 3`), and `Dec 2` (reaching flooded
-- decryption in both worlds and returning `p.coeffs 0 == 3`).
private example :
    let law := polyUniformPMF 2 1
    let f : Option (Option (Negacyclic ℤ 2)) → Bool := fun ans =>
      match ans with
      | some (some p) => p.coeffs 0 == 3
      | _ => false
    let A : INDCPADAdversary (Option (AdmissibleMsg witnessParams))
        (Option (LeveledCt 2 1 witnessParams.moduli))
        (LeveledEvalKeys 2 1 witnessParams.ksLen witnessParams.moduli)
        (LeveledOp 2) (Option (Negacyclic ℤ 2)) :=
      fun _ => do
        let _ ← ProbOracleComp.query (INDCPADQuery.enc (some witnessMsg0) (some witnessMsg1))
        let _ ← ProbOracleComp.query (INDCPADQuery.enc (some witnessMsg1) (some witnessMsg0))
        let _ ← ProbOracleComp.query (INDCPADQuery.eval LeveledOp.add [0, 1])
        let ans ← ProbOracleComp.query (INDCPADQuery.dec 2)
        return f ans
    witnessMsg0 ≠ witnessMsg1 ∧
    witnessMsg0.info = witnessMsg1.info ∧
    (∃ x2,
      evalPlain witnessParams .add [some witnessMsg0, some witnessMsg1] = some x2 ∧
      evalPlain witnessParams .add [some witnessMsg1, some witnessMsg0] = some x2 ∧
      f (some (some x2.poly)) = true ∧ f none = false) ∧
    indCPADAdvantage (ckksLeveledFloodedScheme witnessParams law law) A ≤
      indCPADSimAdvantage (ckksLeveledFloodedScheme witnessParams law law)
        (ckksLeveledIdealDec witnessParams) A +
      2 * (1 : ℝ≥0) * (((2 ^ 1 : ℝ≥0) * witnessParams.maxErrBd) /
        (2 * witnessParams.smudgeBd + 1 : ℝ≥0)) := by
  intro law f A
  have hne : witnessMsg0 ≠ witnessMsg1 := fun h => by
    have := congrArg (fun x => x.poly.coeffs 0) h
    simp [witnessMsg0, witnessMsg1, Negacyclic.coeffs_one] at this
  have hstep : stepMeta witnessParams .add [witnessMsg0.info, witnessMsg1.info] =
      some ⟨1, 32, 2⟩ := by decide
  have hx2 : ∃ x2,
      evalPlain witnessParams .add [some witnessMsg0, some witnessMsg1] = some x2 ∧
      evalPlain witnessParams .add [some witnessMsg1, some witnessMsg0] = some x2 ∧
      f (some (some x2.poly)) = true ∧ f none = false := by
    have hcomm : witnessMsg0.poly + witnessMsg1.poly = witnessMsg1.poly + witnessMsg0.poly :=
      add_comm _ _
    cases hp : evalPlain witnessParams .add [some witnessMsg0, some witnessMsg1] with
    | none =>
      dsimp only [evalPlain] at hp
      split at hp
      · cases hp
      · next hs => rw [hstep] at hs; cases hs
    | some x2 =>
      refine ⟨x2, rfl, ?_, ?_, rfl⟩
      · dsimp only [evalPlain] at hp ⊢
        split at hp
        · next info hs =>
          cases hp
          split
          · next info' hs' =>
            rw [show witnessMsg1.info = witnessMsg0.info from rfl] at hs hs'
            rw [hs] at hs'
            cases hs'
            simp [hcomm]
          · next hs' =>
            rw [show witnessMsg1.info = witnessMsg0.info from rfl] at hs hs'
            rw [hs] at hs'
            cases hs'
        · cases hp
      · dsimp only [evalPlain] at hp
        split at hp
        · cases hp
          simp [f, witnessMsg0, witnessMsg1, Negacyclic.coeffs_add, Negacyclic.coeffs_one]
        · cases hp
  have hlaw : ∀ p ∈ law.support, ∀ i : Fin 2, |p.coeffs i| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hq : DecQueryBounded A 1 := fun _ => by
    let sp := indCPADSpec (Option (AdmissibleMsg witnessParams))
      (Option (LeveledCt 2 1 witnessParams.moduli)) (LeveledOp 2) (Option (Negacyclic ℤ 2))
    have h1 := (ProbOracleComp.isCostBounded_query (spec := sp) decQueryCost
      (INDCPADQuery.enc (some witnessMsg0) (some witnessMsg1))).bind
      (fun _ => (ProbOracleComp.isCostBounded_query (spec := sp) decQueryCost
        (INDCPADQuery.enc (some witnessMsg1) (some witnessMsg0))).bind
        (fun _ => (ProbOracleComp.isCostBounded_query (spec := sp) decQueryCost
          (INDCPADQuery.eval LeveledOp.add [0, 1])).bind
          (fun _ => (ProbOracleComp.isCostBounded_query (spec := sp) decQueryCost
            (INDCPADQuery.dec 2)).bind
            (fun ans => OracleComp.IsCostBounded.pure (f ans) 0))))
    simpa only [decQueryCost_enc, decQueryCost_eval, decQueryCost_dec, Nat.zero_add,
      Nat.add_zero] using h1
  exact ⟨hne, rfl, hx2, by simpa only [Nat.cast_one] using
    indCPADAdvantage_ckksLeveledFlooded_le witnessParams law law hlaw hlaw hlaw A hq⟩

-- Positive witness 3: closed concrete instantiation of `ckksLeveledFlooded_dec_error_le` on an
-- `add`-evaluated ciphertext encrypted under nonzero secret `s = 1 - X` and nonzero mask `a = 1`,
-- chained through `validPair_eval`.
private example :
    let law := polyUniformPMF 2 1
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let a : Negacyclic (ZMod (witnessParams.moduli (Fin.last 1))) 2 := 1
    let pk : LeveledEvalKeys 2 1 witnessParams.ksLen witnessParams.moduli :=
      ⟨fun ℓ => ⟨fun j => ⟨1, 1 * castPoly s +
          (2 ^ (j.val * witnessParams.b) : ZMod (witnessParams.moduli ℓ)) •
            (castPoly s ^ 2)⟩⟩,
       fun ℓ => ⟨fun j => ⟨1, 1 * castPoly s +
          (2 ^ (j.val * witnessParams.b) : ZMod (witnessParams.moduli ℓ)) •
            galoisAutomorph 5 odd_five (castPoly s)⟩⟩⟩
    let ct0 : LeveledCt 2 1 witnessParams.moduli :=
      ⟨freshMeta witnessParams, CKKS.encrypt (castPoly s) a witnessMsg0.poly 1⟩
    s ≠ 0 ∧ a ≠ 0 ∧
    ∃ x1 ct1,
      evalPlain witnessParams .add [some witnessMsg0, some witnessMsg0] = some x1 ∧
      evalCt witnessParams pk .add [some ct0, some ct0] = some ct1 ∧
      ∃ y ∈ ((ckksLeveledFloodedScheme witnessParams law law).dec s (some ct1)).support,
        ∃ yp : Negacyclic ℤ 2, y = some yp ∧
          (∀ i : Fin 2, |(yp - x1.poly).coeffs i| ≤ (x1.info.errBd : ℤ) + (65536 : ℤ)) := by
  intro law s a pk ct0
  have hs_ne : s ≠ 0 := fun h => by
    have := congrArg (fun p => p.coeffs 0) h; simp [s] at this
  have ha_ne : a ≠ 0 := fun h => by
    have := congrArg (fun p => p.coeffs 0) h
    simp only [a, witnessParams, Negacyclic.coeffs_one, Negacyclic.coeffs_zero,
      Pi.zero_apply] at this
    exact (by decide : (1 : ZMod 16777216) ≠ 0) this
  have hpk : ValidEvalKeys witnessParams pk s :=
    ⟨fun i => by fin_cases i <;> decide,
     fun ℓ => ⟨0, fun j => by simp [pk, Ciphertext.phase], fun _ _ => by simp [witnessParams]⟩,
     fun ℓ => ⟨0, fun j => by simp [pk, Ciphertext.phase], fun _ _ => by simp [witnessParams]⟩⟩
  have h1_bd : ∀ i : Fin 2, |(1 : Negacyclic ℤ 2).coeffs i| ≤ (1 : ℤ) :=
    fun i => by fin_cases i <;> simp [Negacyclic.coeffs_one]
  have hv0 : ValidPair witnessParams s (some witnessMsg0) (some ct0) :=
    ⟨rfl, 1, CKKS.phase_encrypt (castPoly s) a witnessMsg0.poly 1, h1_bd⟩
  have hv1 := validPair_eval witnessParams hpk .add [some witnessMsg0, some witnessMsg0]
    [some ct0, some ct0] (List.Forall₂.cons hv0 (List.Forall₂.cons hv0 List.Forall₂.nil))
  have hstep : stepMeta witnessParams .add [witnessMsg0.info, witnessMsg0.info] =
      some ⟨1, 32, 2⟩ := by decide
  cases hp : evalPlain witnessParams .add [some witnessMsg0, some witnessMsg0] with
  | none =>
    dsimp only [evalPlain] at hp
    split at hp
    · cases hp
    · next hs => rw [hstep] at hs; cases hs
  | some x1 =>
    cases hc : evalCt witnessParams pk .add [some ct0, some ct0] with
    | none => rw [hp, hc] at hv1; exact hv1.elim
    | some ct1 =>
      rw [hp, hc] at hv1
      obtain ⟨hlv, e1, hph1, he1⟩ := hv1
      obtain ⟨y, hy_mem⟩ :=
        ((ckksLeveledFloodedScheme witnessParams law law).dec s (some ct1)).support_nonempty
      obtain ⟨yp, hyeq, hbd, _⟩ := ckksLeveledFlooded_dec_error_le witnessParams law law
        s x1 ct1 (congrArg TrackedMeta.level hlv) e1 hph1 he1 hy_mem
      exact ⟨hs_ne, ha_ne, x1, ct1, rfl, rfl, y, hy_mem, yp, hyeq, hbd⟩

-- Negative witness: `stepMeta` rejects rescaling at level `0`, mismatched-level addition (`0` vs
-- `1`), and budget overflow (`mulConst` by `bigConst = 2000 + 2000 * X` exceeding
-- `maxErrBd = 2048`); `evalPlain` is checked on the first two cases (level-`0` rescaling and
-- mismatched-level addition).
private def witnessMsgLow : AdmissibleMsg witnessParams :=
  ⟨⟨0, 4, 1⟩, 1, fun i => by fin_cases i <;> simp [Negacyclic.coeffs_one], by decide⟩

private example :
    let u0 := freshMeta witnessParams
    let uLow : TrackedMeta 1 := ⟨0, 4, 1⟩
    let bigConst : Negacyclic ℤ 2 := Negacyclic.ofCoeffs fun _ => 2000
    stepMeta witnessParams .rescale [uLow] = none ∧
    stepMeta witnessParams .add [uLow, u0] = none ∧
    stepMeta witnessParams (.mulConst bigConst) [u0] = none ∧
    evalPlain witnessParams .rescale [some witnessMsgLow] = none ∧
    evalPlain witnessParams .add [some witnessMsgLow, some witnessMsg0] = none := by
  have h1 : stepMeta witnessParams .rescale [witnessMsgLow.info] = none := by decide
  have h2 : stepMeta witnessParams .add [witnessMsgLow.info, witnessMsg0.info] = none := by decide
  have h3 : stepMeta witnessParams (.mulConst (Negacyclic.ofCoeffs fun _ => 2000))
      [freshMeta witnessParams] = none := by decide
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · dsimp only [evalPlain]
    split
    · rename_i _ hs; rw [h1] at hs; cases hs
    · rfl
  · dsimp only [evalPlain]
    split
    · rename_i _ hs; rw [h2] at hs; cases hs
    · rfl

end Cslib.Crypto.RLWE.CKKS
