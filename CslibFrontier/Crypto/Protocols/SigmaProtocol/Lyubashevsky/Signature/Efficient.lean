/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Efficient
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.Probabilistic.IntBox
import CslibFrontier.Crypto.Game.CloseTo.IntBox
import CslibFrontier.Foundations.Data.ZMod.DotProduct
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Efficient bounded signing with aborts and negligible-failure parameter family

The native signer uses binary integer matrices, unary dimensions and sampling width, and an
explicit polynomial attempt budget. Each attempt samples the existing approximate uniform box,
computes its commitment, hashes the message and commitment, and tests the shifted response
against the inner box. Short matrix rows and challenge words are padded with zero.

The hash is a deterministic function on encoded message/commitment pairs. Its polynomial-time
certificate is an input to the signing efficiency theorem; this module makes no random-oracle
security claim. The comparison with the exact signer includes the abort outcome. Its distance
is at most `K * m * (2γ + 1) / 2^width`. The failure bound keeps the exact single-attempt
abort probability: a commitment-dependent hash need not have the abort probability of a fixed
interactive challenge.

For any polynomial-time parameter schedule `p : ℕ → LyubashevskyParams` and unary attempt schedule
`K : ℕ → ℕ`, `isPPTOn_lyubashevskySignSchedule` certifies uniform strict-PPT execution and
`negligible_lyubashevskySignSchedule_failure` derives negligible native failure whenever single
attempts fail with probability bounded below one (`≤ c < 1`), `K λ ≥ λ`, and the fair-bit sampling
loss `K * m * (2γ + 1) / 2^width` is negligible.

At security parameter `λ`, `lyubashevskySigningParams` sets `t = λ + 1`, dimensions `n = k = t`
and `m = 14 * t * (Nat.log 2 t + 1)`, secret-entry bound one, rejection margin `β = t`, radius
`γ = 4 * m * t`, sampling width `t + Nat.log 2 (t * m * (2 * γ + 1)) + 4`, prime modulus
`q = bertrandPrime (2 * γ * t ^ 2) ∈ (2 * γ * t ^ 2, 4 * γ * t ^ 2]`, and `t` signing attempts.
Every index satisfies `q.Prime`, `2 * γ < q`, `(2 * (γ - β) + k) * t ^ 2 < q`,
`2 * γ + 1 < 2 ^ width`, and `2 ^ (λ + 1) * q ^ n ≤ 3 ^ m`, aligning with the prime-modulus
random-oracle programming, simulation, and secret-prediction hypotheses of `Lyubashevsky.lean`
and `Signature.lean` while scaling `q` quadratically above the extracted SIS norm bounds and
keeping the concrete failure bound strictly below one at every `λ`. This module proves execution
efficiency and availability only; it asserts no computational SIS hardness assumption or
random-oracle EUF-CMA reduction.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.encLyubashevskySignWithRandomness`: the encoding of a
  signing input with its commitment randomness.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignPostprocess`: native deterministic signing
  from a candidate random vector.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignAttemptNative`: one strict fair-bit
  signing attempt.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignBoundedNative`: a unary-budget bounded
  signing program.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySigningParams`: prime-modulus parameter
  schedule with negligible signing failure.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.isPPTOn_lyubashevskySignBoundedNative`: machine-backed
  uniform strict-PPT efficiency.
* `Cslib.Crypto.Protocols.SigmaProtocol.closeTo_lyubashevskySignBoundedNative`: comparison with the
  exact bounded signer.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignBoundedNative_none_le`: quantitative
  failure bound.
* `Cslib.Crypto.Protocols.SigmaProtocol.isPPTOn_lyubashevskySignSchedule`,
  `Cslib.Crypto.Protocols.SigmaProtocol.negligible_lyubashevskySignSchedule_failure`: general
  strict-PPT and negligible-failure theorems for arbitrary parameter and attempt schedules.
* `Cslib.Crypto.Protocols.SigmaProtocol.prime_q_lyubashevskySigningParams`,
  `Cslib.Crypto.Protocols.SigmaProtocol.two_mul_γ_mul_sq_lt_q_lyubashevskySigningParams`,
  `Cslib.Crypto.Protocols.SigmaProtocol.two_mul_γ_lt_q_lyubashevskySigningParams`,
  `Cslib.Crypto.Protocols.SigmaProtocol.extracted_sis_bound_mul_sq_lt_q_lyubashevskySigningParams`,
  `Cslib.Crypto.Protocols.SigmaProtocol.q_le_four_mul_γ_mul_sq_lyubashevskySigningParams`,
  `Cslib.Crypto.Protocols.SigmaProtocol.two_pow_mul_q_pow_le_three_pow_m_lyubashevskySigningParams`:
  primality, quadratic modulus-to-radius and extracted-SIS separation, commitment-injectivity
  range, and exponential `q^n / 3^m` separation of `lyubashevskySigningParams`.
* `Cslib.Crypto.Protocols.SigmaProtocol.isPPTOn_lyubashevskySigningParams`: the family signer is
  uniformly strict PPT.
* `Cslib.Crypto.Protocols.SigmaProtocol.box_card_lt_two_pow_width_lyubashevskySigningParams`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySigningParams_failure_le`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySigningParams_failure_lt_one`: full
  single-coordinate box coverage and explicit non-vacuous (`< 1`) geometric-plus-sampling failure
  bound.
* `Cslib.Crypto.Protocols.SigmaProtocol.negligible_lyubashevskySigningParams_failure`: native
  failure probability is negligible.
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

section SignatureEfficient

open Mathlib.Tactic.Matrix

open Probability Probability.PMF Turing.MultiTapeTM Interactive
open scoped ENNReal _root_.Matrix

/-- Native signing input: parameters, secret integer rows, public matrix rows, message bits. -/
structure LyubashevskySignInput where
  /-- Lattice and rejection-sampling parameters. -/
  params : LyubashevskyParams
  /-- Secret matrix rows as integer lists. -/
  secret : List (List ℤ)
  /-- Public matrix rows as integer lists. -/
  matrix : List (List ℤ)
  /-- Message bits. -/
  msg : List Bool
  deriving @[expose] DecidableEq, Repr

/-- Encoding of `LyubashevskySignInput`, encoding `(params, secret, matrix, msg)` in field order:
`params` via `encLyubashevskyParams`, `secret` and `matrix` via `encList (encList encIntBin)`
(binary entries), and `msg` via `encBits`, right-nested with `encProd`. -/
enc_structure encLyubashevskySignInput : LyubashevskySignInput where
  params : encLyubashevskyParams,
  secret : (encList (encList encIntBin)),
  matrix : (encList (encList encIntBin)),
  msg : encBits

/-- Input `(input, y)` of the native commitment, with the commitment randomness `y` in binary: the
signing input encoded by `encLyubashevskySignInput`, then `y : List ℤ` as a list of binary
integers. The signing postprocessing takes the same input, and the native response takes it paired
with the challenge bits. The signing input is framed, and so is each integer. -/
abbrev encLyubashevskySignWithRandomness : LyubashevskySignInput × List ℤ ↪ List Bool :=
  encProd encLyubashevskySignInput (encList encIntBin)

/-- Native commitment from public matrix rows and commitment randomness. -/
def lyubashevskySignCommitment
    (input : LyubashevskySignInput × List ℤ) : List Bool :=
  let (inp, randomness) := input
  encList encIntBin ((List.range inp.params.n).map fun i =>
    zmodReduce inp.params.q (ListMatrix.dotProduct inp.params.m (inp.matrix.getD i []) randomness))

/-- Native shifted response from secret rows, commitment randomness and raw challenge bits. -/
def lyubashevskySignResponse
    (input : (LyubashevskySignInput × List ℤ) × List Bool) : List ℤ :=
  let ((inp, randomness), challenge) := input
  (List.range inp.params.m).map fun i =>
    randomness.getD i 0 +
      ListMatrix.dotProduct inp.params.k (inp.secret.getD i [])
        (challengeIntList inp.params.k challenge)

/-- Compute the commitment and shifted response, retaining responses only when `β ≤ γ` and they
lie in the inner box. A short hash result is padded with false bits, and excess bits are ignored. -/
def lyubashevskySignPostprocess (hash : List Bool × List Bool → List Bool)
    (input : LyubashevskySignInput × List ℤ) : Option (List Bool × List Bool) :=
  let (inp, _) := input
  let commitment := lyubashevskySignCommitment input
  let response := lyubashevskySignResponse (input, hash (inp.msg, commitment))
  if decide (inp.params.β ≤ inp.params.γ) &&
      inBoxList inp.params.m (inp.params.γ - inp.params.β) response then
    some (commitment, encList encIntBin response)
  else none

/-- Polynomial-time computation of the native commitment. -/
@[fun_prop]
theorem computableInPolyTime_lyubashevskySignCommitment :
    ComputableInPolyTime lyubashevskySignCommitment
      encLyubashevskySignWithRandomness encBits := by
  unfold lyubashevskySignCommitment encLyubashevskySignWithRandomness
  fun_prop

/-- Polynomial-time computation of the native response. -/
@[fun_prop]
theorem computableInPolyTime_lyubashevskySignResponse :
    ComputableInPolyTime lyubashevskySignResponse
      (encProd encLyubashevskySignWithRandomness encBits)
      (encList encIntBin) := by
  unfold lyubashevskySignResponse encLyubashevskySignWithRandomness
  fun_prop

/-- The actual signing postprocessing is polynomial-time for a polynomial-time hash. -/
@[fun_prop]
theorem computableInPolyTime_lyubashevskySignPostprocess
    {hash : List Bool × List Bool → List Bool}
    (hhash : ComputableInPolyTime hash (encProd encBits encBits) encBits) :
    ComputableInPolyTime (lyubashevskySignPostprocess hash)
      encLyubashevskySignWithRandomness encCommitResponseOrAbort := by
  unfold lyubashevskySignPostprocess encLyubashevskySignWithRandomness
  fun_prop

/-- One native signing attempt, with `m * width` independent fair bits. -/
noncomputable def lyubashevskySignAttemptNative (hash : List Bool × List Bool → List Bool)
    (input : LyubashevskySignInput) : ProbComp (Option (List Bool × List Bool)) :=
  (fun r => lyubashevskySignPostprocess hash (input, r)) <$>
    sampleIntBoxList input.params.γ input.params.m input.params.width

/-- Uniform strict-PPT efficiency of the signing attempt, including its failure result. -/
theorem isPPTOn_lyubashevskySignAttemptNative
    {hash : List Bool × List Bool → List Bool}
    (hhash : ComputableInPolyTime hash (encProd encBits encBits) encBits) :
    IsPPTOn encLyubashevskySignInput encCommitResponseOrAbort
      (lyubashevskySignAttemptNative hash) := by
  refine (isPPTOn_sampleIntBoxList ?_ ?_ ?_).map_with
    (computableInPolyTime_lyubashevskySignPostprocess hhash)
  all_goals fun_prop

/-- Canonical native input for a typed secret and public matrix. The public `T = A S` matrix
is not needed by signing. -/
def lyubashevskySignInput (p : LyubashevskyParams)
    (S : Matrix (Fin p.m) (Fin p.k) ℤ)
    (A : Matrix (Fin p.n) (Fin p.m) (ZMod p.q)) (msg : List Bool) :
    LyubashevskySignInput :=
  ⟨p, List.ofFn fun i => List.ofFn (S i),
    List.ofFn fun i => List.ofFn fun j => ZMod.cast (A i j), msg⟩

/-- The typed challenge function actually implemented by the native hash call. -/
def lyubashevskyNativeHash (hash : List Bool × List Bool → List Bool)
    (p : LyubashevskyParams) (query : List Bool × (Fin p.n → ZMod p.q)) : BitString p.k :=
  fun i => (hash (query.1, encZModVec p.n p.q query.2)).getD i.val false

/-- Serialize a typed signature; the outer `none` is preserved. -/
def lyubashevskySignatureWords (p : LyubashevskyParams)
    (sig : Option ((Fin p.n → ZMod p.q) × (Fin p.m → ℤ))) :
    Option (List Bool × List Bool) :=
  sig.map fun (w, z) => (encZModVec p.n p.q w, encList encIntBin (List.ofFn z))

/-- Commitment computation agrees with the typed matrix product on canonical inputs. -/
theorem lyubashevskySignCommitment_ofFn (p : LyubashevskyParams)
    (S : Matrix (Fin p.m) (Fin p.k) ℤ)
    (A : Matrix (Fin p.n) (Fin p.m) (ZMod p.q)) (msg : List Bool) (r : Fin p.m → ℤ) :
    lyubashevskySignCommitment (lyubashevskySignInput p S A msg, List.ofFn r) =
      encZModVec p.n p.q (A *ᵥ (Int.cast ∘ r)) := by
  dsimp only [lyubashevskySignCommitment, lyubashevskySignInput]
  change encList encIntBin _ = encList encIntBin _
  apply congrArg (encList encIntBin)
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  conv_rhs => rw [List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, zmodReduce_eq_cast, ListMatrix.intCast_dotProduct_matrix_ofFn A r i]

/-- Response computation agrees with the typed integer matrix product on canonical inputs. -/
theorem lyubashevskySignResponse_ofFn (p : LyubashevskyParams)
    (S : Matrix (Fin p.m) (Fin p.k) ℤ)
    (A : Matrix (Fin p.n) (Fin p.m) (ZMod p.q)) (msg : List Bool) (r : Fin p.m → ℤ)
    (challenge : List Bool) :
    lyubashevskySignResponse ((lyubashevskySignInput p S A msg, List.ofFn r), challenge) =
      List.ofFn (r + S *ᵥ lyubashevskyChallenge
        (fun i : Fin p.k => challenge.getD i.val false)) := by
  have hc : challengeIntList p.k challenge = List.ofFn
      (lyubashevskyChallenge (fun i : Fin p.k => challenge.getD i.val false)) := by
    unfold challengeIntList lyubashevskyChallenge
    rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
    rfl
  dsimp only [lyubashevskySignResponse, lyubashevskySignInput]
  rw [hc, ← List.map_coe_finRange_eq_range, List.map_map]
  conv_rhs => rw [List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    i.isLt, ↓reduceDIte, Option.getD_some]
  rw [ListMatrix.dotProduct_ofFn]
  rfl

/-- Native postprocessing has exactly the deterministic signing-step semantics. -/
theorem lyubashevskySignPostprocess_ofFn (hash : List Bool × List Bool → List Bool)
    (p : LyubashevskyParams) (S : Matrix (Fin p.m) (Fin p.k) ℤ)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (msg : List Bool) (r : Fin p.m → ℤ) :
    lyubashevskySignPostprocess hash (lyubashevskySignInput p S y.1 msg, List.ofFn r) =
      lyubashevskySignatureWords p
        (fsAbortSignStep (lyubashevskyFamily p) (lyubashevskyNativeHash hash p) S y msg
          (y.1 *ᵥ (Int.cast ∘ r), r)) := by
  change (if decide (p.β ≤ p.γ) && inBoxList p.m (p.γ - p.β)
    (lyubashevskySignResponse ((lyubashevskySignInput p S y.1 msg, List.ofFn r),
      hash (msg, lyubashevskySignCommitment (lyubashevskySignInput p S y.1 msg, List.ofFn r))))
    then some (lyubashevskySignCommitment (lyubashevskySignInput p S y.1 msg, List.ofFn r),
      encList encIntBin (lyubashevskySignResponse
        ((lyubashevskySignInput p S y.1 msg, List.ofFn r),
          hash (msg, lyubashevskySignCommitment (lyubashevskySignInput p S y.1 msg, List.ofFn r)))))
    else none) = _
  rw [lyubashevskySignCommitment_ofFn, lyubashevskySignResponse_ofFn, inBoxList_ofFn]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> simp only [lyubashevskySignatureWords, fsAbortSignStep, lyubashevskyFamily,
    lyubashevsky] <;> split_ifs <;> first | rfl | contradiction

/-- One native attempt approximates the exact signing law, preserving rejection and aborts. -/
theorem closeTo_lyubashevskySignAttemptNative (hash : List Bool × List Bool → List Bool)
    (p : LyubashevskyParams) (S : Matrix (Fin p.m) (Fin p.k) ℤ)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (msg : List Bool) :
    CloseTo
      ((lyubashevskySignAttempt p.n p.m p.k p.q p.γ p.β
        (lyubashevskyNativeHash hash p) S y msg).map (lyubashevskySignatureWords p))
      (ProbComp.eval (lyubashevskySignAttemptNative hash (lyubashevskySignInput p S y.1 msg)))
      ((p.m : ℝ≥0∞) * ((2 * p.γ + 1 : ℝ≥0∞) / 2 ^ p.width)) := by
  let post (r : Fin p.m → ℤ) :=
    lyubashevskySignPostprocess hash (lyubashevskySignInput p S y.1 msg, List.ofFn r)
  have hideal :
      (lyubashevskySignAttempt p.n p.m p.k p.q p.γ p.β
        (lyubashevskyNativeHash hash p) S y msg).map (lyubashevskySignatureWords p) =
      (PMF.uniformOfFinset (intBox (Fin p.m) p.γ) (intBox_nonempty p.γ)).map post := by
    simp only [lyubashevskySignAttempt, fsAbortSignAttempt, lyubashevsky, PMF.map_comp]
    congr 1 with r : 1
    exact (lyubashevskySignPostprocess_ofFn hash p S y msg r).symm
  have hreal :
      ProbComp.eval (lyubashevskySignAttemptNative hash (lyubashevskySignInput p S y.1 msg)) =
      (ProbComp.eval (sampleIntBoxVec p.γ p.m p.width)).map post := by
    change ProbComp.eval
      ((fun r => lyubashevskySignPostprocess hash (lyubashevskySignInput p S y.1 msg, r)) <$>
        sampleIntBoxList p.γ p.m p.width) = _
    rw [ProbComp.eval_map, eval_sampleIntBoxList_eq_map_ofFn, PMF.map_comp]
    rfl
  rw [hideal, hreal]
  exact (closeTo_uniform_intBox_sampleIntBoxVec p.γ p.m p.width).map post

/-- Sample every attempt and return the first successful signature. Charging the entire list
makes the deterministic attempt budget explicit even after an early success. -/
noncomputable def lyubashevskySignBoundedNative (hash : List Bool × List Bool → List Bool)
    (input : LyubashevskySignInput × ℕ) : ProbComp (Option (List Bool × List Bool)) :=
  (fun attempts => (attempts.find? Option.isSome).getD none) <$>
    OracleComp.replicate input.2 (lyubashevskySignAttemptNative hash input.1)

/-- The bounded signer is uniformly strict PPT when its attempt budget is unary. -/
theorem isPPTOn_lyubashevskySignBoundedNative
    {hash : List Bool × List Bool → List Bool}
    (hhash : ComputableInPolyTime hash (encProd encBits encBits) encBits) :
    IsPPTOn (encProd encLyubashevskySignInput encUnary)
      encCommitResponseOrAbort (lyubashevskySignBoundedNative hash) := by
  have hattempt := (isPPTOn_lyubashevskySignAttemptNative hhash).preprocess
    (ComputableInPolyTime.fst encLyubashevskySignInput encUnary)
  exact (hattempt.replicate (ComputableInPolyTime.snd _ _)).map (by polytime)

/-- `K` native attempts differ from the exact bounded signing law by at most `K` times the
one-attempt box-sampling error. No signature or abort outcome is conditioned away. -/
theorem closeTo_lyubashevskySignBoundedNative (hash : List Bool × List Bool → List Bool)
    (p : LyubashevskyParams) (S : Matrix (Fin p.m) (Fin p.k) ℤ)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (msg : List Bool) (K : ℕ) :
    CloseTo
      ((lyubashevskySignBounded p.n p.m p.k p.q p.γ p.β
        (lyubashevskyNativeHash hash p) K S y msg).map (lyubashevskySignatureWords p))
      (ProbComp.eval (lyubashevskySignBoundedNative hash
        (lyubashevskySignInput p S y.1 msg, K)))
      ((K : ℝ≥0∞) * ((p.m : ℝ≥0∞) * ((2 * p.γ + 1 : ℝ≥0∞) / 2 ^ p.width))) := by
  have h := CloseTo.iid_replicate
    (prog := lyubashevskySignAttemptNative hash (lyubashevskySignInput p S y.1 msg))
    (closeTo_lyubashevskySignAttemptNative hash p S y msg) K
  have hm := h.map (fun attempts => (attempts.find? Option.isSome).getD none)
  rw [lyubashevskySignBoundedNative, ProbComp.eval_map]
  unfold lyubashevskySignBounded lyubashevskySignatureWords
  rw [fsAbortSignBounded_map_eq_iid]
  unfold lyubashevskySignatureWords lyubashevskySignAttempt at hm
  simpa only [PMF.map_comp, Function.comp_def] using hm

/-- The real signer's failure probability is bounded by exact all-attempt rejection plus the
explicit fair-bit sampling error. The hash may depend on the commitment. -/
theorem lyubashevskySignBoundedNative_none_le (hash : List Bool × List Bool → List Bool)
    (p : LyubashevskyParams) (S : Matrix (Fin p.m) (Fin p.k) ℤ)
    (y : Matrix (Fin p.n) (Fin p.m) (ZMod p.q) × Matrix (Fin p.n) (Fin p.k) (ZMod p.q))
    (msg : List Bool) (K : ℕ) :
    ProbComp.eval (lyubashevskySignBoundedNative hash
        (lyubashevskySignInput p S y.1 msg, K)) none ≤
      (lyubashevskySignAttempt p.n p.m p.k p.q p.γ p.β
        (lyubashevskyNativeHash hash p) S y msg none) ^ K +
      (K : ℝ≥0∞) * ((p.m : ℝ≥0∞) * ((2 * p.γ + 1 : ℝ≥0∞) / 2 ^ p.width)) := by
  have h := (closeTo_lyubashevskySignBoundedNative hash p S y msg K).symm {none}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply] at h
  have hpre : (lyubashevskySignatureWords p) ⁻¹' {none} = {none} := by
    ext (_ | _) <;> simp [lyubashevskySignatureWords]
  simpa only [hpre, PMF.toOuterMeasure_apply_singleton, lyubashevskySignBounded_apply_none] using h

end SignatureEfficient

/-! ### General parameter schedules and prime-modulus family with negligible failure -/

section SignatureParameters

open Probability Probability.PMF Turing.MultiTapeTM Interactive
open scoped ENNReal NNReal _root_.Matrix

attribute [local irreducible] bertrandPrime lyubashevskySignBoundedNative

/-- For any polynomial-time parameter schedule `p : ℕ → LyubashevskyParams` and unary attempt
schedule `K : ℕ → ℕ`, the instantiated native bounded signer is uniformly strict PPT jointly in
unary security parameter and raw matrix/message sizes. -/
theorem isPPTOn_lyubashevskySignSchedule
    {p : ℕ → LyubashevskyParams} {K : ℕ → ℕ}
    {hash : List Bool × List Bool → List Bool}
    (hp : ComputableInPolyTime p encUnary encLyubashevskyParams)
    (hK : ComputableInPolyTime K encUnary encUnary)
    (hhash : ComputableInPolyTime hash (encProd encBits encBits) encBits) :
    IsPPTOn
      (encProd encUnary
        (encProd (encList (encList encIntBin)) (encProd (encList (encList encIntBin)) encBits)))
      encCommitResponseOrAbort
      (fun input : ℕ × List (List ℤ) × List (List ℤ) × List Bool =>
        let (security, secret, matrix, msg) := input
        lyubashevskySignBoundedNative hash
          (⟨p security, secret, matrix, msg⟩, K security)) := by
  have _ := isPPTOn_lyubashevskySignBoundedNative hhash
  realize_ppt

/-- For any parameter schedule `p : ℕ → LyubashevskyParams`, attempt schedule `K : ℕ → ℕ`, and
secret norm bound `η : ℕ → ℕ` satisfying `2 * β ≤ γ`, `k * η ≤ β`, single-attempt rejection bound
`4 * m * β / (2 * γ + 1) ≤ c` with `c < 1`, `λ ≤ K λ`, and negligible fair-bit sampling error
`K * m * (2 * γ + 1) / 2 ^ width`, the native bounded signer has negligible failure uniformly over
bounded secret matrices, public matrices, messages, and deterministic hashes. -/
theorem negligible_lyubashevskySignSchedule_failure
    {p : ℕ → LyubashevskyParams} {K η : ℕ → ℕ} {c : ℝ≥0}
    (hc : c < 1)
    (hβ : ∀ security, 2 * (p security).β ≤ (p security).γ)
    (hη : ∀ security, (p security).k * η security ≤ (p security).β)
    (habort : ∀ security,
      (4 * ((p security).m : ℝ≥0) * (p security).β) / (2 * (p security).γ + 1) ≤ c)
    (hK : ∀ security, security ≤ K security)
    (hsamp : Negligible fun security =>
      (K security : ℝ≥0) * (p security).m * (2 * (p security).γ + 1) /
        2 ^ (p security).width)
    (S : (security : ℕ) → Matrix (Fin (p security).m) (Fin (p security).k) ℤ)
    (hS : ∀ security i j, |S security i j| ≤ (η security : ℤ))
    (A : (security : ℕ) →
      Matrix (Fin (p security).n) (Fin (p security).m) (ZMod (p security).q))
    (hash : List Bool × List Bool → List Bool) (msg : ℕ → List Bool) :
    Negligible (fun security =>
      (ProbComp.eval (lyubashevskySignBoundedNative hash
        (lyubashevskySignInput (p security)
          (S security) (A security) (msg security), K security)) none).toNNReal) := by
  apply negligible_of_le ((negligible_geometric hc).add_fun hsamp)
  intro security
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  refine (lyubashevskySignBoundedNative_none_le hash (p security)
    (S security) (A security, 0) (msg security) (K security)).trans ?_
  have h1 : lyubashevskySignAttempt (p security).n (p security).m (p security).k
      (p security).q (p security).γ (p security).β
      (lyubashevskyNativeHash hash (p security)) (S security) (A security, 0) (msg security)
      none ≤ (c : ℝ≥0∞) := by
    refine (lyubashevskySignAttempt_none_le (hβ security) (hη security) (hS security)
      (A security, 0) (lyubashevskyNativeHash hash (p security)) (msg security)).trans ?_
    have hcoe : (4 * ((p security).m : ℝ≥0∞) * (p security).β) / (2 * (p security).γ + 1) =
        (((4 * ((p security).m : ℝ≥0) * (p security).β) / (2 * (p security).γ + 1) : ℝ≥0) :
          ℝ≥0∞) := by
      rw [ENNReal.coe_div (by positivity)]
      push_cast
      rfl
    rw [hcoe]
    exact ENNReal.coe_le_coe.mpr (habort security)
  have hpow : ((c : ℝ≥0∞) ^ K security) ≤ ((c ^ security : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_pow]
    exact ENNReal.coe_le_coe.mpr (pow_le_pow_of_le_one zero_le hc.le (hK security))
  have hs : (K security : ℝ≥0∞) *
      (((p security).m : ℝ≥0∞) * ((2 * (p security).γ + 1 : ℝ≥0∞) / 2 ^ (p security).width)) =
      (((K security : ℝ≥0) * (p security).m * (2 * (p security).γ + 1) /
        2 ^ (p security).width : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by positivity)]
    push_cast
    simp only [div_eq_mul_inv, mul_assoc]
  rw [ENNReal.coe_add, hs]
  exact add_le_add ((pow_le_pow_left h1 _).trans hpow) le_rfl

/-- Explicit prime-modulus signing parameter schedule: at `t = security + 1`, sets
`n = k = β = t`, `m = 14 * t * (Nat.log 2 t + 1)`, `γ = 4 * m * t`,
`width = t + Nat.log 2 (t * m * (2 * γ + 1)) + 4`, and prime modulus
`q = bertrandPrime (2 * γ * t ^ 2) ∈ (2 * γ * t ^ 2, 4 * γ * t ^ 2]`. Every index satisfies
`q.Prime`, `2 * γ < q`, `(2 * (γ - β) + k) * t ^ 2 < q`, `2 * γ + 1 < 2 ^ width`, and
`2 ^ (security + 1) * q ^ n ≤ 3 ^ m`. No computational hardness of the resulting SIS instances is
asserted here. -/
@[expose] def lyubashevskySigningParams (security : ℕ) : LyubashevskyParams :=
  let t := security + 1
  let m := 14 * t * (Nat.log 2 t + 1)
  let γ := 4 * m * t
  { n := t
    m := m
    k := t
    width := t + Nat.log 2 (t * m * (2 * γ + 1)) + 4
    q := bertrandPrime (2 * γ * t ^ 2)
    γ := γ
    β := t }

private theorem two_mul_γ_mul_sq_ne_zero (security : ℕ) :
    2 * (lyubashevskySigningParams security).γ * (security + 1) ^ 2 ≠ 0 := by
  dsimp only [lyubashevskySigningParams]
  positivity

/-- The modulus `(lyubashevskySigningParams security).q` is prime for every `security : ℕ`. -/
theorem prime_q_lyubashevskySigningParams (security : ℕ) :
    (lyubashevskySigningParams security).q.Prime :=
  (bertrandPrime_spec (two_mul_γ_mul_sq_ne_zero security)).1

instance fact_prime_q_lyubashevskySigningParams (security : ℕ) :
    Fact (lyubashevskySigningParams security).q.Prime :=
  ⟨prime_q_lyubashevskySigningParams security⟩

/-- Bertrand selection places `(lyubashevskySigningParams security).q` strictly above
`2 * γ * (security + 1) ^ 2`. -/
theorem two_mul_γ_mul_sq_lt_q_lyubashevskySigningParams (security : ℕ) :
    2 * (lyubashevskySigningParams security).γ * (security + 1) ^ 2 <
      (lyubashevskySigningParams security).q :=
  (bertrandPrime_spec (two_mul_γ_mul_sq_ne_zero security)).2.1

/-- Every index of `lyubashevskySigningParams` satisfies the commitment-injectivity condition
`2 * γ < q` required by the random-oracle programming and simulation bounds in `Signature.lean`. -/
theorem two_mul_γ_lt_q_lyubashevskySigningParams (security : ℕ) :
    2 * (lyubashevskySigningParams security).γ < (lyubashevskySigningParams security).q := by
  calc
    2 * (lyubashevskySigningParams security).γ
        ≤ 2 * (lyubashevskySigningParams security).γ * (security + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    _ < (lyubashevskySigningParams security).q :=
      two_mul_γ_mul_sq_lt_q_lyubashevskySigningParams security

private theorem two_mul_β_le_γ_lyubashevskySigningParams (security : ℕ) :
    2 * (lyubashevskySigningParams security).β ≤ (lyubashevskySigningParams security).γ := by
  dsimp only [lyubashevskySigningParams]
  have hm : 0 < 14 * (security + 1) * (Nat.log 2 (security + 1) + 1) := by positivity
  nlinarith

/-- The homogeneous fork-extraction SIS norm bound `2 * (γ - β) + k` (`η = 1`) scales quadratically
below the modulus `q` across all `security : ℕ`. -/
theorem extracted_sis_bound_mul_sq_lt_q_lyubashevskySigningParams (security : ℕ) :
    let p := lyubashevskySigningParams security
    (2 * (p.γ - p.β) + p.k) * (security + 1) ^ 2 < p.q := by
  dsimp only
  have hβ := two_mul_β_le_γ_lyubashevskySigningParams security
  have hk : (lyubashevskySigningParams security).k = (lyubashevskySigningParams security).β := rfl
  refine (Nat.mul_le_mul_right _ ?_).trans_lt
    (two_mul_γ_mul_sq_lt_q_lyubashevskySigningParams security)
  omega

/-- Bertrand selection bounds
`(lyubashevskySigningParams security).q ≤ 4 * γ * (security + 1) ^ 2`. -/
theorem q_le_four_mul_γ_mul_sq_lyubashevskySigningParams (security : ℕ) :
    (lyubashevskySigningParams security).q ≤
      4 * (lyubashevskySigningParams security).γ * (security + 1) ^ 2 :=
  ((bertrandPrime_spec (two_mul_γ_mul_sq_ne_zero security)).2.2).trans_eq <| by
    dsimp only [lyubashevskySigningParams]
    ring

/-- For every `security : ℕ`, `2 ^ (security + 1) * q ^ n ≤ 3 ^ m`, ensuring that the ternary
(`η = 1`) secret-prediction loss `k * q ^ n / 3 ^ m` and LHL collision ratio `q ^ n / (2γ + 1) ^ m`
decay exponentially rather than diverging. -/
theorem two_pow_mul_q_pow_le_three_pow_m_lyubashevskySigningParams (security : ℕ) :
    2 ^ (security + 1) *
      (lyubashevskySigningParams security).q ^ (lyubashevskySigningParams security).n ≤
      3 ^ (lyubashevskySigningParams security).m := by
  set t := security + 1
  set L := Nat.log 2 t + 1
  have hq4 := q_le_four_mul_γ_mul_sq_lyubashevskySigningParams security
  have ht : t ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  have hL : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have h32 (r : ℕ) (hr : 1 ≤ r) : 448 * 32 ^ r ≤ 3 ^ (14 * r) := by
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ r _ ih =>
      calc
        448 * 32 ^ (r + 1) = 32 * (448 * 32 ^ r) := by ring
        _ ≤ 32 * 3 ^ (14 * r) := Nat.mul_le_mul_left 32 ih
        _ ≤ 3 ^ 14 * 3 ^ (14 * r) := Nat.mul_le_mul_right _ (by decide)
        _ = 3 ^ (14 * (r + 1)) := by
          rw [← pow_add]
          ring_nf
  have h2q : 2 * (lyubashevskySigningParams security).q ≤ 3 ^ (14 * L) := by
    calc
      2 * (lyubashevskySigningParams security).q
          ≤ 2 * (4 * (lyubashevskySigningParams security).γ * t ^ 2) := Nat.mul_le_mul_left 2 hq4
      _ = 448 * (t ^ 4 * L) := by
          dsimp only [lyubashevskySigningParams]
          ring
      _ ≤ 448 * ((2 ^ L) ^ 4 * 2 ^ L) :=
          Nat.mul_le_mul_left 448 (Nat.mul_le_mul (Nat.pow_le_pow_left ht 4) hL)
      _ = 448 * 32 ^ L := by
          have hpow : (2 ^ L) ^ 4 * 2 ^ L = 32 ^ L := by
            rw [← pow_mul, ← pow_add, show L * 4 + L = 5 * L by omega, pow_mul]
            norm_num
          rw [hpow]
      _ ≤ 3 ^ (14 * L) := h32 L (Nat.succ_le_succ (Nat.zero_le _))
  calc
    2 ^ t * (lyubashevskySigningParams security).q ^ t
        = (2 * (lyubashevskySigningParams security).q) ^ t := (Nat.mul_pow _ _ _).symm
    _ ≤ (3 ^ (14 * L)) ^ t := Nat.pow_le_pow_left h2q t
    _ = 3 ^ (14 * t * L) := by
      rw [← pow_mul]
      ring_nf

/-- The prime-modulus parameter schedule is computable in polynomial time from unary `security`. -/
@[fun_prop]
theorem computableInPolyTime_lyubashevskySigningParams :
    ComputableInPolyTime lyubashevskySigningParams encUnary encLyubashevskyParams := by
  have hsq : ComputableInPolyTime (fun security : ℕ => (security + 1) ^ 2) encUnary encUnary :=
    (ComputableInPolyTime.unary_pow 2).comp (by fun_prop)
  unfold lyubashevskySigningParams
  fun_prop

/-- The instantiated signer is strict PPT jointly in unary security and raw matrix/message
sizes. No polynomial-length assumption on an arbitrary message sequence is implicit here; this
certifies signing execution efficiency only, not SIS hardness or EUF-CMA security. -/
theorem isPPTOn_lyubashevskySigningParams
    {hash : List Bool × List Bool → List Bool}
    (hhash : ComputableInPolyTime hash (encProd encBits encBits) encBits) :
    IsPPTOn
      (encProd encUnary
        (encProd (encList (encList encIntBin)) (encProd (encList (encList encIntBin)) encBits)))
      encCommitResponseOrAbort
      (fun input : ℕ × List (List ℤ) × List (List ℤ) × List Bool =>
        let (security, secret, matrix, msg) := input
        lyubashevskySignBoundedNative hash
          (⟨lyubashevskySigningParams security, secret, matrix, msg⟩, security + 1)) :=
  isPPTOn_lyubashevskySignSchedule (p := lyubashevskySigningParams)
    (K := fun security => security + 1)
    computableInPolyTime_lyubashevskySigningParams (by fun_prop) hhash

private theorem lyubashevskySigningParams_abort_ratio_le (security : ℕ) :
    (4 * ((lyubashevskySigningParams security).m : ℝ≥0) *
      (lyubashevskySigningParams security).β) /
      (2 * (lyubashevskySigningParams security).γ + 1) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity), ← NNReal.coe_le_coe]
  dsimp only [lyubashevskySigningParams]
  push_cast
  linarith

/-- At the chosen radius every exact signing attempt fails with probability at most one half,
uniformly over the deterministic hash and message. -/
theorem lyubashevskySigningParams_attempt_none_le (security : ℕ)
    {S : Matrix (Fin (lyubashevskySigningParams security).m)
      (Fin (lyubashevskySigningParams security).k) ℤ}
    (hS : ∀ i j, |S i j| ≤ 1)
    (y : Matrix (Fin (lyubashevskySigningParams security).n)
        (Fin (lyubashevskySigningParams security).m)
        (ZMod (lyubashevskySigningParams security).q) ×
      Matrix (Fin (lyubashevskySigningParams security).n)
        (Fin (lyubashevskySigningParams security).k)
        (ZMod (lyubashevskySigningParams security).q))
    (hash : List Bool × List Bool → List Bool) (msg : List Bool) :
    let p := lyubashevskySigningParams security
    lyubashevskySignAttempt p.n p.m p.k p.q p.γ p.β
      (lyubashevskyNativeHash hash p) S y msg none ≤ (1 / 2 : ℝ≥0∞) := by
  dsimp only
  have hβ := two_mul_β_le_γ_lyubashevskySigningParams security
  have hη : (lyubashevskySigningParams security).k * 1 ≤
      (lyubashevskySigningParams security).β := Nat.mul_one _ ▸ le_rfl
  refine (lyubashevskySignAttempt_none_le hβ hη hS y
    (lyubashevskyNativeHash hash (lyubashevskySigningParams security)) msg).trans ?_
  have hcoe : (4 * ((lyubashevskySigningParams security).m : ℝ≥0∞) *
        (lyubashevskySigningParams security).β) /
        (2 * (lyubashevskySigningParams security).γ + 1) =
      (((4 * ((lyubashevskySigningParams security).m : ℝ≥0) *
        (lyubashevskySigningParams security).β) /
        (2 * (lyubashevskySigningParams security).γ + 1) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by positivity)]
    push_cast
    rfl
  rw [hcoe, show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num]
  exact ENNReal.coe_le_coe.mpr (lyubashevskySigningParams_abort_ratio_le security)

/-- Explicit native failure bound. The matrix/message lengths and deterministic hash are
unrestricted for this probability estimate; efficiency is supplied separately above. -/
theorem lyubashevskySigningParams_failure_le (security : ℕ)
    {S : Matrix (Fin (lyubashevskySigningParams security).m)
      (Fin (lyubashevskySigningParams security).k) ℤ}
    (hS : ∀ i j, |S i j| ≤ 1)
    (A : Matrix (Fin (lyubashevskySigningParams security).n)
      (Fin (lyubashevskySigningParams security).m)
      (ZMod (lyubashevskySigningParams security).q))
    (hash : List Bool × List Bool → List Bool) (msg : List Bool) :
    let p := lyubashevskySigningParams security
    ProbComp.eval (lyubashevskySignBoundedNative hash
      (lyubashevskySignInput p S A msg, security + 1)) none ≤
      (1 / 2 : ℝ≥0∞) ^ (security + 1) +
        (security + 1 : ℝ≥0∞) * p.m * (2 * p.γ + 1) / 2 ^ p.width := by
  dsimp only
  have h1 := lyubashevskySigningParams_attempt_none_le security hS (A, 0) hash msg
  dsimp only at h1
  have hbound := lyubashevskySignBoundedNative_none_le hash (lyubashevskySigningParams security)
    S (A, 0) msg (security + 1)
  dsimp only at hbound
  have hrhs :
      ((security + 1 : ℕ) : ℝ≥0∞) *
        (((lyubashevskySigningParams security).m : ℝ≥0∞) *
          ((2 * (lyubashevskySigningParams security).γ + 1 : ℝ≥0∞) /
            2 ^ (lyubashevskySigningParams security).width)) =
      (security + 1 : ℝ≥0∞) * (lyubashevskySigningParams security).m *
        (2 * (lyubashevskySigningParams security).γ + 1) /
        2 ^ (lyubashevskySigningParams security).width := by
    set w := (lyubashevskySigningParams security).width
    rw [Nat.cast_add, Nat.cast_one]
    simp only [div_eq_mul_inv, mul_assoc]
  rw [hrhs] at hbound
  exact hbound.trans (add_le_add (pow_le_pow_left h1 _) le_rfl)

private theorem sampling_mul_two_pow_lt_two_pow_width (security : ℕ) :
    let p := lyubashevskySigningParams security
    ((security + 1) * p.m * (2 * p.γ + 1)) * 2 ^ (security + 4) < 2 ^ p.width := by
  dsimp only
  set N := (security + 1) * (lyubashevskySigningParams security).m *
    (2 * (lyubashevskySigningParams security).γ + 1)
  have hN : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hw : (lyubashevskySigningParams security).width = (Nat.log 2 N + 1) + (security + 4) := by
    dsimp only [lyubashevskySigningParams, N]
    omega
  rw [hw, pow_add 2 (Nat.log 2 N + 1) (security + 4)]
  exact Nat.mul_lt_mul_of_pos_right hN (Nat.two_pow_pos (security + 4))

/-- Every index of `lyubashevskySigningParams` allocates enough coin bits per coordinate to cover
the entire outer box interval `[-γ, γ]` (`2 * γ + 1 < 2 ^ width`). -/
theorem box_card_lt_two_pow_width_lyubashevskySigningParams (security : ℕ) :
    let p := lyubashevskySigningParams security
    2 * p.γ + 1 < 2 ^ p.width := by
  dsimp only
  have hm : 1 ≤ (security + 1) * (lyubashevskySigningParams security).m := by
    dsimp only [lyubashevskySigningParams]
    exact Nat.succ_le_of_lt (by positivity)
  calc
    2 * (lyubashevskySigningParams security).γ + 1
        = 1 * (2 * (lyubashevskySigningParams security).γ + 1) := (Nat.one_mul _).symm
    _ ≤ ((security + 1) * (lyubashevskySigningParams security).m) *
        (2 * (lyubashevskySigningParams security).γ + 1) := Nat.mul_le_mul_right _ hm
    _ ≤ ((security + 1) * (lyubashevskySigningParams security).m *
        (2 * (lyubashevskySigningParams security).γ + 1)) * 2 ^ (security + 4) :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (security + 4))
    _ < 2 ^ (lyubashevskySigningParams security).width :=
      sampling_mul_two_pow_lt_two_pow_width security

private theorem sampling_ratio_le_half_pow (security : ℕ) :
    ((security + 1 : ℕ) : ℝ≥0) * (lyubashevskySigningParams security).m *
      (2 * (lyubashevskySigningParams security).γ + 1) /
      2 ^ (lyubashevskySigningParams security).width ≤ (1 / 2 : ℝ≥0) ^ (security + 4) := by
  have hlt : (((security + 1) * (lyubashevskySigningParams security).m *
      (2 * (lyubashevskySigningParams security).γ + 1)) * 2 ^ (security + 4) : ℝ≥0) ≤
      2 ^ (lyubashevskySigningParams security).width := by
    exact_mod_cast (sampling_mul_two_pow_lt_two_pow_width security).le
  set w := (lyubashevskySigningParams security).width
  rw [one_div, inv_pow, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow] using hlt

/-- The explicit native failure bound of `lyubashevskySigningParams` is strictly below `1` (at
most `9 / 16`) at every `security : ℕ`, so the availability bound is never vacuous. -/
theorem lyubashevskySigningParams_failure_lt_one (security : ℕ)
    {S : Matrix (Fin (lyubashevskySigningParams security).m)
      (Fin (lyubashevskySigningParams security).k) ℤ}
    (hS : ∀ i j, |S i j| ≤ 1)
    (A : Matrix (Fin (lyubashevskySigningParams security).n)
      (Fin (lyubashevskySigningParams security).m)
      (ZMod (lyubashevskySigningParams security).q))
    (hash : List Bool × List Bool → List Bool) (msg : List Bool) :
    let p := lyubashevskySigningParams security
    ProbComp.eval (lyubashevskySignBoundedNative hash
      (lyubashevskySignInput p S A msg, security + 1)) none < 1 := by
  dsimp only
  refine (lyubashevskySigningParams_failure_le security hS A hash msg).trans_lt ?_
  have hgeom : ((1 / 2 : ℝ≥0) ^ (security + 1)) ≤ (1 / 2 : ℝ≥0) := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ (Nat.zero_le security))
  have hsamp : ((security + 1 : ℕ) : ℝ≥0) * (lyubashevskySigningParams security).m *
      (2 * (lyubashevskySigningParams security).γ + 1) /
      2 ^ (lyubashevskySigningParams security).width ≤ (1 / 16 : ℝ≥0) := by
    refine (sampling_ratio_le_half_pow security).trans ?_
    calc
      (1 / 2 : ℝ≥0) ^ (security + 4) ≤ (1 / 2 : ℝ≥0) ^ 4 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      _ = 1 / 16 := by norm_num
  have hsum : ((1 / 2 : ℝ≥0) ^ (security + 1) +
      ((security + 1 : ℕ) : ℝ≥0) * (lyubashevskySigningParams security).m *
        (2 * (lyubashevskySigningParams security).γ + 1) /
        2 ^ (lyubashevskySigningParams security).width) < 1 :=
    (add_le_add hgeom hsamp).trans_lt (by norm_num)
  have hcoe : (1 / 2 : ℝ≥0∞) ^ (security + 1) +
      (security + 1 : ℝ≥0∞) * (lyubashevskySigningParams security).m *
        (2 * (lyubashevskySigningParams security).γ + 1) /
        2 ^ (lyubashevskySigningParams security).width =
      (((1 / 2 : ℝ≥0) ^ (security + 1) +
        ((security + 1 : ℕ) : ℝ≥0) * (lyubashevskySigningParams security).m *
          (2 * (lyubashevskySigningParams security).γ + 1) /
          2 ^ (lyubashevskySigningParams security).width : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_div (by positivity)]
    push_cast
    rfl
  rw [hcoe, ← ENNReal.coe_one]
  exact ENNReal.coe_lt_coe.mpr hsum

private theorem negligible_lyubashevskySigningParams_sampling :
    Negligible (fun security =>
      ((security + 1 : ℕ) : ℝ≥0) * (lyubashevskySigningParams security).m *
        (2 * (lyubashevskySigningParams security).γ + 1) /
        2 ^ (lyubashevskySigningParams security).width) :=
  negligible_of_le ((negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)).shift 4)
    sampling_ratio_le_half_pow

/-- Both the geometric retry term and the fair-bit sampling loss are negligible. -/
theorem negligible_lyubashevskySigningParams_bound :
    Negligible (fun security => (1 / 2 : ℝ≥0) ^ (security + 1) +
      (security + 1 : ℝ≥0) * (lyubashevskySigningParams security).m *
        (2 * (lyubashevskySigningParams security).γ + 1) /
          2 ^ (lyubashevskySigningParams security).width) := by
  have hgeom : Negligible (fun security => (1 / 2 : ℝ≥0) ^ (security + 1)) :=
    (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)).shift 1
  refine hgeom.add_fun ?_
  simpa only [Nat.cast_add, Nat.cast_one] using negligible_lyubashevskySigningParams_sampling

/-- For every bounded secret-matrix sequence and arbitrary public matrices/messages, the
actual native bounded signer has negligible failure. This is uniform over deterministic hashes;
no random-oracle security or computational SIS-hardness hypothesis is asserted. -/
theorem negligible_lyubashevskySigningParams_failure
    (S : (security : ℕ) → Matrix (Fin (lyubashevskySigningParams security).m)
      (Fin (lyubashevskySigningParams security).k) ℤ)
    (hS : ∀ security i j, |S security i j| ≤ 1)
    (A : (security : ℕ) →
      Matrix (Fin (lyubashevskySigningParams security).n)
        (Fin (lyubashevskySigningParams security).m)
        (ZMod (lyubashevskySigningParams security).q))
    (hash : List Bool × List Bool → List Bool) (msg : ℕ → List Bool) :
    Negligible (fun security =>
      (ProbComp.eval (lyubashevskySignBoundedNative hash
        (lyubashevskySignInput (lyubashevskySigningParams security)
          (S security) (A security) (msg security), security + 1)) none).toNNReal) :=
  negligible_lyubashevskySignSchedule_failure (p := lyubashevskySigningParams)
    (K := fun security => security + 1) (η := fun _ => 1) (c := 1 / 2)
    (by norm_num)
    two_mul_β_le_γ_lyubashevskySigningParams
    (fun _ => Nat.mul_one _ ▸ le_rfl)
    lyubashevskySigningParams_abort_ratio_le
    (fun security => Nat.le_succ security)
    negligible_lyubashevskySigningParams_sampling
    S (fun security i j => by simpa only [Nat.cast_one] using hS security i j) A hash msg

/-- Positive witness at `security = 0` (`t = 1`): `B_hom * t ^ 2 = 111 < 223 = q`, single-coordinate
sampling width covers the full box (`113 < 2 ^ 15`), and the native bounded signer has failure
probability bounded strictly below `1` on a nonzero ternary secret. -/
private example :
    let p := lyubashevskySigningParams 0
    (2 * (p.γ - p.β) + p.k) * (0 + 1) ^ 2 < p.q ∧
      2 * p.γ + 1 < 2 ^ p.width ∧
      (1 / 2 : ℝ≥0∞) ^ (0 + 1) +
        (0 + 1 : ℝ≥0∞) * p.m * (2 * p.γ + 1) / 2 ^ p.width < 1 ∧
      ProbComp.eval (lyubashevskySignBoundedNative (fun _ => [true])
        (lyubashevskySignInput p (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) [],
          0 + 1)) none < 1 := by
  dsimp only
  have hm : (lyubashevskySigningParams 0).m = 14 := by decide
  have hγ : (lyubashevskySigningParams 0).γ = 56 := by decide
  have hw : (lyubashevskySigningParams 0).width = 15 := by decide
  refine ⟨extracted_sis_bound_mul_sq_lt_q_lyubashevskySigningParams 0,
    box_card_lt_two_pow_width_lyubashevskySigningParams 0, ?_,
    lyubashevskySigningParams_failure_lt_one 0
      (fun _ _ => by simp only [Matrix.of_apply, abs_one, le_refl])
      (Matrix.of fun _ _ => 1) (fun _ => [true]) []⟩
  rw [hm, hγ, hw]
  push_cast
  rw [show (1 / 2 : ℝ≥0∞) ^ 1 + (0 + 1 : ℝ≥0∞) * 14 * (2 * 56 + 1) / 2 ^ 15 =
      ((8983 / 16384 : ℝ≥0) : ℝ≥0∞) by
    rw [pow_one, show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num,
      show (0 + 1 : ℝ≥0∞) * 14 * (2 * 56 + 1) / 2 ^ 15 =
        (((0 + 1 : ℝ≥0) * 14 * (2 * 56 + 1) / 2 ^ 15 : ℝ≥0) : ℝ≥0∞) by
        rw [ENNReal.coe_div (by positivity)]
        push_cast
        rfl,
      ← ENNReal.coe_add]
    exact congrArg ENNReal.ofNNReal (by norm_num), ← ENNReal.coe_one]
  exact ENNReal.coe_lt_coe.mpr (by norm_num)

end SignatureParameters

section SignatureParameterWitnesses

open scoped _root_.Matrix

/-- Negative witness against unscaled `q ≈ 4 * γ` schedules: for any odd modulus `q` (`Odd q`) and
norm threshold `B ≥ (q - 1) / 2`, every centered `ZMod q`-kernel vector `u = SIS.liftCentered v` of
any matrix `A` satisfies `∀ i, |u i| ≤ B` (and `v ≠ 0 → SIS.IsSolution A B u`), so at the unscaled
`security = 0` values `q = 109` and `B = 54 = 2 * (28 - 1)` every `1 × 7` matrix has an explicit
centered kernel SIS solution. -/
private example :
    (∀ {n m q B : ℕ}, Odd q → (q - 1) / 2 ≤ B →
      ∀ (A : Matrix (Fin n) (Fin m) (ZMod q)) (v : Fin m → ZMod q),
        v ≠ 0 → A *ᵥ v = 0 →
        (∀ i, |SIS.liftCentered v i| ≤ (B : ℤ)) ∧ SIS.IsSolution A B (SIS.liftCentered v)) ∧
    (Odd 109 ∧ (109 - 1) / 2 ≤ 2 * (28 - 1) ∧
      ∀ A : Matrix (Fin 1) (Fin 7) (ZMod 109),
        ∃ v : Fin 7 → ZMod 109, v ≠ 0 ∧ A *ᵥ v = 0 ∧
          SIS.IsSolution A (2 * (28 - 1)) (SIS.liftCentered v)) := by
  have hgen : ∀ {n m q B : ℕ}, Odd q → (q - 1) / 2 ≤ B →
      ∀ (A : Matrix (Fin n) (Fin m) (ZMod q)) (v : Fin m → ZMod q),
        v ≠ 0 → A *ᵥ v = 0 →
        (∀ i, |SIS.liftCentered v i| ≤ (B : ℤ)) ∧ SIS.IsSolution A B (SIS.liftCentered v) := by
    intro n m q B hodd hB A v hv0 hAv
    have : NeZero q := ⟨by
      obtain ⟨k, rfl⟩ := hodd
      omega⟩
    have hdiv : q / 2 = (q - 1) / 2 := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    have hnorm (i : Fin m) : |(v i).valMinAbs| ≤ (B : ℤ) := by
      have hle : (v i).valMinAbs.natAbs ≤ B :=
        (ZMod.natAbs_valMinAbs_le (v i)).trans (hdiv ▸ hB)
      exact Int.natCast_natAbs _ ▸ Int.ofNat_le.mpr hle
    exact ⟨hnorm, (SIS.isResidueSolution_iff_isSolution A B v).mp ⟨hv0, hnorm, hAv⟩⟩
  refine ⟨hgen, ⟨⟨54, by omega⟩, by decide, fun A => ?_⟩⟩
  by_cases h0 : A 0 0 = 0
  · let v : Fin 7 → ZMod 109 := Pi.single 0 1
    have hv0 : v ≠ 0 := fun h => by
      have h1 : (1 : ZMod 109) = 0 := by simpa [v] using congrFun h 0
      exact absurd h1 (by decide)
    have hAv : A *ᵥ v = 0 := by
      ext i
      rw [Subsingleton.elim i 0]
      simpa only [v, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] using h0
    exact ⟨v, hv0, hAv, (@hgen 1 7 109 (2 * (28 - 1)) ⟨54, by omega⟩ (by decide) A v hv0 hAv).2⟩
  · let v : Fin 7 → ZMod 109 := A 0 1 • Pi.single 0 1 - A 0 0 • Pi.single 1 1
    have hv0 : v ≠ 0 := fun h => h0 <| neg_eq_zero.mp <| by
      simpa [v, Pi.single_eq_of_ne (by decide : (1 : Fin 7) ≠ 0)] using congrFun h 1
    have hAv : A *ᵥ v = 0 := by
      ext i
      rw [Subsingleton.elim i 0]
      simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one,
        Pi.sub_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply]
      ring
    exact ⟨v, hv0, hAv, (@hgen 1 7 109 (2 * (28 - 1)) ⟨54, by omega⟩ (by decide) A v hv0 hAv).2⟩

end SignatureParameterWitnesses

end Cslib.Crypto.Protocols.SigmaProtocol

end
