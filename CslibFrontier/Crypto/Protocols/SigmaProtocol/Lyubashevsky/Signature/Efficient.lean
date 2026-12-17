/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Efficient
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.Probabilistic.IntBox
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.CloseTo.IntBox
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.ZMod.DotProduct
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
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

At security parameter `λ`, `lyubashevskySigningParams` sets `t = λ + 1`, dimensions
`n = m = k = t`, secret-entry bound one, rejection margin `β = t`, radius `γ = 4t²`, sampling
width `λ`, binary modulus `2^t`, and `t` signing attempts. The parameter construction and the
actual signer are polynomial-time jointly in unary `λ` and the encoded matrix/message input sizes,
and signing failure is negligible uniformly over bounded secret matrices, public matrices,
messages, and deterministic hashes. This is an availability result, not a SIS-hardness parameter
recommendation or a random-oracle signature security theorem.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.encLyubashevskySignWithRandomness`: the encoding of a
  signing input with its commitment randomness.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignPostprocess`: native deterministic signing
  from a candidate random vector.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignAttemptNative`: one strict fair-bit
  signing attempt.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignBoundedNative`: a unary-budget bounded
  signing program.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySigningParams`: concrete availability parameter
  schedule.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.isPPTOn_lyubashevskySignBoundedNative`: machine-backed
  uniform strict-PPT efficiency.
* `Cslib.Crypto.Protocols.SigmaProtocol.closeTo_lyubashevskySignBoundedNative`: comparison with the
  exact bounded signer.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignBoundedNative_none_le`: quantitative
  failure bound.
* `Cslib.Crypto.Protocols.SigmaProtocol.isPPTOn_lyubashevskySigningParams`: the family signer is
  uniformly strict PPT.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySigningParams_failure_le`: explicit
  geometric-plus-sampling failure bound.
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

/-! ### Explicit family with negligible bounded-signing failure -/

section SignatureParameters

open Probability Probability.PMF Turing.MultiTapeTM Interactive
open scoped ENNReal NNReal _root_.Matrix

/-- Explicit availability parameters. No hardness of the resulting SIS instances is asserted. -/
@[expose] def lyubashevskySigningParams (security : ℕ) : LyubashevskyParams :=
  let t := security + 1
  { n := t, m := t, k := t, width := security, q := 2 ^ t, γ := 4 * t ^ 2, β := t }

/-- The schedule is polynomial-time: the exponential modulus is produced in binary. -/
@[fun_prop]
theorem computableInPolyTime_lyubashevskySigningParams :
    ComputableInPolyTime lyubashevskySigningParams encUnary encLyubashevskyParams := by
  realize_ppt [lyubashevskySigningParams]

/-- The instantiated signer is strict PPT jointly in unary security and raw matrix/message
sizes. No polynomial-length assumption on an arbitrary message sequence is implicit here. -/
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
          (⟨lyubashevskySigningParams security, secret, matrix, msg⟩, security + 1)) := by
  have _ := isPPTOn_lyubashevskySignBoundedNative hhash
  realize_ppt

/-- At the chosen radius every exact signing attempt fails with probability at most one half,
uniformly over the deterministic hash and message. -/
theorem lyubashevskySigningParams_attempt_none_le (security : ℕ)
    {S : Matrix (Fin (security + 1)) (Fin (security + 1)) ℤ}
    (hS : ∀ i j, |S i j| ≤ 1)
    (y : Matrix (Fin (security + 1)) (Fin (security + 1)) (ZMod (2 ^ (security + 1))) ×
      Matrix (Fin (security + 1)) (Fin (security + 1)) (ZMod (2 ^ (security + 1))))
    (hash : List Bool × List Bool → List Bool) (msg : List Bool) :
    let p := lyubashevskySigningParams security
    lyubashevskySignAttempt p.n p.m p.k p.q p.γ p.β
      (lyubashevskyNativeHash hash p) S y msg none ≤ (1 / 2 : ℝ≥0∞) := by
  dsimp only [lyubashevskySigningParams]
  have hβ : 2 * (security + 1) ≤ 4 * (security + 1) ^ 2 := by nlinarith
  have h := lyubashevskySignAttempt_none_le hβ (by omega : (security + 1) * 1 ≤ security + 1)
    hS y (lyubashevskyNativeHash hash (lyubashevskySigningParams security)) msg
  refine h.trans ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← ENNReal.mul_div_right_comm, ENNReal.div_le_iff (by positivity) (by finiteness)]
  norm_cast
  nlinarith

/-- Explicit native failure bound. The matrix/message lengths and deterministic hash are
unrestricted for this probability estimate; efficiency is supplied separately above. -/
theorem lyubashevskySigningParams_failure_le (security : ℕ)
    {S : Matrix (Fin (security + 1)) (Fin (security + 1)) ℤ}
    (hS : ∀ i j, |S i j| ≤ 1)
    (A : Matrix (Fin (security + 1)) (Fin (security + 1)) (ZMod (2 ^ (security + 1))))
    (hash : List Bool × List Bool → List Bool) (msg : List Bool) :
    ProbComp.eval (lyubashevskySignBoundedNative hash
      (lyubashevskySignInput (lyubashevskySigningParams security) S A msg, security + 1)) none ≤
      (1 / 2 : ℝ≥0∞) ^ (security + 1) +
        (security + 1) ^ 2 * (8 * (security + 1) ^ 2 + 1) / 2 ^ security := by
  refine (lyubashevskySignBoundedNative_none_le hash (lyubashevskySigningParams security)
    S (A, 0) msg (security + 1)).trans ((add_le_add (pow_le_pow_left
      (lyubashevskySigningParams_attempt_none_le security hS (A, 0) hash msg) _)
      le_rfl).trans_eq (congrArg (_ + ·) ?_))
  dsimp only [lyubashevskySigningParams]
  push_cast
  simp only [div_eq_mul_inv]
  ring

/-- Both the geometric retry term and the polynomial fair-bit sampling loss are negligible. -/
theorem negligible_lyubashevskySigningParams_bound :
    Negligible (fun security => (1 / 2 : ℝ≥0) ^ (security + 1) +
      (security + 1) ^ 2 * (8 * (security + 1) ^ 2 + 1) / 2 ^ security) := by
  negligible

/-- For every bounded secret-matrix sequence and arbitrary public matrices/messages, the
actual native bounded signer has negligible failure. This is uniform over deterministic hashes;
no random oracle or SIS-hardness hypothesis is asserted. -/
theorem negligible_lyubashevskySigningParams_failure
    (S : (security : ℕ) → Matrix (Fin (security + 1)) (Fin (security + 1)) ℤ)
    (hS : ∀ security i j, |S security i j| ≤ 1)
    (A : (security : ℕ) →
      Matrix (Fin (security + 1)) (Fin (security + 1)) (ZMod (2 ^ (security + 1))))
    (hash : List Bool × List Bool → List Bool) (msg : ℕ → List Bool) :
    Negligible (fun security =>
      (ProbComp.eval (lyubashevskySignBoundedNative hash
        (lyubashevskySignInput (lyubashevskySigningParams security)
          (S security) (A security) (msg security), security + 1)) none).toNNReal) := by
  apply negligible_of_le negligible_lyubashevskySigningParams_bound
  intro security
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  push_cast
  exact lyubashevskySigningParams_failure_le security (hS security) (A security) hash (msg security)

end SignatureParameters

end Cslib.Crypto.Protocols.SigmaProtocol

end
