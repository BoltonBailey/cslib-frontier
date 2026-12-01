/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Commitment.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Computability.Probabilistic.Sampling.BitString
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Word encodings, trapdoor preimage systems, and shared UOV ROM helpers

Defines framed word encodings and strict parsers, `WordTrapdoorPreimageSystem`,
`wordDetScheme`, `wordSaltedScheme`, bounded-preimage typed adapters (`toBoundedTyped`),
and shared polynomial-time list/oracle/sampling utilities used across the UOV ROM
reduction modules.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

/-! ### Word-level encodings, decoders, and strict target/salt/preimage parsing -/

/-- Framed word encoding for `(word, preimageOpt)` pairs such as `(salt, xOpt)` and
`(target, xOpt)`. -/
abbrev encWordOptPair : List Bool × Option (List Bool) ↪ List Bool :=
  encPair encBits (encOption encBits)

/-- Framed word encoding for trapdoor system arguments `(1ⁿ, (key, word))`. -/
abbrev encTrapdoorInput : ℕ × List Bool × List Bool ↪ List Bool :=
  encPair encUnary (encPair encBits encBits)

/-- Framed word encoding for ROM verification-query inputs `((1ⁿ, pk), (msg, sig))`. -/
abbrev encVerifyQueryInput : (ℕ × List Bool) × List Bool × List Bool ↪ List Bool :=
  encPair AnonymousToken.encParamInput (encPair encBits encBits)

/-- Framed word encoding for ROM verification-check inputs `(((1ⁿ, pk), (msg, sig)), digest)`. -/
abbrev encVerifyCheckInput : ((ℕ × List Bool) × List Bool × List Bool) × List Bool ↪ List Bool :=
  encPair encVerifyQueryInput encBits

/-- Partial-style preimage option decoding matching `encOption encBits` exactly: `[]` and words
not starting with `true` decode to `none`, while `true :: s` decodes to `some s`. -/
@[expose] def decodePreimageWord : List Bool → Option (List Bool)
  | true :: s => some s
  | _ => none

@[simp] theorem decodePreimageWord_encOption (x : Option (List Bool)) :
    decodePreimageWord (encOption encBits x) = x := by
  cases x <;> rfl

@[fun_prop] theorem computableInPolyTime_decodePreimageWord :
    ComputableInPolyTime decodePreimageWord encBits (encOption encBits) := by
  have h : (fun w : List Bool =>
      if w.headD false then some w.tail else none) = decodePreimageWord := by
    funext w
    cases w with
    | nil => rfl
    | cons b s => cases b <;> rfl
  rw [← h]
  fun_prop

/-- Canonical membership test for `encPair encBits encBits`: holds iff `w` equals the
re-encoding of `(undelimit w, dropDelimited w)`. -/
@[expose] def isValidWordPair (w : List Bool) : Bool :=
  decide (encPair encBits encBits (undelimit w, dropDelimited w) = w)

theorem isValidWordPair_iff (w : List Bool) :
    isValidWordPair w = true ↔ ∃ a b, w = encPair encBits encBits (a, b) := by
  simp only [isValidWordPair, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨undelimit w, dropDelimited w, h.symm⟩
  · rintro ⟨a, b, rfl⟩
    simp [undelimit_delimit_append, dropDelimited_delimit_append]

theorem isValidWordPair_encPair (a b : List Bool) :
    isValidWordPair (encPair encBits encBits (a, b)) = true :=
  (isValidWordPair_iff _).mpr ⟨a, b, rfl⟩

@[fun_prop] theorem computableInPolyTime_isValidWordPair :
    ComputableInPolyTime isValidWordPair encBits encBool := by
  unfold isValidWordPair
  exact ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.encoding_comp
      (ComputableInPolyTime.undelimit.prod ComputableInPolyTime.dropDelimited))
    .id'

/-- Decode a candidate salted signature `w : List Bool` as raw salt bits and an optional preimage
`(rBits, xOpt)`, rejecting malformed framings or salt lengths as `(List.replicate sLen false,
none)`. -/
@[expose] def parseSaltedSigWord (sLen : ℕ) (w : List Bool) : List Bool × Option (List Bool) :=
  if isValidWordPair w && decide ((undelimit w).length = sLen) then
    (undelimit w, decodePreimageWord (dropDelimited w))
  else
    (List.replicate sLen false, none)

@[fun_prop] theorem computableInPolyTime_parseSaltedSigWord :
    ComputableInPolyTime (fun p : ℕ × List Bool => parseSaltedSigWord p.1 p.2)
      (encPair encUnary encBits) encWordOptPair := by
  unfold parseSaltedSigWord
  fun_prop

/-- Decode a candidate salted signature `w : List Bool` into `BitString sLen × Option (List Bool)`,
rejecting malformed framings, salt lengths, or option tags as `(fun _ => false, none)`. -/
@[expose] def decodeSaltedSig (sLen : ℕ) (w : List Bool) : BitString sLen × Option (List Bool) :=
  if isValidWordPair w && decide ((undelimit w).length = sLen) then
    (BitString.ofList sLen (undelimit w), decodePreimageWord (dropDelimited w))
  else
    (fun _ => false, none)

theorem decodeSaltedSig_eq_parse (sLen : ℕ) (w : List Bool) :
    decodeSaltedSig sLen w =
      (BitString.ofList sLen (parseSaltedSigWord sLen w).1, (parseSaltedSigWord sLen w).2) := by
  dsimp only [decodeSaltedSig, parseSaltedSigWord]
  split_ifs
  · rfl
  · refine Prod.ext (funext fun i => ?_) rfl
    simp [BitString.ofList, i.isLt]

theorem decodeSaltedSig_encPair (sLen : ℕ) (r : BitString sLen) (xOpt : Option (List Bool)) :
    decodeSaltedSig sLen (encWordOptPair (encBitString sLen r, xOpt)) =
      (r, xOpt) := by
  change decodeSaltedSig sLen (encPair encBits encBits (List.ofFn r, encOption encBits xOpt)) =
    (r, xOpt)
  have hv : isValidWordPair (frame (List.ofFn r) ++ encOption encBits xOpt) = true :=
    isValidWordPair_encPair (List.ofFn r) (encOption encBits xOpt)
  simp [decodeSaltedSig, hv, undelimit_delimit_append, dropDelimited_delimit_append,
    decodePreimageWord_encOption]

/-- Decode a raw hash query word `w` into `Option (List Bool × BitString sLen)`, returning `some`
exactly on valid `encPair encBits encBits (m, encBitString sLen r)` encodings. -/
@[expose] def parseSaltedQuery? (sLen : ℕ) (w : List Bool) :
    Option (List Bool × BitString sLen) :=
  if isValidWordPair w && decide ((dropDelimited w).length = sLen) then
    some (undelimit w, BitString.ofList sLen (dropDelimited w))
  else
    none

theorem parseSaltedQuery?_encPair (sLen : ℕ) (m : List Bool) (r : BitString sLen) :
    parseSaltedQuery? sLen (encPair encBits encBits (m, encBitString sLen r)) = some (m, r) := by
  change parseSaltedQuery? sLen (encPair encBits encBits (m, List.ofFn r)) = some (m, r)
  have hv : isValidWordPair (frame m ++ List.ofFn r) = true :=
    isValidWordPair_encPair m (List.ofFn r)
  simp [parseSaltedQuery?, hv, undelimit_delimit_append, dropDelimited_delimit_append]

theorem parseSaltedQuery?_eq_some_iff (sLen : ℕ) (w : List Bool)
    (m : List Bool) (r : BitString sLen) :
    parseSaltedQuery? sLen w = some (m, r) ↔
      w = encPair encBits encBits (m, encBitString sLen r) := by
  constructor
  · intro h
    dsimp only [parseSaltedQuery?] at h
    by_cases hv : (isValidWordPair w && decide ((dropDelimited w).length = sLen)) = true
    · simp only [hv, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hvw : encPair encBits encBits (undelimit w, dropDelimited w) = w :=
        of_decide_eq_true (by simpa [isValidWordPair] using hv.1)
      rw [encBitString_apply, BitString.ofFn_ofList hv.2]
      exact hvw.symm
    · simp [hv] at h
  · rintro rfl
    exact parseSaltedQuery?_encPair sLen m r

/-- Parse a word-level `(y, xOpt)` oracle answer as `(BitString tLen × Option (List Bool))`
without rejecting malformed option encodings except as `none`. -/
@[expose] def decodeWordPSReply (tLen : ℕ) (w : List Bool) :
    BitString tLen × Option (List Bool) :=
  (BitString.ofList tLen (undelimit w), decodePreimageWord (dropDelimited w))

theorem decodeWordPSReply_encPair (tLen : ℕ) (y : BitString tLen) (xOpt : Option (List Bool)) :
    decodeWordPSReply tLen (encWordOptPair (encBitString tLen y, xOpt)) =
      (y, xOpt) := by
  have heq : encWordOptPair (encBitString tLen y, xOpt) =
      encPair encBits encBits (List.ofFn y, encOption encBits xOpt) := rfl
  rw [heq]
  simp [decodeWordPSReply, undelimit_delimit_append, dropDelimited_delimit_append,
    decodePreimageWord_encOption]

/-! ### Word-level trapdoor preimage systems, `INV`, and `PS` -/

/-- Uniform PPT trapdoor-preimage signature core on word keys/preimages and fixed-width bit-string
targets `BitString (targetLen n)`. -/
structure WordTrapdoorPreimageSystem where
  /-- Key-pair generator `(pk, sk)` at unary parameter `n`. -/
  keyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Target bit-width schedule in unary security parameter `n`. -/
  targetLen : ℕ → ℕ
  /-- Forward map `P(pk, s)` returning a target word of length `targetLen n`. -/
  eval : ℕ → List Bool → List Bool → List Bool
  /-- Trapdoor inversion sampler returning `none` on explicit failure. -/
  invert : ℕ → List Bool → List Bool → ProbComp (Option (List Bool))
  /-- Secret-free simulated preimage sampler used in preimage simulatability (`PS`). -/
  samplePreimage : ℕ → List Bool → ProbComp (List Bool)
  /-- Key generation is uniform strict PPT. -/
  keyGen_ppt : IsPPTOn encUnary (encPair encBits encBits) keyGen
  /-- Target bit width is computable in polynomial time in unary. -/
  targetLen_poly : ComputableInPolyTime targetLen encUnary encUnary
  /-- Forward evaluation is deterministic polynomial time. -/
  eval_poly : ComputableInPolyTime
    (fun p : ℕ × List Bool × List Bool => eval p.1 p.2.1 p.2.2)
    encTrapdoorInput encBits
  /-- Every output of `eval` has exact width `targetLen n`. -/
  eval_length : ∀ n pk s, (eval n pk s).length = targetLen n
  /-- Trapdoor inversion is uniform strict PPT. -/
  invert_ppt : IsPPTOn encTrapdoorInput (encOption encBits)
    (fun p => invert p.1 p.2.1 p.2.2)
  /-- Simulated preimage sampling is uniform strict PPT. -/
  samplePreimage_ppt : IsPPTOn (encPair encUnary encBits) encBits
    (fun p => samplePreimage p.1 p.2)

attribute [program_certificate] WordTrapdoorPreimageSystem.keyGen_ppt
  WordTrapdoorPreimageSystem.targetLen_poly WordTrapdoorPreimageSystem.eval_poly
  WordTrapdoorPreimageSystem.invert_ppt WordTrapdoorPreimageSystem.samplePreimage_ppt

namespace WordTrapdoorPreimageSystem

/-- Word-level target verification for optional preimages. -/
@[expose] def wordCheck (sys : WordTrapdoorPreimageSystem) (n : ℕ)
    (pk target : List Bool) : Option (List Bool) → Bool
  | none => false
  | some s => decide (sys.eval n pk s = target)

@[fun_prop] theorem computableInPolyTime_wordCheck (sys : WordTrapdoorPreimageSystem) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × Option (List Bool) =>
        match p with
        | ((n, pk, y), xOpt) => sys.wordCheck n pk y xOpt)
      (encPair encTrapdoorInput (encOption encBits)) encBool := by
  have heq :
      (fun p : (ℕ × List Bool × List Bool) × Option (List Bool) =>
        match p with
        | ((n, pk, y), xOpt) => sys.wordCheck n pk y xOpt) =
      fun p => match p with
        | ((n, pk, y), xOpt) => xOpt.elim false (fun s => decide (sys.eval n pk s = y)) := by
    funext ⟨⟨n, pk, y⟩, xOpt⟩
    cases xOpt <;> rfl
  rw [heq]
  have hev := sys.eval_poly
  fun_prop

/-- Typed `TrapdoorPreimageSystem` induced by `sys` at parameter `n` on targets
`BitString (sys.targetLen n)`. -/
@[expose] def toTyped (sys : WordTrapdoorPreimageSystem) (n : ℕ) :
    TrapdoorPreimageSystem (List Bool) (List Bool) (BitString (sys.targetLen n)) (List Bool) where
  keyGen := sys.keyGen n
  eval pk s := BitString.ofList (sys.targetLen n) (sys.eval n pk s)
  invert sk y := sys.invert n sk (encBitString (sys.targetLen n) y)
  samplePreimage pk := sys.samplePreimage n pk

theorem toTyped_check_eq (sys : WordTrapdoorPreimageSystem) (n : ℕ)
    (pk : List Bool) (y : BitString (sys.targetLen n)) (xOpt : Option (List Bool)) :
    (sys.toTyped n).check pk y xOpt =
      sys.wordCheck n pk (encBitString (sys.targetLen n) y) xOpt := by
  cases xOpt with
  | none => rfl
  | some s =>
    dsimp only [TrapdoorPreimageSystem.check, wordCheck]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    dsimp only [toTyped]
    constructor
    · intro h
      have hof := congrArg List.ofFn h
      simpa only [encBitString_apply, BitString.ofFn_ofList (sys.eval_length n pk s)] using hof
    · intro h
      have hof := congrArg (BitString.ofList (sys.targetLen n)) h
      simpa only [encBitString_apply, BitString.ofList_ofFn] using hof

/-- Real word `PS` sample: draw `y ← BitString.sampleList (sys.targetLen n)` and invert it. -/
@[expose] noncomputable def wordSampleRealPair (sys : WordTrapdoorPreimageSystem)
    (n : ℕ) (sk : List Bool) : ProbComp (List Bool × Option (List Bool)) := do
  let y ← BitString.sampleList (sys.targetLen n)
  let x ← sys.invert n sk y
  return (y, x)

/-- Simulated word `PS` sample: draw `s ← sys.samplePreimage n pk` and return `(eval n pk s, some
s)`. -/
@[expose] def wordSampleSimPair (sys : WordTrapdoorPreimageSystem)
    (n : ℕ) (pk : List Bool) : ProbComp (List Bool × Option (List Bool)) := do
  let s ← sys.samplePreimage n pk
  return (sys.eval n pk s, some s)

@[program_certificate]
theorem isPPTOn_wordSampleRealPair (sys : WordTrapdoorPreimageSystem) :
    IsPPTOn (encPair encUnary encBits) encWordOptPair
      (fun p : ℕ × List Bool => sys.wordSampleRealPair p.1 p.2) := by
  unfold wordSampleRealPair
  have hlen := sys.targetLen_poly
  have hinv := sys.invert_ppt
  ppt

@[program_certificate]
theorem isPPTOn_wordSampleSimPair (sys : WordTrapdoorPreimageSystem) :
    IsPPTOn (encPair encUnary encBits) encWordOptPair
      (fun p : ℕ × List Bool => sys.wordSampleSimPair p.1 p.2) := by
  unfold wordSampleSimPair
  have hsp := sys.samplePreimage_ppt
  have hev := sys.eval_poly
  ppt

/-- Combined polynomial length bound on `(1ⁿ, pk, sk)` supports for `(pk, sk) ← sys.keyGen n`
together with `y` (`length = sys.targetLen n`), `(sys.invert n sk y)`, and `(sys.samplePreimage n
pk)`: provides uniform `pk.length ≤ keyBound n` and encoded `PS` reply bound `psReplyBound n`. -/
theorem exists_bounds (sys : WordTrapdoorPreimageSystem) :
    ∃ (keyBound psBound : ℕ → ℕ),
      ComputableInPolyTime keyBound encUnary encUnary ∧
      ComputableInPolyTime psBound encUnary encUnary ∧
      (∀ n keys, keys ∈ (ProbComp.eval (sys.keyGen n)).support →
        keys.1.length ≤ keyBound n ∧ keys.2.length ≤ keyBound n) ∧
      (∀ n keys, keys ∈ (ProbComp.eval (sys.keyGen n)).support →
        ∀ p ∈ (ProbComp.eval (sys.wordSampleRealPair n keys.2)).support,
          (encWordOptPair p).length ≤ psBound n) ∧
      (∀ n keys, keys ∈ (ProbComp.eval (sys.keyGen n)).support →
        ∀ p ∈ (ProbComp.eval (sys.wordSampleSimPair n keys.1)).support,
          (encWordOptPair p).length ≤ psBound n) := by
  obtain ⟨ck, dk, hk⟩ := sys.keyGen_ppt.length_le
  obtain ⟨cr, dr, hr⟩ := sys.isPPTOn_wordSampleRealPair.length_le
  obtain ⟨cs, ds, hs⟩ := sys.isPPTOn_wordSampleSimPair.length_le
  let keyBound : ℕ → ℕ := fun n => ck * (n + 1) ^ dk
  let inputBound : ℕ → ℕ := fun n => 2 * n + 1 + keyBound n
  let psBound : ℕ → ℕ :=
    fun n => max (cr * (inputBound n + 1) ^ dr) (cs * (inputBound n + 1) ^ ds)
  refine ⟨keyBound, psBound, by dsimp [keyBound]; fun_prop, by
    dsimp [psBound, inputBound, keyBound]; fun_prop, ?_, ?_, ?_⟩
  · intro n keys hkeys
    have hle := hk n keys hkeys
    simp only [encUnary_apply, List.length_replicate, length_encPair, encBits_apply] at hle
    dsimp only [keyBound]
    exact ⟨by omega, by omega⟩
  · intro n keys hkeys p hp
    have hkl := hk n keys hkeys
    simp only [encUnary_apply, List.length_replicate, length_encPair, encBits_apply] at hkl
    have hlen : (encPair encUnary encBits (n, keys.2)).length ≤ inputBound n := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply, inputBound,
        keyBound]
      omega
    exact (hr (n, keys.2) p hp).trans (le_trans
      (Nat.mul_le_mul_left cr (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) dr))
      (le_max_left _ _))
  · intro n keys hkeys p hp
    have hkl := hk n keys hkeys
    simp only [encUnary_apply, List.length_replicate, length_encPair, encBits_apply] at hkl
    have hlen : (encPair encUnary encBits (n, keys.1)).length ≤ inputBound n := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply, inputBound,
        keyBound]
      omega
    exact (hs (n, keys.1) p hp).trans (le_trans
      (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) ds))
      (le_max_right _ _))

end WordTrapdoorPreimageSystem

/-- Word-level target preimage inverter (`INV` adversary): receives `(n, (pk, y))` and outputs an
optional candidate preimage `Option (List Bool)`. -/
abbrev WordPreimageInverter := ℕ → List Bool × List Bool → ProbComp (Option (List Bool))

/-- Efficiency predicate for a `WordPreimageInverter`. -/
@[expose] def WordPreimageInverter.IsPPT (I : WordPreimageInverter) : Prop :=
  IsPPTOn (encPair encUnary (encPair encBits encBits)) (encOption encBits)
    (fun p => I p.1 p.2)

/-- Typed view of a word preimage inverter at parameter `n`. -/
@[expose] def WordPreimageInverter.toTyped (sys : WordTrapdoorPreimageSystem)
    (I : WordPreimageInverter) (n : ℕ) :
    List Bool → BitString (sys.targetLen n) → ProbComp (Option (List Bool)) :=
  fun pk y => I n (pk, encBitString (sys.targetLen n) y)

/-- Word-level uniform target inversion (`INV`) experiment. -/
@[expose] noncomputable def wordTargetGame (sys : WordTrapdoorPreimageSystem)
    (I : WordPreimageInverter) (n : ℕ) : Experiment := do
  let keys ← sys.keyGen n
  let y ← BitString.sampleList (sys.targetLen n)
  let xOpt ← I n (keys.1, y)
  return sys.wordCheck n keys.1 y xOpt

theorem eval_wordTargetGame_eq (sys : WordTrapdoorPreimageSystem)
    (I : WordPreimageInverter) (n : ℕ) :
    ProbComp.eval (wordTargetGame sys I n) =
      ProbComp.eval (Signature.targetExperiment (sys.toTyped n).toRawScheme
        (fun _ => ProbComp.uniform (BitString (sys.targetLen n))) (I.toTyped sys n)) := by
  simp only [wordTargetGame, Signature.targetExperiment, TrapdoorPreimageSystem.toRawScheme,
    WordTrapdoorPreimageSystem.toTyped, WordPreimageInverter.toTyped, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, ProbComp.eval_uniform]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  have hu : BitString.uniformList (sys.targetLen n) =
      (PMF.uniformOfFintype (BitString (sys.targetLen n))).map
        (encBitString (sys.targetLen n)) := rfl
  rw [hu, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun xOpt _ => ?_
  exact congrArg PMF.pure (WordTrapdoorPreimageSystem.toTyped_check_eq sys n pk y xOpt).symm

/-- Word-level preimage resistance (`INV`, `[KosugeXagawa2022]`, Section 2.2, Figure 3, and
Definition 4, pp. 8–9): every uniform classical strict-PPT `WordPreimageInverter` succeeds in
`wordTargetGame` with negligible probability. -/
@[expose] def WordPreimageResistant (sys : WordTrapdoorPreimageSystem) : Prop :=
  ∀ I : WordPreimageInverter, I.IsPPT →
    Negligible fun n => Game.succProbability (ProbComp.eval (wordTargetGame sys I n))

/-- Word-level preimage simulatability (`PS`) distinguisher: queries the `Unit` oracle for an
encoded `(y, xOpt)` pair and outputs a Boolean bit. -/
abbrev WordPSDistinguisher := ℕ → List Bool → WordOracleComp Unit Bool

/-- Typed view of a `WordPSDistinguisher` at parameter `n`, encoding oracle answers `(y, xOpt)` via
`encPair encBits (encOption encBits)`. -/
@[expose] def WordPSDistinguisher.toTyped (sys : WordTrapdoorPreimageSystem)
    (D : WordPSDistinguisher) (n : ℕ) :
    PSDistinguisher (List Bool) (BitString (sys.targetLen n)) (List Bool) :=
  fun pk =>
    ProbOracleComp.simulate
      (fun _ => (fun yx : BitString (sys.targetLen n) × Option (List Bool) =>
        encPair encBits (encOption encBits) (encBitString (sys.targetLen n) yx.1, yx.2)) <$>
        ProbOracleComp.query ())
      (D n pk)

/-- Real word `PS` experiment (`b = 0`). -/
@[expose] noncomputable def wordPsGameReal (sys : WordTrapdoorPreimageSystem)
    (D : WordPSDistinguisher) (n : ℕ) : Experiment := do
  let keys ← sys.keyGen n
  (D n keys.1).run fun _ =>
    encPair encBits (encOption encBits) <$> sys.wordSampleRealPair n keys.2

/-- Simulated word `PS` experiment (`b = 1`). -/
@[expose] def wordPsGameSim (sys : WordTrapdoorPreimageSystem)
    (D : WordPSDistinguisher) (n : ℕ) : Experiment := do
  let keys ← sys.keyGen n
  (D n keys.1).run fun _ =>
    encPair encBits (encOption encBits) <$> sys.wordSampleSimPair n keys.1

theorem eval_wordPsGameReal_eq (sys : WordTrapdoorPreimageSystem)
    (D : WordPSDistinguisher) (n : ℕ) :
    ProbComp.eval (wordPsGameReal sys D n) =
      ProbComp.eval (psExperimentReal (sys.toTyped n) (D.toTyped sys n)) := by
  simp only [wordPsGameReal, psExperimentReal, WordPSDistinguisher.toTyped, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  rw [ProbOracleComp.run_simulate, ProbOracleComp.eval_run, ProbOracleComp.eval_run]
  congr 1
  funext q
  rcases q with k | ⟨⟩
  · rfl
  · simp only [sumHandler, WordTrapdoorPreimageSystem.wordSampleRealPair,
      TrapdoorPreimageSystem.sampleRealPair, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, ProbComp.eval_uniform,
      ProbOracleComp.run_map, ProbOracleComp.run_query]
    have hu : BitString.uniformList (sys.targetLen n) =
        (PMF.uniformOfFintype (BitString (sys.targetLen n))).map
          (encBitString (sys.targetLen n)) := rfl
    rw [hu, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp only [WordTrapdoorPreimageSystem.toTyped, PMF.map_bind, PMF.pure_map,
      Function.comp_def, encBitString_apply]

theorem eval_wordPsGameSim_eq (sys : WordTrapdoorPreimageSystem)
    (D : WordPSDistinguisher) (n : ℕ) :
    ProbComp.eval (wordPsGameSim sys D n) =
      ProbComp.eval (psExperimentSim (sys.toTyped n) (D.toTyped sys n)) := by
  simp only [wordPsGameSim, psExperimentSim, WordPSDistinguisher.toTyped, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  rw [ProbOracleComp.run_simulate, ProbOracleComp.eval_run, ProbOracleComp.eval_run]
  congr 1
  funext q
  rcases q with k | ⟨⟩
  · rfl
  · simp only [sumHandler, WordTrapdoorPreimageSystem.wordSampleSimPair,
      TrapdoorPreimageSystem.sampleSimPair, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbOracleComp.run_map, ProbOracleComp.run_query,
      PMF.map_bind, PMF.pure_map]
    refine PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    simp [WordTrapdoorPreimageSystem.toTyped, encBitString_apply,
      BitString.ofFn_ofList (sys.eval_length n pk s)]

/-- Word-level preimage simulatability (`PS`, novel to this library; closest source:
`[KosugeXagawa2022]`, Section 2.3, Figure 4 (`PS`) and Definition 7, p. 10):
`wordPsGameReal` and `wordPsGameSim` are indistinguishable to every uniform classical
strict oracle-PPT `WordPSDistinguisher`.

Implies `[KosugeXagawa2022]` Definition 7 (`PS`): a 1-query distinguisher checking
`xOpt.isSome` forces negligible `invert` failure probability, so retrying `none` shifts a
`q`-query view negligibly, and dropping `y` recovers Fig. 4. The converse fails for samplers
that fail non-negligibly on valid conditional distributions (for instance, for a system where
`eval ∘ samplePreimage` is uniform on targets, a sampler returning `none` with probability
`1 / 2` and otherwise matching `samplePreimage` conditioned on `eval`: Fig. 4's retry hides the
failures, while `xOpt.isSome` separates the no-retry games). Unlike Fig. 4, real samples keep
`none` failures without retrying and expose `(y, xOpt)` rather than `xOpt` alone. The
accompanying test suite exhibits both a satisfiable identity system and a constant-`none`
failing instance.

*Why it is plausible.* Any trapdoor sampler whose conditional `invert` law matches
`samplePreimage` up to negligible distinguishing advantage and whose `none` failure rate is
negligible satisfies `WordPreimageSimulatable` as well as Definition 7. -/
@[expose] def WordPreimageSimulatable (sys : WordTrapdoorPreimageSystem) : Prop :=
  Game.Indistinguishable
    (fun D n => ProbComp.eval (wordPsGameReal sys D n))
    (fun D n => ProbComp.eval (wordPsGameSim sys D n))
    (IsOraclePPT encBool)

/-- Elimination step applying `WordPreimageSimulatable` at a concrete `WordPSDistinguisher`. -/
theorem WordPreimageSimulatable.negligible {sys : WordTrapdoorPreimageSystem}
    (h : WordPreimageSimulatable sys)
    (D : WordPSDistinguisher) (hD : IsOraclePPT encBool D) :
    Negligible fun n =>
      Game.advantage (ProbComp.eval (wordPsGameReal sys D n))
        (ProbComp.eval (wordPsGameSim sys D n)) :=
  h D hD

/-! ### Shared polynomial-time word cache, reply decoding, and query-domain helpers -/

private theorem computableInPolyTime_listLookup_with {γ K V : Type} [BEq K] [LawfulBEq K]
    {encIn : γ ↪ List Bool} (encK : K ↪ List Bool) (encV : V ↪ List Bool)
    {key : γ → K} {list : γ → List (K × V)}
    (hkey : ComputableInPolyTime key encIn encK)
    (hlist : ComputableInPolyTime list encIn (encList (encPair encK encV))) :
    ComputableInPolyTime (fun x => (list x).lookup (key x)) encIn (encOption encV) :=
  (Turing.MultiTapeTM.ComputableInPolyTime.listLookup encK encV).comp (hkey.prod hlist)

private theorem polyBounded_unary_and_bits {Caller : Type} {input : Caller ↪ List Bool}
    {param : Caller → ℕ} {f : ℕ → ℕ} {g : Caller → ℕ} {kConst kParam kBase : ℕ}
    (hparam : ∀ a, param a ≤ (input a).length)
    (hf : PolynomiallyBounded f)
    (hg : ∀ a, g a ≤ kConst * (input a).length) :
    PolyBounded (fun pair : Caller × List Bool => (encPair input encBits pair).length)
      fun x => kConst * x.2.length + kParam * f (param x.1) + g x.1 + kBase := by
  obtain ⟨c, d, hfc⟩ := polynomiallyBounded_iff_le.mp hf
  let bound : ℕ → ℕ :=
    fun m => kConst * m + kParam * (c * (m + 1) ^ d) + kConst * m + kBase
  refine ⟨bound, by dsimp [bound]; fun_prop, fun ⟨a, w⟩ => ?_⟩
  have hlen : (encPair input encBits (a, w)).length = 2 * (input a).length + 1 + w.length :=
    length_encPair (a, w)
  have hpa : param a ≤ (encPair input encBits (a, w)).length := (hparam a).trans (by omega)
  have hfp : f (param a) ≤ c * ((encPair input encBits (a, w)).length + 1) ^ d :=
    (hfc (param a)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hpa) d))
  have hga : g a ≤ kConst * (encPair input encBits (a, w)).length :=
    (hg a).trans (Nat.mul_le_mul_left kConst (by omega))
  have hwa : w.length ≤ (encPair input encBits (a, w)).length := by omega
  dsimp only [bound]
  nlinarith

private theorem polyBounded_two_unary_bits {Caller : Type} {input : Caller ↪ List Bool}
    {param : Caller → ℕ} {f₁ f₂ : ℕ → ℕ} {kConst k₁ k₂ kBase : ℕ}
    (hparam : ∀ a, param a ≤ (input a).length)
    (hf₁ : PolynomiallyBounded f₁) (hf₂ : PolynomiallyBounded f₂) :
    PolyBounded (fun pair : Caller × List Bool => (encPair input encBits pair).length)
      fun x => kConst * x.2.length + k₁ * f₁ (param x.1) + k₂ * f₂ (param x.1) + kBase := by
  have h₁ := polyBounded_unary_and_bits (input := input) (param := param) (f := f₁)
    (g := fun _ => 0) (kConst := kConst) (kParam := k₁) (kBase := kBase)
    hparam hf₁ (fun _ => Nat.zero_le _)
  have h₂ := polyBounded_unary_and_bits (input := input) (param := param) (f := f₂)
    (g := fun _ => 0) (kConst := 0) (kParam := k₂) (kBase := 0)
    hparam hf₂ (fun _ => Nat.zero_le _)
  obtain ⟨b₁, hb₁Poly, hb₁⟩ := h₁
  obtain ⟨b₂, hb₂Poly, hb₂⟩ := h₂
  refine ⟨fun m => b₁ m + b₂ m, hb₁Poly.add hb₂Poly, fun ⟨a, w⟩ => ?_⟩
  have h1 := hb₁ (a, w)
  have h2 := hb₂ (a, w)
  dsimp only at h1 h2 ⊢
  omega

private theorem computableInPolyTime_wordPSReplayProjs {Entry : Type}
    (entryEnc : Entry ↪ List Bool) :
    let callerEnc : (ℕ × List Bool) × List Bool ↪ List Bool :=
      encPair (encPair encUnary encBits) encBits
    let stateEnc : List (List Bool × Entry) × List (List Bool) ↪ List Bool :=
      encPair (encList (encPair encBits entryEnc)) (encList encBits)
    let resEnc :=
      encPair callerEnc (encPair (encPair encBits encBits) stateEnc)
    ComputableInPolyTime (fun q => q.1.1.1) resEnc encUnary ∧
      ComputableInPolyTime (fun q => q.1.1.2) resEnc encBits ∧
      ComputableInPolyTime (fun q => q.2.1.1) resEnc encBits ∧
      ComputableInPolyTime (fun q => q.2.1.2) resEnc encBits ∧
      ComputableInPolyTime (fun q => q.2.2.1) resEnc (encList (encPair encBits entryEnc)) ∧
      ComputableInPolyTime (fun q => q.2.2.2) resEnc (encList encBits) := by
  intro callerEnc stateEnc resEnc
  have hCaller := ComputableInPolyTime.fst callerEnc (encPair (encPair encBits encBits) stateEnc)
  have hN := ((ComputableInPolyTime.fst encUnary encBits).comp
    (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)).comp hCaller
  have hPK0 := ((ComputableInPolyTime.snd encUnary encBits).comp
    (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)).comp hCaller
  have hRes := ComputableInPolyTime.snd callerEnc (encPair (encPair encBits encBits) stateEnc)
  have hOutPair := (ComputableInPolyTime.fst (encPair encBits encBits) stateEnc).comp hRes
  have hMsg := (ComputableInPolyTime.fst encBits encBits).comp hOutPair
  have hSig := (ComputableInPolyTime.snd encBits encBits).comp hOutPair
  have hSt := (ComputableInPolyTime.snd (encPair encBits encBits) stateEnc).comp hRes
  have hCache := (ComputableInPolyTime.fst (encList (encPair encBits entryEnc))
    (encList encBits)).comp hSt
  have hSigned := (ComputableInPolyTime.snd (encList (encPair encBits entryEnc))
    (encList encBits)).comp hSt
  exact ⟨hN, hPK0, hMsg, hSig, hCache, hSigned⟩

/-- Decode a word-level `(y, xOpt)` oracle reply preserving raw target bits bounded by `tLen`. -/
@[expose] def decodeWordPSReplyList (tLen : ℕ) (w : List Bool) : List Bool × Option (List Bool) :=
  ((undelimit w).take tLen, decodePreimageWord (dropDelimited w))

@[fun_prop] theorem computableInPolyTime_decodeWordPSReplyList :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeWordPSReplyList p.1 p.2)
      (encPair encUnary encBits) encWordOptPair := by
  unfold decodeWordPSReplyList
  fun_prop

theorem decodeWordPSReplyList_encPair {tLen : ℕ} (p : List Bool × Option (List Bool))
    (hp : p.1.length = tLen) :
    decodeWordPSReplyList tLen (encWordOptPair p) = p := by
  dsimp only [decodeWordPSReplyList]
  have heq : encWordOptPair p =
      encPair encBits encBits (p.1, encOption encBits p.2) := rfl
  rw [heq, encPair_apply, encBits_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, decodePreimageWord_encOption]
  exact Prod.ext (List.take_of_length_le hp.le) rfl

/-- Boolean validity check matching `parseSaltedQuery? sLen w |>.isSome`. -/
@[expose] def isValidSaltedQuery (sLen : ℕ) (w : List Bool) : Bool :=
  isValidWordPair w && decide ((dropDelimited w).length = sLen)

@[fun_prop] theorem computableInPolyTime_isValidSaltedQuery :
    ComputableInPolyTime (fun p : ℕ × List Bool => isValidSaltedQuery p.1 p.2)
      (encPair encUnary encBits) encBool := by
  unfold isValidSaltedQuery
  fun_prop

theorem parseSaltedQuery?_isSome_eq (sLen : ℕ) (w : List Bool) :
    (parseSaltedQuery? sLen w).isSome = isValidSaltedQuery sLen w := by
  dsimp only [parseSaltedQuery?, isValidSaltedQuery]
  by_cases h : (isValidWordPair w && decide ((dropDelimited w).length = sLen)) = true <;>
    simp [h]

private theorem eval_sampleList_map_ofFn {m : ℕ} {β : Type} (f : BitString m → β) :
    (ProbComp.eval (BitString.sampleList m)).map (fun bs => f (BitString.ofList m bs)) =
      (PMF.uniformOfFintype (BitString m)).map f := by
  rw [BitString.eval_sampleList, BitString.uniformList, PMF.map_comp]
  refine congrArg (PMF.map · (PMF.uniformOfFintype (BitString m))) (funext fun bs => ?_)
  simp

private theorem bind_sampleList_congr {m : ℕ} {β : Type} (g : List Bool → PMF β)
    (h : BitString m → PMF β) (heq : ∀ bs : BitString m, g (List.ofFn bs) = h bs) :
    (ProbComp.eval (BitString.sampleList m)).bind g =
      (PMF.uniformOfFintype (BitString m)).bind h := by
  rw [BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
  exact PMF.bind_congr_on_support _ _ _ fun bs _ => heq bs

private theorem uniformOfFintype_fin_map_val_congr {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) :
    (PMF.uniformOfFintype (Fin a)).map Fin.val =
      (PMF.uniformOfFintype (Fin b)).map Fin.val := by
  subst h
  rfl

private theorem bind_sampleDyadicIndex_eq {q : ℕ} {β : Type} (f : ℕ → PMF β) :
    (ProbComp.eval (ProbComp.sampleDyadicIndex q)).bind f =
      (PMF.uniformOfFintype (Fin ((dyadicSize q - 1) + 1))).bind (fun j => f j.val) := by
  have : NeZero (dyadicSize q) := ⟨Nat.ne_of_gt (dyadicSize_pos q)⟩
  have hpos : dyadicSize q = (dyadicSize q - 1) + 1 := by
    have := dyadicSize_pos q
    omega
  rw [ProbComp.eval_sampleDyadicIndex, uniformOfFintype_fin_map_val_congr hpos, PMF.bind_map]
  rfl

private theorem support_sampleList_length {m : ℕ} {w : List Bool}
    (hw : w ∈ (ProbComp.eval (BitString.sampleList m)).support) : w.length = m := by
  rw [BitString.eval_sampleList, BitString.uniformList, PMF.mem_support_map_iff] at hw
  obtain ⟨bs, _, rfl⟩ := hw
  exact List.length_ofFn

private theorem invTable_len_of_keyGen {sys : WordTrapdoorPreimageSystem} :
    ∃ keyC keyD : ℕ, ∀ (n : ℕ) (keys : List Bool × List Bool),
      keys ∈ (ProbComp.eval (sys.keyGen n)).support →
        keys.1.length ≤ keyC * (n + 1) ^ keyD := by
  obtain ⟨ck, dk, hk⟩ := sys.keyGen_ppt.length_le
  refine ⟨ck, dk, fun n keys hkeys => ?_⟩
  have hle := hk n keys hkeys
  simp only [encUnary_apply, List.length_replicate, length_encPair, encBits_apply] at hle
  omega

/-- Finite subtype of bit words of length at most `m`, used to restrict preimage spaces at fixed
security parameter `n`. -/
abbrev BoundedWord (m : ℕ) := { w : List Bool // w.length ≤ m }

/-- Finiteness of `BoundedWord m` via its injection into `BitString m × Fin (m + 1)`. -/
instance instFiniteBoundedWord (m : ℕ) : Finite (BoundedWord m) :=
  Finite.of_injective
    (fun w : BoundedWord m =>
      (BitString.ofList m w.val, (⟨w.val.length, Nat.lt_succ_of_le w.property⟩ : Fin (m + 1))))
    (fun ⟨a, ha⟩ ⟨b, hb⟩ h => by
      obtain ⟨hbits, hlen⟩ := Prod.mk.inj h
      have hl : a.length = b.length := congrArg Fin.val hlen
      refine Subtype.ext (List.ext_getElem hl fun i hi _ => ?_)
      have hbi := congrFun hbits ⟨i, lt_of_lt_of_le hi ha⟩
      simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (hl ▸ hi), Option.getD_some] at hbi
      exact hbi)

private theorem map_pi_of_injective {ι : Type} [Fintype ι] {A B : ι → Type}
    [∀ i, Finite (A i)] [∀ i, Finite (B i)]
    (inj : ∀ i, A i → B i) (hinj : ∀ i, Function.Injective (inj i))
    (p : ∀ i, PMF (A i)) :
    (PMF.pi p).map (fun f i => inj i (f i)) = PMF.pi fun i => (p i).map (inj i) := by
  classical
  ext g
  rw [PMF.map_apply, PMF.pi_apply]
  by_cases hg : ∃ f : ∀ i, A i, (fun i => inj i (f i)) = g
  · obtain ⟨f, rfl⟩ := hg
    trans (PMF.pi p f)
    · rw [tsum_eq_single f]
      · split_ifs with heq
        · rfl
        · exact absurd rfl heq
      · intro a ha
        split_ifs with heq
        · exact absurd (funext fun i => hinj i (congrFun heq i).symm) ha
        · rfl
    · rw [PMF.pi_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [PMF.map_apply, tsum_eq_single (f i)]
      · split_ifs with heq
        · rfl
        · exact absurd rfl heq
      · intro a ha
        split_ifs with heq
        · exact absurd (hinj i heq.symm) ha
        · rfl
  · trans 0
    · refine (tsum_congr fun a => ?_).trans tsum_zero
      split_ifs with heq
      · exact absurd ⟨a, heq.symm⟩ hg
      · rfl
    · have hmiss : ∃ i, ∀ a : A i, inj i a ≠ g i := by
        by_contra hall
        push Not at hall
        choose f hf using hall
        exact hg ⟨f, funext hf⟩
      obtain ⟨i₀, hi₀⟩ := hmiss
      have hpzero : ((p i₀).map (inj i₀)) (g i₀) = 0 := by
        rw [PMF.map_apply]
        refine (tsum_congr fun a => ?_).trans tsum_zero
        split_ifs with heq
        · exact absurd heq.symm (hi₀ a)
        · rfl
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) hpzero).symm

private theorem exists_preimageLengthBounds (sys : WordTrapdoorPreimageSystem) :
    ∃ (invBound samplePreBound : ℕ → ℕ),
      ComputableInPolyTime invBound encUnary encUnary ∧
      ComputableInPolyTime samplePreBound encUnary encUnary ∧
      (∀ n keys, keys ∈ (ProbComp.eval (sys.keyGen n)).support →
        ∀ y : BitString (sys.targetLen n), ∀ s,
          some s ∈ (ProbComp.eval
            (sys.invert n keys.2 (encBitString (sys.targetLen n) y))).support →
            s.length ≤ invBound n) ∧
      (∀ n keys, keys ∈ (ProbComp.eval (sys.keyGen n)).support →
        ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support,
          s.length ≤ samplePreBound n) := by
  obtain ⟨ck, dk, hk⟩ := sys.keyGen_ppt.length_le
  obtain ⟨ci, di, hi⟩ := sys.invert_ppt.length_le
  obtain ⟨cs, ds, hs⟩ := sys.samplePreimage_ppt.length_le
  obtain ⟨ct, dt, ht⟩ := polynomiallyBounded_iff_le.mp sys.targetLen_poly.polynomiallyBounded
  let keyB : ℕ → ℕ := fun n => ck * (n + 1) ^ dk
  let invIn : ℕ → ℕ := fun n =>
    2 * n + 1 + (2 * keyB n + 1 + ct * (n + 1) ^ dt)
  let invBound : ℕ → ℕ := fun n => ci * (invIn n + 1) ^ di
  let sampleIn : ℕ → ℕ := fun n => 2 * n + 1 + keyB n
  let samplePreBound : ℕ → ℕ := fun n => cs * (sampleIn n + 1) ^ ds
  refine ⟨invBound, samplePreBound,
    by dsimp [invBound, invIn, keyB]; fun_prop,
    by dsimp [samplePreBound, sampleIn, keyB]; fun_prop, ?_, ?_⟩
  · intro n keys hkeys y s hs_sup
    have hkl := hk n keys hkeys
    simp only [encUnary_apply, List.length_replicate, length_encPair, encBits_apply] at hkl
    have hinv := hi (n, keys.2, encBitString (sys.targetLen n) y) (some s) hs_sup
    have hylen : (encBitString (sys.targetLen n) y).length = sys.targetLen n := by
      simp [encBitString_apply]
    have hin : (encPair encUnary (encPair encBits encBits)
        (n, keys.2, encBitString (sys.targetLen n) y)).length ≤ invIn n := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
        hylen, invIn, keyB]
      have htl := ht n
      omega
    have hs_len : s.length ≤ (encOption encBits (some s)).length := by simp
    exact hs_len.trans (hinv.trans (Nat.mul_le_mul_left ci
      (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) di)))
  · intro n keys hkeys s hs_sup
    have hkl := hk n keys hkeys
    simp only [encUnary_apply, List.length_replicate, length_encPair, encBits_apply] at hkl
    have hsp := hs (n, keys.1) s hs_sup
    have hin : (encPair encUnary encBits (n, keys.1)).length ≤ sampleIn n := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
        sampleIn, keyB]
      omega
    exact hsp.trans (Nat.mul_le_mul_left cs
      (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) ds))

/-- Polynomial upper bound on preimage lengths produced by `sys.invert n`. -/
noncomputable def sysInvBound (sys : WordTrapdoorPreimageSystem) (n : ℕ) : ℕ :=
  (exists_preimageLengthBounds sys).choose n

private theorem sysInvBound_spec (sys : WordTrapdoorPreimageSystem) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (sys.keyGen n)).support)
    (y : BitString (sys.targetLen n)) {s : List Bool}
    (hs : some s ∈
      (ProbComp.eval (sys.invert n keys.2 (encBitString (sys.targetLen n) y))).support) :
    s.length ≤ sysInvBound sys n :=
  (exists_preimageLengthBounds sys).choose_spec.choose_spec.2.2.1 n keys hkeys y s hs

/-- Clip an optional word preimage to `BoundedWord bound`, rejecting longer words as `none`. -/
@[expose] noncomputable def clipPreimageWord (bound : ℕ) :
    Option (List Bool) → Option (BoundedWord bound)
  | none => none
  | some s => if h : s.length ≤ bound then some ⟨s, h⟩ else none

/-- Idealized per-target random inversion table sampled from `sys.invert` and clipped at
`sysInvBound sys n`. -/
@[expose] noncomputable def wordInvTable (sys : WordTrapdoorPreimageSystem) (n : ℕ)
    (sk : List Bool) : PMF (BitString (sys.targetLen n) → Option (List Bool)) :=
  (PMF.pi fun y : BitString (sys.targetLen n) =>
    (sys.invert n sk (encBitString (sys.targetLen n) y)).eval.map
      (clipPreimageWord (sysInvBound sys n))).map
    (fun tbl y => (tbl y).map Subtype.val)

private noncomputable def toBoundedTyped (sys : WordTrapdoorPreimageSystem) (n bound : ℕ) :
    TrapdoorPreimageSystem (List Bool) (List Bool) (BitString (sys.targetLen n))
      (BoundedWord bound) where
  keyGen := sys.keyGen n
  eval pk s := BitString.ofList (sys.targetLen n) (sys.eval n pk s.val)
  invert sk y :=
    clipPreimageWord bound <$> sys.invert n sk (encBitString (sys.targetLen n) y)
  samplePreimage pk :=
    (fun s => if h : s.length ≤ bound then ⟨s, h⟩ else ⟨[], Nat.zero_le _⟩) <$>
      sys.samplePreimage n pk

/-! ### Word ROM signature schemes (`wordDetScheme` and `wordSaltedScheme`) -/

/-- Non-dependent secret key type for `wordDetScheme`: `(sk, invTable)` where `invTable` maps raw
target words to optional preimages. -/
abbrev WordDetSK := List Bool × (List Bool → Option (List Bool))

/-- Deterministic unsalted word-level ROM hash-and-sign scheme backed by `sys`.
The secret key carries a truly random preimage-inversion table (`wordInvTable`, with no PRF
derandomization and no retry on `none`), so signing is idealized rather than polynomial-time. -/
@[expose] noncomputable def wordDetScheme (sys : WordTrapdoorPreimageSystem) (n : ℕ) :
    ROMSignature.Scheme (List Bool) WordDetSK (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)) where
  keyGen := do
    let keys ← (sys.keyGen n).eval
    let invTable ← wordInvTable sys n keys.2
    pure (keys.1, keys.2, fun w => invTable (BitString.ofList (sys.targetLen n) w))
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign sk m _ := do
    let y ← OracleComp.query m
    pure (encOption encBits (sk.2 (encBitString (sys.targetLen n) y)))
  verify pk m sigWord := do
    let y ← OracleComp.query m
    pure (sys.wordCheck n pk (encBitString (sys.targetLen n) y) (decodePreimageWord sigWord))

/-- Salted word-level ROM hash-and-sign scheme backed by `sys` and salt bit width `saltLen n`.
Per-signature signing coins carry a uniform salt and a truly random preimage-inversion table
(`wordInvTable`, with no PRF derandomization and no retry on `none`), so signing is idealized
rather than polynomial-time. -/
@[expose] noncomputable def wordSaltedScheme (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (n : ℕ) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)) where
  keyGen := (sys.keyGen n).eval
  SignCoins := BitString (saltLen n) × (BitString (sys.targetLen n) → Option (List Bool))
  signCoins sk _ := do
    let r ← Probability.PMF.uniformOfFintype (BitString (saltLen n))
    let f ← wordInvTable sys n sk
    pure (r, f)
  sign _ m coins := do
    let y ← OracleComp.query (encPair encBits encBits (m, encBitString (saltLen n) coins.1))
    pure (encPair encBits (encOption encBits) (encBitString (saltLen n) coins.1, coins.2 y))
  verify pk m sigWord :=
    let d := decodeSaltedSig (saltLen n) sigWord
    do
      let y ← OracleComp.query (encPair encBits encBits (m, encBitString (saltLen n) d.1))
      pure (sys.wordCheck n pk (encBitString (sys.targetLen n) y) d.2)

/-- Completeness of `wordDetScheme`: when `(sys.toTyped n).InvertCorrect` holds, every signature
produced by `wordDetScheme sys n` verifies under the same random-oracle cache. -/
theorem wordDetScheme_correct (sys : WordTrapdoorPreimageSystem)
    (hcorr : ∀ n, (sys.toTyped n).InvertCorrect) (n : ℕ) :
    (wordDetScheme sys n).Correct := by
  intro keys hkeys m _ _ cache signed hsigned verified hverified
  simp only [wordDetScheme, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨⟨pk, sk⟩, hks, invTable, htable, rfl⟩ := hkeys
  simp only [wordInvTable, PMF.mem_support_map_iff, PMF.mem_support_pi_iff] at htable
  obtain ⟨tbl, htbl, rfl⟩ := htable
  simp only [wordDetScheme, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsigned hverified
  obtain ⟨y₁, hy, rfl⟩ := hsigned
  obtain ⟨y₂, hy', rfl⟩ := hverified
  have hlookup := ROMSignature.lookup_of_mem_support_oracle hy
  have hor := ROMSignature.run_oracle_of_lookup_eq_some hlookup
  change y₂ ∈ ((ROMSignature.oracle (BitString (sys.targetLen n)) m).run y₁.2).support at hy'
  rw [hor, PMF.mem_support_pure_iff] at hy'
  rw [hy']
  rcases y₁ with ⟨y, cache₁⟩
  have hmem := htbl y
  obtain ⟨opt, hopt, hclip⟩ := hmem
  have hopt' : opt ∈ (ProbComp.eval ((sys.toTyped n).invert sk y)).support := hopt
  obtain ⟨s, rfl, heval⟩ := hcorr n (pk, sk) hks y opt hopt'
  have hbound : s.length ≤ sysInvBound sys n := sysInvBound_spec sys n hks y hopt
  have hclip_eq : clipPreimageWord (sysInvBound sys n) (some s) = some ⟨s, hbound⟩ := by
    simp [clipPreimageWord, hbound]
  have heval_bits : sys.eval n pk s = encBitString (sys.targetLen n) y := by
    have hof := congrArg List.ofFn heval
    simpa only [WordTrapdoorPreimageSystem.toTyped, encBitString_apply,
      BitString.ofFn_ofList (sys.eval_length n pk s)] using hof
  have htbl_arg : BitString.ofList (sys.targetLen n) (encBitString (sys.targetLen n) y) = y := by
    simp [encBitString_apply, BitString.ofList_ofFn]
  dsimp only
  rw [htbl_arg, ← hclip, hclip_eq, Option.map_some, decodePreimageWord_encOption]
  simp [WordTrapdoorPreimageSystem.wordCheck, heval_bits]

/-- Completeness of `wordSaltedScheme`: when `(sys.toTyped n).InvertCorrect` holds, every
signature produced by `wordSaltedScheme sys saltLen n` verifies under the same random-oracle
cache. -/
theorem wordSaltedScheme_correct (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (hcorr : ∀ n, (sys.toTyped n).InvertCorrect) (n : ℕ) :
    (wordSaltedScheme sys saltLen n).Correct := by
  intro keys hkeys m coins hcoins cache signed hsigned verified hverified
  simp only [wordSaltedScheme] at hkeys
  dsimp only [wordSaltedScheme] at coins hcoins
  replace hcoins := (PMF.mem_support_iff _ coins).mpr hcoins
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hcoins
  obtain ⟨r, -, f, hf, rfl⟩ := hcoins
  simp only [wordInvTable, PMF.mem_support_map_iff, PMF.mem_support_pi_iff] at hf
  obtain ⟨tbl, htbl, rfl⟩ := hf
  simp only [wordSaltedScheme, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsigned hverified
  obtain ⟨⟨y, cache₁⟩, hy, rfl⟩ := hsigned
  obtain ⟨y₂, hy', rfl⟩ := hverified
  have hlookup := ROMSignature.lookup_of_mem_support_oracle hy
  have hdec_eq :
      decodeSaltedSig (saltLen n) (encPair encBits (encOption encBits)
        (encBitString (saltLen n) r, (tbl y).map Subtype.val)) =
        (r, (tbl y).map Subtype.val) :=
    decodeSaltedSig_encPair (saltLen n) r ((tbl y).map Subtype.val)
  rw [hdec_eq] at hy'
  have hor := ROMSignature.run_oracle_of_lookup_eq_some hlookup
  change y₂ ∈
      ((ROMSignature.oracle (BitString (sys.targetLen n))
        (encPair encBits encBits (m, encBitString (saltLen n) r))).run cache₁).support at hy'
  rw [hor, PMF.mem_support_pure_iff] at hy'
  rw [hy']
  have hmem := htbl y
  obtain ⟨opt, hopt, hclip⟩ := hmem
  have hopt' : opt ∈ (ProbComp.eval ((sys.toTyped n).invert keys.2 y)).support := hopt
  obtain ⟨s, rfl, heval⟩ := hcorr n keys hkeys y opt hopt'
  have hbound : s.length ≤ sysInvBound sys n := sysInvBound_spec sys n hkeys y hopt
  have hclip_eq : clipPreimageWord (sysInvBound sys n) (some s) = some ⟨s, hbound⟩ := by
    simp [clipPreimageWord, hbound]
  have heval_bits : sys.eval n keys.1 s = encBitString (sys.targetLen n) y := by
    have hof := congrArg List.ofFn heval
    simpa only [WordTrapdoorPreimageSystem.toTyped, encBitString_apply,
      BitString.ofFn_ofList (sys.eval_length n keys.1 s)] using hof
  change sys.wordCheck n keys.1 (encBitString (sys.targetLen n) y)
      (decodeSaltedSig (saltLen n) (encPair encBits (encOption encBits)
        (encBitString (saltLen n) r, (tbl y).map Subtype.val))).2 = true
  rw [hdec_eq, ← hclip, hclip_eq, Option.map_some]
  simp [WordTrapdoorPreimageSystem.wordCheck, heval_bits]

private theorem isCostBounded_sample_zero {Query : Type} {spec : Query → Type}
    {cost : _ → ℕ} {α : Type} (p : ProbComp α) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (ProbOracleComp.sample (spec := spec) p) 0 := by
  dsimp only [ProbOracleComp.sample]
  induction p with
  | pure a => simpa using OracleComp.IsCostBounded.pure a 0
  | liftBind q cont ih =>
    simpa [OracleComp.substitute, PFunctor.FreeM.bind_eq_bind] using
      OracleComp.IsCostBounded.liftBind (spec := probOracleSpec spec)
        (cost := Sum.elim (fun _ => 0) cost) (Sum.inl q)
        (fun r => OracleComp.substitute (fun n => OracleComp.query (Sum.inl n)) (cont r))
        0 ih


private theorem decodePreimageWord_length_le (w : List Bool) {s : List Bool}
    (h : decodePreimageWord w = some s) : s.length ≤ w.length := by
  cases w with
  | nil => simp [decodePreimageWord] at h
  | cons b tl =>
    cases b with
    | false => simp [decodePreimageWord] at h
    | true =>
      simp only [decodePreimageWord, Option.some.injEq] at h
      subst h
      simp

private theorem parseSaltedSigWord_length (sLen : ℕ) (w : List Bool) :
    (parseSaltedSigWord sLen w).1.length = sLen := by
  dsimp only [parseSaltedSigWord]
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  · simp

private theorem decodeSaltedSig_snd_length_le (sLen : ℕ) (w : List Bool) {s : List Bool}
    (h : (decodeSaltedSig sLen w).2 = some s) : s.length ≤ w.length := by
  dsimp only [decodeSaltedSig] at h
  split_ifs at h with hv
  exact (decodePreimageWord_length_le (dropDelimited w) h).trans (length_dropDelimited_le w)

private theorem parseSaltedSigWord_snd_eq_decode (sLen : ℕ) (w : List Bool) :
    (parseSaltedSigWord sLen w).2 = (decodeSaltedSig sLen w).2 := by
  rw [decodeSaltedSig_eq_parse]

private theorem exists_savedWordReplay_outBound (sys : WordTrapdoorPreimageSystem)
    {keyC keyD c d k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hreplay : IsOraclePPTOn ROMSignature.encReplayInput (encPair encBits encBits)
      (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
        c d keyC keyD)) :
    ∃ outBound : ℕ → ℕ,
      ComputableInPolyTime outBound encUnary encUnary ∧
      (∀ n (pk coins : List Bool) (State : Type)
        (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
        (res : List Bool × List Bool),
        (∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) →
        coins.length = savedCoinBudget c d keyC keyD n →
        (res, s') ∈ (ProbOracleComp.runWith oracle
          (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
            c d keyC keyD (n, pk, coins)) s).support →
        res.2.length ≤ outBound n) := by
  obtain ⟨keyBound, _, hkeyBoundPoly, _, hkeyLen, _, _⟩ := sys.exists_bounds
  obtain ⟨cOut, dOut, hout⟩ := hreplay.length_le
  let inBound : ℕ → ℕ :=
    fun n => 2 * n + 4 + 2 * keyBound n + savedCoinBudget c d keyC keyD n
  let outBound : ℕ → ℕ := fun n => cOut * (inBound n + 1) ^ dOut
  have hbudget : ComputableInPolyTime (savedCoinBudget c d keyC keyD) encUnary encUnary := by
    unfold savedCoinBudget
    fun_prop
  refine ⟨outBound, by dsimp [outBound, inBound]; fun_prop,
    fun n pk coins State oracle s s' res ⟨sk, hkeys⟩ hcoins hres => ?_⟩
  have hpk := (hkeyLen n (pk, sk) hkeys).1
  dsimp only at hpk
  have hin : (ROMSignature.encReplayInput (n, pk, coins)).length ≤ inBound n := by
    simp only [ROMSignature.encReplayInput, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply, hcoins, inBound]
    omega
  have hle := (hout (n, pk, coins) State oracle s s' res hres).trans
    (Nat.mul_le_mul_left cOut (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) dOut))
  simp only [length_encPair, encBits_apply] at hle
  dsimp only [outBound]
  omega

private theorem clipPreimageWord_map_val_eq (bound : ℕ) {xOpt : Option (List Bool)}
    (hx : ∀ s, xOpt = some s → s.length ≤ bound) :
    (clipPreimageWord bound xOpt).map Subtype.val = xOpt := by
  cases xOpt with
  | none => rfl
  | some s =>
    have hs := hx s rfl
    simp [clipPreimageWord, hs]

private theorem toBoundedTyped_check_eq (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (pk : List Bool) (y : BitString (sys.targetLen n)) (xOpt : Option (BoundedWord bound)) :
    (toBoundedTyped sys n bound).check pk y xOpt =
      sys.wordCheck n pk (encBitString (sys.targetLen n) y) (xOpt.map Subtype.val) := by
  cases xOpt with
  | none => rfl
  | some s =>
    dsimp only [TrapdoorPreimageSystem.check, WordTrapdoorPreimageSystem.wordCheck, toBoundedTyped]
    simp only [Option.map_some]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro h
      have hof := congrArg List.ofFn h
      rw [BitString.ofFn_ofList (sys.eval_length n pk s.val)] at hof
      exact hof
    · intro h
      rw [h, encBitString_apply, BitString.ofList_ofFn]

private theorem wordInvTable_eq_map (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (hbound : sysInvBound sys n ≤ bound) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (sys.keyGen n)).support) :
    (PMF.pi fun y : BitString (sys.targetLen n) =>
        ProbComp.eval ((toBoundedTyped sys n bound).invert keys.2 y)).map
      (fun tbl y => (tbl y).map Subtype.val) =
      wordInvTable sys n keys.2 := by
  have hpi :
      (PMF.pi fun y : BitString (sys.targetLen n) =>
        ProbComp.eval ((toBoundedTyped sys n bound).invert keys.2 y)) =
      (PMF.pi fun y : BitString (sys.targetLen n) =>
        (ProbComp.eval (sys.invert n keys.2 (encBitString (sys.targetLen n) y))).map
          (clipPreimageWord (sysInvBound sys n))).map
        (fun tbl y => (tbl y).map fun x => ⟨x.val, x.property.trans hbound⟩) := by
    let widen : Option (BoundedWord (sysInvBound sys n)) → Option (BoundedWord bound) :=
      Option.map fun x => ⟨x.val, x.property.trans hbound⟩
    have hwiden : Function.Injective widen := by
      intro a b hab
      cases a <;> cases b <;> simp_all [widen, Subtype.ext_iff]
    rw [map_pi_of_injective (fun _ => widen) (fun _ => hwiden)]
    congr 1
    funext y
    dsimp only [toBoundedTyped]
    rw [ProbComp.eval_map, PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun xOpt hx => ?_
    cases xOpt with
    | none => rfl
    | some s =>
      have hs := sysInvBound_spec sys n hkeys y hx
      simp [clipPreimageWord, widen, hs, hs.trans hbound]
  rw [hpi, PMF.map_comp]
  dsimp only [wordInvTable]
  congr 1
  funext tbl y
  dsimp only [Function.comp_def]
  cases tbl y <;> rfl

private theorem wordSampleRealPair_eq_map (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (hbound : sysInvBound sys n ≤ bound) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (sys.keyGen n)).support) :
    ProbComp.eval (sys.wordSampleRealPair n keys.2) =
      (ProbComp.eval ((toBoundedTyped sys n bound).sampleRealPair keys.2)).map
        (fun yx => (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val)) := by
  simp only [WordTrapdoorPreimageSystem.wordSampleRealPair,
    TrapdoorPreimageSystem.sampleRealPair, toBoundedTyped, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, BitString.eval_sampleList, ProbComp.eval_uniform]
  have hu : BitString.uniformList (sys.targetLen n) =
      (PMF.uniformOfFintype (BitString (sys.targetLen n))).map
        (encBitString (sys.targetLen n)) := rfl
  rw [hu, PMF.bind_map, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
  dsimp only [Function.comp_def]
  rw [PMF.map_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun xOpt hx => ?_
  cases xOpt with
  | none => simp [clipPreimageWord]
  | some s =>
    have hs := (sysInvBound_spec sys n hkeys y hx).trans hbound
    simp [clipPreimageWord, hs]

private theorem wordSampleSimPair_eq_map (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    {keys : List Bool × List Bool}
    (hbound : ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound) :
    ProbComp.eval (sys.wordSampleSimPair n keys.1) =
      (ProbComp.eval ((toBoundedTyped sys n bound).sampleSimPair keys.1)).map
        (fun yx => (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val)) := by
  simp only [WordTrapdoorPreimageSystem.wordSampleSimPair, TrapdoorPreimageSystem.sampleSimPair,
    toBoundedTyped, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind,
    PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  have hsb := hbound s hs
  dsimp only [Function.comp_def]
  simp [hsb, encBitString_apply, BitString.ofFn_ofList (sys.eval_length n keys.1 s)]


private theorem clipPreimageWord_map_val_self (bound : ℕ) (xOpt : Option (BoundedWord bound)) :
    clipPreimageWord bound (xOpt.map Subtype.val) = xOpt := by
  cases xOpt with
  | none => rfl
  | some x => simp [clipPreimageWord, x.property]


private theorem list_contains_instBEq_eq_dec {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (l : List α) (x : α) :
    @List.contains α (@instBEqOfDecidableEq α inferInstance) l x =
      @List.contains α inferInstance l x :=
  List.contains_beq_congr (@instBEqOfDecidableEq α inferInstance) inferInstance l x

private theorem list_lookup_instBEq_eq_dec {α γ : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (l : List (α × γ)) (k : α) :
    @List.lookup α γ (@instBEqOfDecidableEq α inferInstance) k l =
      @List.lookup α γ inferInstance k l :=
  List.lookup_beq_congr (@instBEqOfDecidableEq α inferInstance) inferInstance k l

private theorem list_lookup_instBEqOfDecidableEq {α β γ : Type}
    [BEq α] [LawfulBEq α] [DecidableEq α] [BEq β] [LawfulBEq β] [DecidableEq β]
    (l : List ((α × β) × γ)) (k : α × β) :
    @List.lookup (α × β) γ (@instBEqOfDecidableEq (α × β) instDecidableEqProd) k l =
      @List.lookup (α × β) γ instBEqProd k l :=
  List.lookup_beq_congr (@instBEqOfDecidableEq (α × β) instDecidableEqProd) instBEqProd k l

private theorem oracleRunWith_liftOracleForger {M Query Sig Digest : Type}
    {State α : Type}
    (oracle : (q : M ⊕ Query) → StateT State PMF (ROMSignature.ForgerSpec M Query Sig Digest q))
    (prog : OracleComp (ROMSignature.ForgerSpec M Query Sig Digest) α) (s : State) :
    ProbOracleComp.runWith oracle (ROMSignature.liftOracleForger prog) s =
      OracleComp.runWith oracle prog s := by
  rw [ROMSignature.liftOracleForger, ProbOracleComp.runWith_interpret]
  congr 1 with q st : 2
  rw [ProbOracleComp.runWith_query]

private theorem oracleRunWith_invariant {Query : Type} {spec : OracleSpec Query}
    {State α : Type} (oracle : (q : Query) → StateT State PMF (spec q))
    (invariant : State → Prop)
    (step : ∀ q s, invariant s → ∀ a s', (a, s') ∈ (oracle q s).support → invariant s')
    (program : OracleComp spec α) (s : State) (hs : invariant s) (result : α) (s' : State)
    (h : (result, s') ∈ (OracleComp.runWith oracle program s).support) :
    invariant s' := by
  rw [OracleComp.runWith_eq_run_interpret] at h
  exact OracleComp.run_interpret_invariant oracle invariant step program s hs result s' h

private theorem oracleRunWith_map_state_of_invariant {Query : Type} {spec : OracleSpec Query}
    {State State' α : Type}
    (oracle : (q : Query) → StateT State PMF (spec q))
    (oracle' : (q : Query) → StateT State' PMF (spec q))
    (represent : State → State') (invariant : State → Prop)
    (preserve : ∀ q s, invariant s → ∀ a s', (a, s') ∈ (oracle q s).support → invariant s')
    (step : ∀ q s, invariant s →
      (oracle q s).map (fun (a, s') => (a, represent s')) = oracle' q (represent s))
    (program : OracleComp spec α) (s : State) (hs : invariant s) :
    (OracleComp.runWith oracle program s).map (fun (a, s') => (a, represent s')) =
      OracleComp.runWith oracle' program (represent s) := by
  rw [OracleComp.runWith_eq_run_interpret, OracleComp.runWith_eq_run_interpret]
  exact OracleComp.run_interpret_map_state_of_invariant oracle oracle' represent invariant
    preserve step program s hs


private theorem length_encOption_decodePreimageWord_le (w : List Bool) :
    (encOption encBits (decodePreimageWord w)).length ≤ w.length + 1 := by
  cases w with
  | nil => simp [decodePreimageWord, encOption_none]
  | cons b tl =>
    cases b <;> simp [decodePreimageWord, encOption_none, encOption_some, encBits_apply]

private theorem list_lookup_map_snd_inst {K V₁ V₂ : Type} (inst : BEq K) (f : V₁ → V₂)
    (l : List (K × V₁)) (k : K) :
    @List.lookup K V₂ inst k (l.map fun (a, v) => (a, f v)) =
      (@List.lookup K V₁ inst k l).map f := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases h : (@BEq.beq K inst k hd.1) <;> simp [List.lookup, h, ih]

private theorem list_mem_of_lookup_eq_some {K V : Type} [BEq K] [LawfulBEq K]
    {k : K} {v : V} {l : List (K × V)} (h : l.lookup k = some v) :
    (k, v) ∈ l := by
  obtain ⟨before, after, hlist, -⟩ := List.lookup_eq_some_iff.mp h
  rw [hlist]
  simp

private theorem oracleRunWith_liftBind {Query : Type} {spec : OracleSpec Query} {S α : Type}
    (step : (q : Query) → StateT S PMF (spec q)) (q : Query)
    (k : spec q → OracleComp spec α) (s : S) :
    OracleComp.runWith step (PFunctor.FreeM.liftBind q k) s =
      (step q s).bind fun res => OracleComp.runWith step (k res.1) res.2 :=
  rfl

private theorem oracleRunWith_map_state_of_costBounded
    {Query : Type} {spec : OracleSpec Query} {α S₁ S₂ : Type}
    (cost : Query → ℕ)
    (stepL : (q : Query) → StateT S₁ PMF (spec q))
    (stepR : (q : Query) → StateT S₂ PMF (spec q))
    (rep : S₁ → S₂)
    (Inv : ℕ → S₁ → Prop)
    (hpreserve : ∀ rem q s, Inv rem s → cost q ≤ rem →
      ∀ a s', (a, s') ∈ (stepL q s).support → Inv (rem - cost q) s')
    (hstep : ∀ rem q s, Inv rem s → cost q ≤ rem →
      (stepL q s).map (fun (a, s') => (a, rep s')) = stepR q (rep s)) :
    ∀ (program : OracleComp spec α) (rem : ℕ) (s : S₁),
      OracleComp.IsCostBounded cost program rem → Inv rem s →
        (OracleComp.runWith stepL program s).map (fun (a, s') => (a, rep s')) =
          OracleComp.runWith stepR program (rep s) := by
  intro program
  induction program with
  | pure a =>
    intro rem s _ _
    simp [OracleComp.runWith_pure, PMF.pure_map]
  | liftBind q k ih =>
    intro rem s hcost hinv
    rw [OracleComp.IsCostBounded.liftBind_iff] at hcost
    rcases hcost with ⟨hq, hk⟩
    rw [oracleRunWith_liftBind, oracleRunWith_liftBind, ← hstep rem q s hinv hq, PMF.bind_map,
      PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ ha => ?_
    exact ih a (rem - cost q) s' (hk a) (hpreserve rem q s hinv hq a s' ha)

private theorem negligible_inv_two_pow_targetLen_of_wordPreimageResistant
    (sys : WordTrapdoorPreimageSystem) (hInv : WordPreimageResistant sys) :
    Negligible fun n => (2 : ℝ≥0)⁻¹ ^ sys.targetLen n := by
  let I_const : WordPreimageInverter := fun _ _ => pure (some [])
  have hI_ppt : I_const.IsPPT := by
    unfold WordPreimageInverter.IsPPT I_const
    exact ComputableInPolyTime.isPPTOn (ComputableInPolyTime.const (some []))
  have hneg := hInv I_const hI_ppt
  have heq : ∀ n, Game.succProbability (ProbComp.eval (wordTargetGame sys I_const n)) =
      (2 : ℝ≥0)⁻¹ ^ sys.targetLen n := by
    intro n
    have hsucc :
        ((ProbComp.eval (wordTargetGame sys I_const n)) true : ℝ≥0∞) =
          ((2 : ℝ≥0)⁻¹ ^ sys.targetLen n : ℝ≥0∞) := by
      unfold wordTargetGame I_const
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind]
      have hu : BitString.uniformList (sys.targetLen n) =
          (PMF.uniformOfFintype (BitString (sys.targetLen n))).map List.ofFn := rfl
      rw [PMF.bind_apply]
      have hinner : ∀ keys : List Bool × List Bool,
          ((BitString.uniformList (sys.targetLen n)).bind fun y =>
            PMF.pure (sys.wordCheck n keys.1 y (some []))) true =
            ((2 : ℝ≥0)⁻¹ ^ sys.targetLen n : ℝ≥0∞) := by
        intro keys
        rw [hu, PMF.bind_map, PMF.bind_apply]
        dsimp only [Function.comp_def]
        let tgt : BitString (sys.targetLen n) :=
          BitString.ofList (sys.targetLen n) (sys.eval n keys.1 [])
        have hterm : ∀ y : BitString (sys.targetLen n),
            (PMF.uniformOfFintype (BitString (sys.targetLen n))) y *
              (PMF.pure (sys.wordCheck n keys.1 (List.ofFn y) (some []))) true =
              if y = tgt then ((Fintype.card (BitString (sys.targetLen n)) : ℝ≥0∞)⁻¹) else 0 := by
          intro y
          rw [PMF.pure_apply]
          have hiff : true = sys.wordCheck n keys.1 (List.ofFn y) (some []) ↔ y = tgt := by
            constructor
            · intro h
              symm at h
              simp only [WordTrapdoorPreimageSystem.wordCheck, decide_eq_true_eq] at h
              have hof := congrArg (BitString.ofList (sys.targetLen n)) h.symm
              simpa only [tgt, BitString.ofList_ofFn] using hof
            · intro h
              subst h
              simp [tgt, WordTrapdoorPreimageSystem.wordCheck,
                BitString.ofFn_ofList (sys.eval_length n keys.1 [])]
          by_cases hy : y = tgt
          · simp [hy, hiff.mpr hy, PMF.uniformOfFintype_apply]
          · have hnot : ¬(true = sys.wordCheck n keys.1 (List.ofFn y) (some [])) := fun h =>
              hy (hiff.mp h)
            simp [hy, hnot]
        simp_rw [hterm]
        rw [tsum_ite_eq]
        simp [Fintype.card_bool, ENNReal.inv_pow]
      simp_rw [hinner]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [← ENNReal.coe_inj, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    exact hsucc
  simpa only [heq] using hneg


private theorem length_encList_cons_eq {α : Type} (enc : α ↪ List Bool) (a : α) (l : List α) :
    (encList enc (a :: l)).length = (encList enc l).length + (2 * (enc a).length + 1) := by
  simp only [encList_cons, List.length_append, length_frame]
  omega

private def filterGoodCache {Q V V' : Type} (parse : List Bool → Option Q) (g : V → V')
    (cache : List (List Bool × V)) : List (Q × V') :=
  cache.filterMap fun e => (parse e.1).map fun q => (q, g e.2)

private def filterBadCache {Q V V' : Type} (parse : List Bool → Option Q) (g : V → V')
    (cache : List (List Bool × V)) : List (List Bool × V') :=
  cache.filterMap fun e => if (parse e.1).isNone then some (e.1, g e.2) else none

private theorem lookup_filterGoodCache {Q V V' : Type} [DecidableEq Q]
    (parse : List Bool → Option Q) (encodeQ : Q ↪ List Bool)
    (hparse : ∀ w q, parse w = some q ↔ w = encodeQ q)
    (g : V → V') (cache : List (List Bool × V)) (q : Q) :
    (filterGoodCache parse g cache).lookup q = (cache.lookup (encodeQ q)).map g := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, y⟩
    dsimp only [filterGoodCache] at ih ⊢
    rw [List.filterMap_cons]
    cases hp : parse w with
    | none =>
      have hne : (encodeQ q == w) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have hs := (hparse w q).mpr heq.symm
        rw [hp] at hs
        cases hs
      dsimp only [Option.map_none]
      rw [List.lookup_cons, hne]
      exact ih
    | some q' =>
      have heqW : w = encodeQ q' := (hparse w q').mp hp
      dsimp only [Option.map_some]
      by_cases hqq : q = q'
      · subst hqq
        rw [List.lookup_cons, List.lookup_cons, ← heqW]
        simp only [beq_self_eq_true, Option.map_some]
      · have h1 : (q == q') = false := beq_false_of_ne hqq
        have h2 : (encodeQ q == w) = false := by
          rw [beq_eq_false_iff_ne, heqW]
          intro heq
          exact hqq (encodeQ.injective heq)
        rw [List.lookup_cons, List.lookup_cons, h1, h2]
        exact ih

private theorem lookup_filterBadCache {Q V V' : Type}
    (parse : List Bool → Option Q) (g : V → V')
    (cache : List (List Bool × V)) {w : List Bool} (hw : parse w = none) :
    (filterBadCache parse g cache).lookup w = (cache.lookup w).map g := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w', y⟩
    dsimp only [filterBadCache] at ih ⊢
    rw [List.filterMap_cons]
    cases hp : parse w' with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      by_cases heq : w = w'
      · subst heq
        rw [List.lookup_cons, List.lookup_cons]
        simp only [beq_self_eq_true, Option.map_some]
      · have hbeq : (w == w') = false := beq_false_of_ne heq
        rw [List.lookup_cons, List.lookup_cons, hbeq]
        exact ih
    | some q' =>
      have hne : (w == w') = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        subst heq
        rw [hw] at hp
        cases hp
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [List.lookup_cons, hne]
      exact ih

private theorem eval_wordPsGame_eq_of_typed (sys : WordTrapdoorPreimageSystem)
    (psW : WordPSDistinguisher) (n bound : ℕ) (psBound : ℕ → ℕ)
    (hpsReal : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ p ∈ (ProbComp.eval (sys.wordSampleRealPair n keys.2)).support,
        (encPair encBits (encOption encBits) p).length ≤ psBound n)
    (hpsSim : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ p ∈ (ProbComp.eval (sys.wordSampleSimPair n keys.1)).support,
        (encPair encBits (encOption encBits) p).length ≤ psBound n)
    (hboundInv : sysInvBound sys n ≤ bound)
    (hboundSample : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound)
    (psT : ∀ _ : List Bool,
      ProbOracleComp (fun _ : Unit => BitString (sys.targetLen n) × Option (BoundedWord bound))
        Bool)
    (hOfOracle : ∀ pk sk : List Bool, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      ∀ (O_w : ProbComp (List Bool))
        (O_t : Unit → ProbComp (BitString (sys.targetLen n) × Option (BoundedWord bound))),
        (∀ yxWord ∈ (ProbComp.eval O_w).support, yxWord.length ≤ psBound n) →
        ProbComp.eval O_w =
          (ProbComp.eval (O_t ())).map
            (fun yx => encPair encBits (encOption encBits)
              (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val)) →
        ProbComp.eval ((psW n pk).run (fun _ => O_w)) =
          ProbComp.eval ((psT pk).run O_t)) :
    ∀ b : Bool,
      (if b then ProbComp.eval (wordPsGameSim sys psW n)
       else ProbComp.eval (wordPsGameReal sys psW n)) =
      (if b then ProbComp.eval (psExperimentSim (toBoundedTyped sys n bound) psT)
       else ProbComp.eval (psExperimentReal (toBoundedTyped sys n bound) psT)) := by
  intro b
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, wordPsGameReal, psExperimentReal,
      ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
    refine hOfOracle pk sk hkeys
      (encPair encBits (encOption encBits) <$> sys.wordSampleRealPair n sk)
      (fun _ => (toBoundedTyped sys n bound).sampleRealPair sk)
      (fun yxWord hyx => by
        rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hyx
        obtain ⟨p, hp, rfl⟩ := hyx
        exact hpsReal (pk, sk) hkeys p hp)
      (by
        rw [ProbComp.eval_map, wordSampleRealPair_eq_map sys n bound hboundInv hkeys, PMF.map_comp]
        rfl)
  | true =>
    simp only [↓reduceIte, wordPsGameSim, psExperimentSim, ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
    refine hOfOracle pk sk hkeys
      (encPair encBits (encOption encBits) <$> sys.wordSampleSimPair n pk)
      (fun _ => (toBoundedTyped sys n bound).sampleSimPair pk)
      (fun yxWord hyx => by
        rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hyx
        obtain ⟨p, hp, rfl⟩ := hyx
        exact hpsSim (pk, sk) hkeys p hp)
      (by
        rw [ProbComp.eval_map,
          wordSampleSimPair_eq_map sys n bound (fun s hs => hboundSample (pk, sk) hkeys s hs),
          PMF.map_comp]
        rfl)

private theorem exists_savedWordReplay_forgePreimage_le (sys : WordTrapdoorPreimageSystem)
    {keyC keyD c d k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hreplay : IsOraclePPTOn ROMSignature.encReplayInput (encPair encBits encBits)
      (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
        c d keyC keyD))
    (extract : ℕ → List Bool → Option (List Bool))
    (hextract_le : ∀ n w x, extract n w = some x → x.length ≤ w.length) :
    ∃ bound : ℕ → ℕ,
      ∀ n : ℕ,
        sysInvBound sys n ≤ bound n ∧
        (∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
          ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound n) ∧
        (∀ (pk coins : List Bool) (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
          (res : List Bool × List Bool),
          (∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) →
          coins.length = savedCoinBudget c d keyC keyD n →
          (res, s') ∈ (OracleComp.runWith oracle
            (ROMSignature.savedWordReplay machine (fun op w => OracleComp.query (op, w))
              c d keyC keyD (n, pk, coins)) s).support →
          ∀ x, extract n res.2 = some x → x.length ≤ bound n) ∧
        (∀ (keys : List Bool × List Bool) (coins : List Bool) (State : Type)
          (oracle : (q : List Bool ⊕ List Bool) → StateT State PMF
            (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
              (BitString (sys.targetLen n)) q))
          (s s' : State) (res : List Bool × List Bool),
          keys ∈ (ProbComp.eval (sys.keyGen n)).support →
          coins ∈ (ProbComp.eval (BitString.sampleList (savedCoinBudget c d keyC keyD n))).support →
          (res, s') ∈ (OracleComp.runWith oracle
            ((ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
              c d keyC keyD n).forge keys.1 coins) s).support →
          ∀ x, extract n res.2 = some x → x.length ≤ bound n) := by
  obtain ⟨outBound, -, hout⟩ := exists_savedWordReplay_outBound sys machine hreplay
  let smpB := (exists_preimageLengthBounds sys).choose_spec.choose
  have hsmpB_spec := (exists_preimageLengthBounds sys).choose_spec.choose_spec.2.2.2
  let bound : ℕ → ℕ := fun n => max (sysInvBound sys n) (max (smpB n) (outBound n))
  refine ⟨bound, fun n => ?_⟩
  have hboundInv : sysInvBound sys n ≤ bound n := le_max_left _ _
  have hboundSample :
      ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
        ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound n :=
    fun keys hkeys s hs =>
      (hsmpB_spec n keys hkeys s hs).trans (le_max_of_le_right (le_max_left _ _))
  have hforgeOracle :
      ∀ (pk coins : List Bool) (State : Type)
        (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
        (res : List Bool × List Bool),
        (∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) →
        coins.length = savedCoinBudget c d keyC keyD n →
        (res, s') ∈ (OracleComp.runWith oracle
          (ROMSignature.savedWordReplay machine (fun op w => OracleComp.query (op, w))
            c d keyC keyD (n, pk, coins)) s).support →
        ∀ x, extract n res.2 = some x → x.length ≤ bound n := by
    intro pk coins State oracle s s' res hpk hcoins hsup x hx
    have hrunEq :
        ProbOracleComp.runWith oracle
          (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
            c d keyC keyD (n, pk, coins)) s =
        OracleComp.runWith oracle
          (ROMSignature.savedWordReplay machine
            (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
            c d keyC keyD (n, pk, coins)) s := by
      rw [ROMSignature.savedWordReplay_eq_interpret machine _ c d keyC keyD (n, pk, coins),
        ProbOracleComp.runWith_interpret]
      congr 1 with q st : 2
      rw [ProbOracleComp.runWith_query]
    have hreplay_sup :
        (res, s') ∈ (ProbOracleComp.runWith oracle
          (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
            c d keyC keyD (n, pk, coins)) s).support := by
      simpa only [hrunEq] using hsup
    have hlen_res : res.2.length ≤ outBound n :=
      hout n pk coins State oracle s s' res hpk hcoins hreplay_sup
    exact ((hextract_le n res.2 x hx).trans hlen_res).trans
      (le_max_of_le_right (le_max_right _ _))
  have hforgeProb :
      ∀ (keys : List Bool × List Bool) (coins : List Bool) (State : Type)
        (oracle : (q : List Bool ⊕ List Bool) → StateT State PMF
          (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
            (BitString (sys.targetLen n)) q))
        (s s' : State) (res : List Bool × List Bool),
        keys ∈ (ProbComp.eval (sys.keyGen n)).support →
        coins ∈ (ProbComp.eval (BitString.sampleList (savedCoinBudget c d keyC keyD n))).support →
        (res, s') ∈ (OracleComp.runWith oracle
          ((ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
            c d keyC keyD n).forge keys.1 coins) s).support →
        ∀ x, extract n res.2 = some x → x.length ≤ bound n := by
    intro keys coins State oracle s s' res hkeys hcoinsSup hsup x hx
    have hcoinsLen : coins.length = savedCoinBudget c d keyC keyD n :=
      support_sampleList_length hcoinsSup
    have hreplay_t :=
      ROMSignature.savedWordReplay_eq_interpret machine
        (fun op w => ROMSignature.wordQuery (encBitString (sys.targetLen n)) op w)
        c d keyC keyD (n, keys.1, coins)
    change (res, s') ∈ (OracleComp.runWith oracle
      (ROMSignature.savedWordReplay machine
        (fun op w => ROMSignature.wordQuery (encBitString (sys.targetLen n)) op w)
        c d keyC keyD (n, keys.1, coins)) s).support at hsup
    rw [hreplay_t, OracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret,
      ← OracleComp.runWith_eq_run_interpret] at hsup
    exact hforgeOracle keys.1 coins State
      (fun q st => (OracleComp.interpret oracle
        (ROMSignature.wordQuery (encBitString (sys.targetLen n)) q.1 q.2)).run st)
      s s' res ⟨keys.2, hkeys⟩ hcoinsLen hsup x hx
  exact ⟨hboundInv, hboundSample, hforgeOracle, hforgeProb⟩

end Cslib.Crypto.UOV.HashAndSign
