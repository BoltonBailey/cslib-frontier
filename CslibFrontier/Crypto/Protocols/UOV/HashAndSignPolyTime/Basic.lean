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
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word encodings, trapdoor preimage systems, and shared UOV ROM helpers

Defines framed word encodings and strict parsers, `WordTrapdoorPreimageSystem`,
`wordDetScheme`, `wordSaltedScheme`, bounded-preimage typed adapters (`toBoundedTyped`),
and shared polynomial-time list/oracle/sampling utilities used across the UOV ROM
reduction modules.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Word-level encodings, decoders, and strict target/salt/preimage parsing -/

/-- Framed word encoding for `(word, preimageOpt)` pairs such as `(salt, xOpt)` and
`(target, xOpt)`. -/
abbrev encWordOptPair : List Bool × Option (List Bool) ↪ List Bool :=
  encProd encBits (encSilentOption encBits)

/-- Framed word encoding for trapdoor system arguments `(1ⁿ, (key, word))`. -/
abbrev encTrapdoorInput : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- Framed word encoding for ROM verification-query inputs `((1ⁿ, pk), (msg, sig))`. -/
abbrev encVerifyQueryInput : (ℕ × List Bool) × List Bool × List Bool ↪ List Bool :=
  encProd AnonymousToken.encParamInput (encProd encBits encBits)

/-- Framed word encoding for ROM verification-check inputs `(((1ⁿ, pk), (msg, sig)), digest)`. -/
abbrev encVerifyCheckInput : ((ℕ × List Bool) × List Bool × List Bool) × List Bool ↪ List Bool :=
  encProd encVerifyQueryInput encBits

/-- Partial-style preimage option decoding matching `encSilentOption encBits` exactly: `[]` and
words not starting with `true` decode to `none`, while `true :: s` decodes to `some s`. -/
@[expose] def decodePreimageWord (w : List Bool) : Option (List Bool) :=
  if w.headD false then some w.tail else none

@[simp]
theorem decodePreimageWord_encOption (x : Option (List Bool)) :
    decodePreimageWord (encSilentOption encBits x) = x := by
  cases x <;> rfl

/-- Any preimage decoded by `decodePreimageWord` is no longer than the input word. -/
theorem decodePreimageWord_length_le (w : List Bool) {s : List Bool}
    (h : decodePreimageWord w = some s) : s.length ≤ w.length := by
  rcases w with _ | ⟨_ | _, tl⟩ <;> simp_all [decodePreimageWord]

@[fun_prop] theorem computableInPolyTime_decodePreimageWord :
    ComputableInPolyTime decodePreimageWord encBits (encSilentOption encBits) := by
  unfold decodePreimageWord
  fun_prop

/-- Canonical membership test for `encProd encBits encBits`: holds iff `w` equals the
re-encoding of `(undelimit w, dropDelimited w)`. -/
@[expose] def isValidWordPair (w : List Bool) : Bool :=
  decide (encProd encBits encBits (undelimit w, dropDelimited w) = w)

theorem isValidWordPair_iff (w : List Bool) :
    isValidWordPair w = true ↔ ∃ a b, w = encProd encBits encBits (a, b) := by
  simp only [isValidWordPair, decide_eq_true_eq]
  refine ⟨fun h => ⟨undelimit w, dropDelimited w, h.symm⟩, ?_⟩
  rintro ⟨a, b, rfl⟩
  simp [undelimit_delimit_append, dropDelimited_delimit_append]

theorem isValidWordPair_encProd (a b : List Bool) :
    isValidWordPair (encProd encBits encBits (a, b)) = true :=
  (isValidWordPair_iff _).mpr ⟨a, b, rfl⟩

@[fun_prop] theorem computableInPolyTime_isValidWordPair :
    ComputableInPolyTime isValidWordPair encBits encBool := by
  polytime [isValidWordPair]

/-- Decode a candidate salted signature `w : List Bool` as raw salt bits and an optional preimage
`(rBits, xOpt)`, rejecting malformed framings or salt lengths as `(List.replicate sLen false,
none)`. -/
@[expose] def parseSaltedSigWord (sLen : ℕ) (w : List Bool) : List Bool × Option (List Bool) :=
  if isValidWordPair w && decide ((undelimit w).length = sLen) then
    (undelimit w, decodePreimageWord (dropDelimited w))
  else
    (List.replicate sLen false, none)

/-- The salt bitstring returned by `parseSaltedSigWord sLen` always has length `sLen`. -/
@[simp, scoped grind =]
theorem parseSaltedSigWord_length (sLen : ℕ) (w : List Bool) :
    (parseSaltedSigWord sLen w).1.length = sLen := by
  dsimp only [parseSaltedSigWord]
  split_ifs with h
  · exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
  · simp

@[fun_prop] theorem computableInPolyTime_parseSaltedSigWord :
    ComputableInPolyTime (fun p : ℕ × List Bool => parseSaltedSigWord p.1 p.2)
      (encProd encUnary encBits) encWordOptPair := by
  unfold parseSaltedSigWord
  fun_prop

/-- Decode a candidate salted signature `w : List Bool` into `BitString sLen × Option (List Bool)`,
rejecting malformed framings, salt lengths, or option tags as `(fun _ => false, none)`. -/
@[expose] def decodeSaltedSig (sLen : ℕ) (w : List Bool) : BitString sLen × Option (List Bool) :=
  let p := parseSaltedSigWord sLen w
  (BitString.ofList sLen p.1, p.2)

theorem decodeSaltedSig_eq_parse (sLen : ℕ) (w : List Bool) :
    decodeSaltedSig sLen w =
      (BitString.ofList sLen (parseSaltedSigWord sLen w).1, (parseSaltedSigWord sLen w).2) :=
  rfl

/-- Any preimage decoded by `decodeSaltedSig` is no longer than the signature word. -/
theorem decodeSaltedSig_snd_length_le (sLen : ℕ) (w : List Bool) {s : List Bool}
    (h : (decodeSaltedSig sLen w).2 = some s) : s.length ≤ w.length := by
  dsimp only [decodeSaltedSig, parseSaltedSigWord] at h
  split_ifs at h
  exact (decodePreimageWord_length_le _ h).trans (length_dropDelimited_le w)

theorem decodeSaltedSig_encProd (sLen : ℕ) (r : BitString sLen) (xOpt : Option (List Bool)) :
    decodeSaltedSig sLen (encWordOptPair (encBitString sLen r, xOpt)) =
      (r, xOpt) := by
  have hv : isValidWordPair (delimit (List.ofFn r) ++ encSilentOption encBits xOpt) = true :=
    isValidWordPair_encProd (List.ofFn r) (encSilentOption encBits xOpt)
  simp [decodeSaltedSig, parseSaltedSigWord, encWordOptPair, hv, undelimit_delimit_append,
    dropDelimited_delimit_append]

/-- Decode a raw hash query word `w` into `Option (List Bool × BitString sLen)`, returning `some`
exactly on valid `encProd encBits encBits (m, encBitString sLen r)` encodings. -/
@[expose] def parseSaltedQuery? (sLen : ℕ) (w : List Bool) :
    Option (List Bool × BitString sLen) :=
  if isValidWordPair w && decide ((dropDelimited w).length = sLen) then
    some (undelimit w, BitString.ofList sLen (dropDelimited w))
  else
    none

theorem parseSaltedQuery?_encProd (sLen : ℕ) (m : List Bool) (r : BitString sLen) :
    parseSaltedQuery? sLen (encProd encBits encBits (m, encBitString sLen r)) = some (m, r) := by
  have hv : isValidWordPair (delimit m ++ List.ofFn r) = true :=
    isValidWordPair_encProd m (List.ofFn r)
  simp [parseSaltedQuery?, hv, undelimit_delimit_append, dropDelimited_delimit_append]

theorem parseSaltedQuery?_eq_some_iff (sLen : ℕ) (w : List Bool)
    (m : List Bool) (r : BitString sLen) :
    parseSaltedQuery? sLen w = some (m, r) ↔
      w = encProd encBits encBits (m, encBitString sLen r) := by
  refine ⟨fun h => ?_, fun h => h ▸ parseSaltedQuery?_encProd sLen m r⟩
  dsimp only [parseSaltedQuery?] at h
  split_ifs at h with hv
  simp only [isValidWordPair, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rw [encBitString_apply, BitString.ofFn_ofList hv.2]
  exact hv.1.symm

/-- Parse a word-level `(y, xOpt)` oracle answer as `(BitString tLen × Option (List Bool))`
without rejecting malformed option encodings except as `none`. -/
@[expose] def decodeWordPSReply (tLen : ℕ) (w : List Bool) :
    BitString tLen × Option (List Bool) :=
  (BitString.ofList tLen (undelimit w), decodePreimageWord (dropDelimited w))

theorem decodeWordPSReply_encProd (tLen : ℕ) (y : BitString tLen) (xOpt : Option (List Bool)) :
    decodeWordPSReply tLen (encWordOptPair (encBitString tLen y, xOpt)) =
      (y, xOpt) := by
  have heq : encWordOptPair (encBitString tLen y, xOpt) =
      encProd encBits encBits (List.ofFn y, encSilentOption encBits xOpt) := rfl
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
  keyGen_ppt : IsPPTOn encUnary (encProd encBits encBits) keyGen
  /-- Target bit width is computable in polynomial time in unary. -/
  targetLen_poly : ComputableInPolyTime targetLen encUnary encUnary
  /-- Forward evaluation is deterministic polynomial time. -/
  eval_poly : ComputableInPolyTime
    (fun p : ℕ × List Bool × List Bool => eval p.1 p.2.1 p.2.2)
    encTrapdoorInput encBits
  /-- Every output of `eval` has exact width `targetLen n`. -/
  eval_length : ∀ n pk s, (eval n pk s).length = targetLen n
  /-- Trapdoor inversion is uniform strict PPT. -/
  invert_ppt : IsPPTOn encTrapdoorInput (encSilentOption encBits)
    (fun p => invert p.1 p.2.1 p.2.2)
  /-- Simulated preimage sampling is uniform strict PPT. -/
  samplePreimage_ppt : IsPPTOn (encProd encUnary encBits) encBits
    (fun p => samplePreimage p.1 p.2)

attribute [scoped grind =] WordTrapdoorPreimageSystem.eval_length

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
      (encProd encTrapdoorInput (encSilentOption encBits)) encBool := by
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
    dsimp only [TrapdoorPreimageSystem.check, wordCheck, toTyped]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa only [encBitString_apply, BitString.ofFn_ofList (sys.eval_length n pk s)] using
        congrArg List.ofFn h
    · simpa only [encBitString_apply, BitString.ofList_ofFn] using
        congrArg (BitString.ofList (sys.targetLen n)) h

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
    IsPPTOn (encProd encUnary encBits) encWordOptPair
      (fun p : ℕ × List Bool => sys.wordSampleRealPair p.1 p.2) := by
  realize_ppt [wordSampleRealPair]

@[program_certificate]
theorem isPPTOn_wordSampleSimPair (sys : WordTrapdoorPreimageSystem) :
    IsPPTOn (encProd encUnary encBits) encWordOptPair
      (fun p : ℕ × List Bool => sys.wordSampleSimPair p.1 p.2) := by
  realize_ppt [wordSampleSimPair]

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
  let keyBound (n : ℕ) := ck * (n + 1) ^ dk
  let inputBound (n : ℕ) := 2 * n + 1 + keyBound n
  let psBound (n : ℕ) :=
    max (cr * (inputBound n + 1) ^ dr) (cs * (inputBound n + 1) ^ ds)
  have hKey : ∀ n keys, keys ∈ (ProbComp.eval (sys.keyGen n)).support →
      keys.1.length ≤ keyBound n ∧ keys.2.length ≤ keyBound n := fun n keys hkeys => by
    have hle := hk n keys hkeys
    constructor <;> enc_len [keyBound] at hle ⊢
  have hIn : ∀ {n w}, w.length ≤ keyBound n →
      (encProd encUnary encBits (n, w)).length ≤ inputBound n := fun {n w} hw => by
    enc_len [inputBound]
  refine ⟨keyBound, psBound, by dsimp [keyBound]; fun_prop,
    by dsimp [psBound, inputBound, keyBound]; fun_prop, hKey,
    fun n keys hkeys p hp => (hr (n, keys.2) p hp).trans (le_trans (Nat.mul_le_mul_left cr
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hIn (hKey n keys hkeys).2) 1) dr))
      (le_max_left _ _)),
    fun n keys hkeys p hp => (hs (n, keys.1) p hp).trans (le_trans (Nat.mul_le_mul_left cs
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hIn (hKey n keys hkeys).1) 1) ds))
      (le_max_right _ _))⟩

end WordTrapdoorPreimageSystem

/-- Word-level target preimage inverter (`INV` adversary): receives `(n, (pk, y))` and outputs an
optional candidate preimage `Option (List Bool)`. -/
abbrev WordPreimageInverter := ℕ → List Bool × List Bool → ProbComp (Option (List Bool))

/-- Efficiency predicate for a `WordPreimageInverter`. -/
@[expose] def WordPreimageInverter.IsPPT (I : WordPreimageInverter) : Prop :=
  IsPPTOn (encProd encUnary (encProd encBits encBits)) (encSilentOption encBits)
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
    WordTrapdoorPreimageSystem.toTyped, WordPreimageInverter.toTyped, BitString.eval_sampleList,
    BitString.uniformList, ProbComp.eval_uniform, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, _⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun y _ =>
      PMF.bind_congr_on_support _ _ _ fun xOpt _ =>
        congrArg PMF.pure (sys.toTyped_check_eq n pk y xOpt).symm

/-- Word-level preimage resistance (`INV`, `[KosugeXagawa2022]`, Section 2.2, Figure 3, and
Definition 4, pp. 8–9): every uniform classical strict-PPT `WordPreimageInverter` succeeds in
`wordTargetGame` with negligible probability. -/
@[expose] def WordPreimageResistant (sys : WordTrapdoorPreimageSystem) : Prop :=
  ∀ I : WordPreimageInverter, I.IsPPT →
    Negligible fun n => Game.succProbability (ProbComp.eval (wordTargetGame sys I n))

/-- Word-level preimage simulatability (`PS`) distinguisher: queries the `Unit` oracle for an
encoded `(y, xOpt)` pair and outputs a Boolean bit. -/
abbrev WordPSDistinguisher := ℕ → List Bool → FunctionOracleComp Unit Bool

/-- Typed view of a `WordPSDistinguisher` at parameter `n`, encoding oracle answers `(y, xOpt)` via
`encProd encBits (encSilentOption encBits)`. -/
@[expose] def WordPSDistinguisher.toTyped (sys : WordTrapdoorPreimageSystem)
    (D : WordPSDistinguisher) (n : ℕ) :
    PSDistinguisher (List Bool) (BitString (sys.targetLen n)) (List Bool) :=
  fun pk =>
    ProbOracleComp.simulate
      (fun _ => (fun yx : BitString (sys.targetLen n) × Option (List Bool) =>
        encProd encBits (encSilentOption encBits) (encBitString (sys.targetLen n) yx.1, yx.2)) <$>
        ProbOracleComp.query ())
      (D n pk)

/-- Real word `PS` experiment (`b = 0`). -/
@[expose] noncomputable def wordPsGameReal (sys : WordTrapdoorPreimageSystem)
    (D : WordPSDistinguisher) (n : ℕ) : Experiment := do
  let keys ← sys.keyGen n
  (D n keys.1).run fun _ =>
    encProd encBits (encSilentOption encBits) <$> sys.wordSampleRealPair n keys.2

/-- Simulated word `PS` experiment (`b = 1`). -/
@[expose] def wordPsGameSim (sys : WordTrapdoorPreimageSystem)
    (D : WordPSDistinguisher) (n : ℕ) : Experiment := do
  let keys ← sys.keyGen n
  (D n keys.1).run fun _ =>
    encProd encBits (encSilentOption encBits) <$> sys.wordSampleSimPair n keys.1

private theorem eval_wordPsGame_eq_of_pair (sys : WordTrapdoorPreimageSystem)
    (D : WordPSDistinguisher) (n : ℕ)
    {sampleW : List Bool × List Bool → ProbComp (List Bool × Option (List Bool))}
    {sampleT : List Bool × List Bool →
      ProbComp (BitString (sys.targetLen n) × Option (List Bool))}
    (hpair : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ProbComp.eval (encWordOptPair <$> sampleW keys) =
        ProbComp.eval ((fun yx : BitString (sys.targetLen n) × Option (List Bool) =>
          encWordOptPair (encBitString (sys.targetLen n) yx.1, yx.2)) <$> sampleT keys)) :
    ProbComp.eval (do
        let keys ← sys.keyGen n
        (D n keys.1).run fun _ => encWordOptPair <$> sampleW keys) =
      ProbComp.eval (do
        let keys ← sys.keyGen n
        (D.toTyped sys n keys.1).run fun _ => sampleT keys) := by
  simp only [WordPSDistinguisher.toTyped, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  rw [ProbOracleComp.run_simulate, ProbOracleComp.eval_run, ProbOracleComp.eval_run]
  congr 1
  funext q
  rcases q with k | ⟨⟩
  · rfl
  · simpa only [sumHandler, ProbOracleComp.run_map, ProbOracleComp.run_query] using
      hpair keys hkeys

theorem eval_wordPsGameReal_eq (sys : WordTrapdoorPreimageSystem)
    (D : WordPSDistinguisher) (n : ℕ) :
    ProbComp.eval (wordPsGameReal sys D n) =
      ProbComp.eval (psExperimentReal (sys.toTyped n) (D.toTyped sys n)) :=
  eval_wordPsGame_eq_of_pair sys D n fun ⟨pk, sk⟩ _ => by
    simp only [WordTrapdoorPreimageSystem.wordSampleRealPair,
      TrapdoorPreimageSystem.sampleRealPair, WordTrapdoorPreimageSystem.toTyped,
      BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform, pmf_norm,
      Function.comp_def, encBitString_apply]

theorem eval_wordPsGameSim_eq (sys : WordTrapdoorPreimageSystem)
    (D : WordPSDistinguisher) (n : ℕ) :
    ProbComp.eval (wordPsGameSim sys D n) =
      ProbComp.eval (psExperimentSim (sys.toTyped n) (D.toTyped sys n)) :=
  eval_wordPsGame_eq_of_pair sys D n fun ⟨pk, sk⟩ _ => by
    simp only [WordTrapdoorPreimageSystem.wordSampleSimPair,
      TrapdoorPreimageSystem.sampleSimPair, WordTrapdoorPreimageSystem.toTyped, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    simp [encBitString_apply, BitString.ofFn_ofList (sys.eval_length n pk s)]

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

/-- Compositional `ComputableInPolyTime` rule for `WordTrapdoorPreimageSystem.wordCheck`. -/
theorem computableInPolyTime_wordCheck_comp (sys : WordTrapdoorPreimageSystem)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {pk y : γ → List Bool}
    {xOpt : γ → Option (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary) (hpk : ComputableInPolyTime pk encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits)
    (hx : ComputableInPolyTime xOpt encIn (encSilentOption encBits)) :
    ComputableInPolyTime (fun a => sys.wordCheck (n a) (pk a) (y a) (xOpt a)) encIn encBool :=
  sys.computableInPolyTime_wordCheck.comp ((hn.prod (hpk.prod hy)).prod hx)

/-- Decode a word-level `(y, xOpt)` oracle reply preserving raw target bits bounded by `tLen`. -/
@[expose] def decodeWordPSReplyList (tLen : ℕ) (w : List Bool) : List Bool × Option (List Bool) :=
  ((undelimit w).take tLen, decodePreimageWord (dropDelimited w))

@[fun_prop] theorem computableInPolyTime_decodeWordPSReplyList :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeWordPSReplyList p.1 p.2)
      (encProd encUnary encBits) encWordOptPair := by
  unfold decodeWordPSReplyList
  fun_prop

theorem decodeWordPSReplyList_encProd {tLen : ℕ} (p : List Bool × Option (List Bool))
    (hp : p.1.length = tLen) :
    decodeWordPSReplyList tLen (encWordOptPair p) = p := by
  dsimp only [decodeWordPSReplyList]
  have heq : encWordOptPair p =
      encProd encBits encBits (p.1, encSilentOption encBits p.2) := rfl
  rw [heq, encProd_apply, encBits_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, decodePreimageWord_encOption]
  exact Prod.ext (List.take_of_length_le hp.le) rfl

/-- Boolean validity check matching `parseSaltedQuery? sLen w |>.isSome`. -/
@[expose] def isValidSaltedQuery (sLen : ℕ) (w : List Bool) : Bool :=
  isValidWordPair w && decide ((dropDelimited w).length = sLen)

@[fun_prop] theorem computableInPolyTime_isValidSaltedQuery :
    ComputableInPolyTime (fun p : ℕ × List Bool => isValidSaltedQuery p.1 p.2)
      (encProd encUnary encBits) encBool := by
  unfold isValidSaltedQuery
  fun_prop

@[simp, scoped grind =_]
theorem parseSaltedQuery?_isSome_eq (sLen : ℕ) (w : List Bool) :
    (parseSaltedQuery? sLen w).isSome = isValidSaltedQuery sLen w := by
  dsimp only [parseSaltedQuery?, isValidSaltedQuery]
  split_ifs with h <;> simp [h]

private theorem support_sampleList_length {m : ℕ} {w : List Bool}
    (hw : w ∈ (ProbComp.eval (BitString.sampleList m)).support) : w.length = m :=
  BitString.length_of_mem_support_uniformList (BitString.eval_sampleList m ▸ hw)

/-- Polynomial upper bound on public-key lengths produced by `sys.keyGen`. -/
theorem invTable_len_of_keyGen {sys : WordTrapdoorPreimageSystem} :
    ∃ keyC keyD : ℕ, ∀ (n : ℕ) (keys : List Bool × List Bool),
      keys ∈ (ProbComp.eval (sys.keyGen n)).support →
        keys.1.length ≤ keyC * (n + 1) ^ keyD := by
  obtain ⟨ck, dk, hk⟩ := sys.keyGen_ppt.length_le
  refine ⟨ck, dk, fun n keys hkeys => ?_⟩
  have hle := hk n keys hkeys
  enc_len at hle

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
  by_cases hg : ∃ f : ∀ i, A i, (fun i => inj i (f i)) = g
  · obtain ⟨f, rfl⟩ := hg
    rw [PMF.map_apply_eq_of_unique _ rfl fun a _ h => funext fun i => hinj i (congrFun h i),
      PMF.pi_apply, PMF.pi_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (PMF.map_apply_eq_of_unique (p i) rfl fun _ _ h => hinj i h).symm
  · rw [PMF.map_apply_eq_zero_of_forall_ne _ fun a _ h => hg ⟨a, h⟩, PMF.pi_apply]
    have hmiss : ∃ i, ∀ a : A i, inj i a ≠ g i := by
      by_contra hall
      push Not at hall
      choose f hf using hall
      exact hg ⟨f, funext hf⟩
    obtain ⟨i₀, hi₀⟩ := hmiss
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
      (PMF.map_apply_eq_zero_of_forall_ne (p i₀) (f := inj i₀) (b := g i₀) fun a _ => hi₀ a)).symm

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
  let keyB (n : ℕ) := ck * (n + 1) ^ dk
  let invIn (n : ℕ) := 2 * n + 1 + (2 * keyB n + 1 + ct * (n + 1) ^ dt)
  let invBound (n : ℕ) := ci * (invIn n + 1) ^ di
  let sampleIn (n : ℕ) := 2 * n + 1 + keyB n
  let samplePreBound (n : ℕ) := cs * (sampleIn n + 1) ^ ds
  refine ⟨invBound, samplePreBound, by dsimp [invBound, invIn, keyB]; fun_prop,
    by dsimp [samplePreBound, sampleIn, keyB]; fun_prop, fun n keys hkeys y s hs_sup => ?_,
    fun n keys hkeys s hs_sup => ?_⟩
  · have hkl := hk n keys hkeys
    have htl := ht n
    have hin : (encTrapdoorInput (n, keys.2, encBitString (sys.targetLen n) y)).length ≤
        invIn n := by
      enc_len [encTrapdoorInput, encBitString_apply, List.length_ofFn, invIn, keyB] at hkl ⊢
    exact (by simp : s.length ≤ (encSilentOption encBits (some s)).length).trans
      ((hi (n, keys.2, encBitString (sys.targetLen n) y) (some s) hs_sup).trans
        (Nat.mul_le_mul_left ci (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) di)))
  · have hkl := hk n keys hkeys
    have hin : (encProd encUnary encBits (n, keys.1)).length ≤ sampleIn n := by
      enc_len [sampleIn, keyB] at hkl ⊢
    exact (hs (n, keys.1) s hs_sup).trans
      (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) ds))

/-- Polynomial upper bound on preimage lengths produced by `sys.invert n`. -/
noncomputable def sysInvBound (sys : WordTrapdoorPreimageSystem) (n : ℕ) : ℕ :=
  (exists_preimageLengthBounds sys).choose n

/-- Every preimage produced by `sys.invert n` on keys from `sys.keyGen n` has length at most
`sysInvBound sys n`. -/
theorem sysInvBound_spec (sys : WordTrapdoorPreimageSystem) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (sys.keyGen n)).support)
    (y : BitString (sys.targetLen n)) {s : List Bool}
    (hs : some s ∈
      (ProbComp.eval (sys.invert n keys.2 (encBitString (sys.targetLen n) y))).support) :
    s.length ≤ sysInvBound sys n :=
  (exists_preimageLengthBounds sys).choose_spec.choose_spec.2.2.1 n keys hkeys y s hs

/-- `sysInvBound sys` is computable in polynomial time (`encUnary → encUnary`). -/
theorem computableInPolyTime_sysInvBound (sys : WordTrapdoorPreimageSystem) :
    ComputableInPolyTime (sysInvBound sys) encUnary encUnary :=
  (exists_preimageLengthBounds sys).choose_spec.choose_spec.1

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

/-- Typed `TrapdoorPreimageSystem` induced by `sys` at parameter `n` with preimages clipped to
`BoundedWord bound`. -/
@[expose] noncomputable def toBoundedTyped (sys : WordTrapdoorPreimageSystem) (n bound : ℕ) :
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
    pure (encSilentOption encBits (sk.2 (encBitString (sys.targetLen n) y)))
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
    let y ← OracleComp.query (encProd encBits encBits (m, encBitString (saltLen n) coins.1))
    pure (encProd encBits (encSilentOption encBits) (encBitString (saltLen n) coins.1, coins.2 y))
  verify pk m sigWord :=
    let d := decodeSaltedSig (saltLen n) sigWord
    do
      let y ← OracleComp.query (encProd encBits encBits (m, encBitString (saltLen n) d.1))
      pure (sys.wordCheck n pk (encBitString (sys.targetLen n) y) d.2)

private theorem wordCheck_clipPreimageWord_of_invertCorrect (sys : WordTrapdoorPreimageSystem)
    (n : ℕ) (hcorr : (sys.toTyped n).InvertCorrect) {keys : List Bool × List Bool}
    (hks : keys ∈ (ProbComp.eval (sys.keyGen n)).support) (y : BitString (sys.targetLen n))
    {tbl : BitString (sys.targetLen n) → Option { s : List Bool // s.length ≤ sysInvBound sys n }}
    (htbl : ∀ y', ∃ opt ∈ (ProbComp.eval
        (sys.invert n keys.2 (encBitString (sys.targetLen n) y'))).support,
      clipPreimageWord (sysInvBound sys n) opt = tbl y') :
    sys.wordCheck n keys.1 (encBitString (sys.targetLen n) y) ((tbl y).map Subtype.val) = true := by
  obtain ⟨opt, hopt, hclip⟩ := htbl y
  obtain ⟨s, rfl, heval⟩ := hcorr keys hks y opt hopt
  have hbound : s.length ≤ sysInvBound sys n := sysInvBound_spec sys n hks y hopt
  have heval_bits : sys.eval n keys.1 s = encBitString (sys.targetLen n) y := by
    simpa only [WordTrapdoorPreimageSystem.toTyped, encBitString_apply,
      BitString.ofFn_ofList (sys.eval_length n keys.1 s)] using congrArg List.ofFn heval
  rw [← hclip]
  simp [clipPreimageWord, hbound, WordTrapdoorPreimageSystem.wordCheck, heval_bits]

private theorem mem_support_oracle_eq_of_signed {Digest : Type} [Fintype Digest] [Nonempty Digest]
    {q : List Bool} {cache cache₁ : List (List Bool × Digest)} {y y₂ : Digest}
    (hy : (y, cache₁) ∈ ((ROMSignature.oracle Digest q).run cache).support)
    (hy' : y₂ ∈ (((ROMSignature.oracle Digest q).run cache₁).map Prod.fst).support) :
    y₂ = y := by
  dsimp only [ROMSignature.oracle, StateT.run] at hy
  have hlookup :=
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hy).1
  have hor := ROMSignature.run_oracle_of_lookup_eq_some hlookup
  supp_cases hy' [hor]
  rfl

/-- Completeness of `wordDetScheme`: when `(sys.toTyped n).InvertCorrect` holds, every signature
produced by `wordDetScheme sys n` verifies under the same random-oracle cache. -/
theorem wordDetScheme_correct (sys : WordTrapdoorPreimageSystem)
    (n : ℕ) (hcorr : (sys.toTyped n).InvertCorrect) :
    (wordDetScheme sys n).Correct := by
  intro keys hkeys m _ _ cache signed hsigned verified hverified
  supp_cases hkeys [wordDetScheme] with ⟨⟨pk, sk⟩, hks, invTable, htable, rfl⟩
  supp_cases htable [wordInvTable, PMF.mem_support_pi_iff] with ⟨tbl, htbl, rfl⟩
  supp_cases hsigned [wordDetScheme, interp_norm] with ⟨⟨y, cache₁⟩, hy, rfl⟩
  supp_cases hverified [wordDetScheme, interp_norm] with ⟨y₂, hy', rfl⟩
  have heq : y₂.1 = y := mem_support_oracle_eq_of_signed hy
    (by rw [PMF.mem_support_map_iff]; exact ⟨y₂, hy', rfl⟩)
  rw [heq, decodePreimageWord_encOption]
  simpa only [encBitString_apply, BitString.ofList_ofFn] using
    wordCheck_clipPreimageWord_of_invertCorrect sys n hcorr hks y htbl

/-- Completeness of `wordSaltedScheme`: when `(sys.toTyped n).InvertCorrect` holds, every
signature produced by `wordSaltedScheme sys saltLen n` verifies under the same random-oracle
cache. -/
theorem wordSaltedScheme_correct (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (n : ℕ) (hcorr : (sys.toTyped n).InvertCorrect) :
    (wordSaltedScheme sys saltLen n).Correct := by
  intro keys hkeys m coins hcoins cache signed hsigned verified hverified
  replace hcoins := (PMF.mem_support_iff _ coins).mpr hcoins
  supp_cases hcoins [wordSaltedScheme] with ⟨r, f, hf, rfl⟩
  supp_cases hf [wordInvTable, PMF.mem_support_pi_iff] with ⟨tbl, htbl, rfl⟩
  supp_cases hsigned [wordSaltedScheme, interp_norm] with ⟨⟨y, cache₁⟩, hy, rfl⟩
  supp_cases hverified [wordSaltedScheme, interp_norm, decodeSaltedSig_encProd] with ⟨y₂, hy', rfl⟩
  have heq : y₂.1 = y := mem_support_oracle_eq_of_signed hy
    (by rw [PMF.mem_support_map_iff]; exact ⟨y₂, hy', rfl⟩)
  rw [heq]
  exact wordCheck_clipPreimageWord_of_invertCorrect sys n hcorr hkeys y htbl

/-- Clipping an optional word preimage and projecting `Subtype.val` is the identity when its
payload length is at most `bound`. -/
theorem clipPreimageWord_map_val_eq (bound : ℕ) {xOpt : Option (List Bool)}
    (hx : ∀ s, xOpt = some s → s.length ≤ bound) :
    (clipPreimageWord bound xOpt).map Subtype.val = xOpt := by
  cases xOpt with
  | none => rfl
  | some s => simp [clipPreimageWord, hx s rfl]

/-- Target verification under `toBoundedTyped` agrees with `sys.wordCheck`. -/
@[simp]
theorem toBoundedTyped_check_eq (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (pk : List Bool) (y : BitString (sys.targetLen n)) (xOpt : Option (BoundedWord bound)) :
    (toBoundedTyped sys n bound).check pk y xOpt =
      sys.wordCheck n pk (encBitString (sys.targetLen n) y) (xOpt.map Subtype.val) := by
  cases xOpt with
  | none => rfl
  | some s => exact sys.toTyped_check_eq n pk y (some s.val)

/-- Projecting the bounded inversion table of `toBoundedTyped` recovers `wordInvTable` whenever
`sysInvBound sys n ≤ bound`. -/
theorem wordInvTable_eq_map (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (hbound : sysInvBound sys n ≤ bound) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (sys.keyGen n)).support) :
    (PMF.pi fun y : BitString (sys.targetLen n) =>
        ProbComp.eval ((toBoundedTyped sys n bound).invert keys.2 y)).map
      (fun tbl y => (tbl y).map Subtype.val) =
      wordInvTable sys n keys.2 := by
  let widen : Option (BoundedWord (sysInvBound sys n)) → Option (BoundedWord bound) :=
    Option.map fun x => ⟨x.val, x.property.trans hbound⟩
  have hpi :
      (PMF.pi fun y : BitString (sys.targetLen n) =>
        ProbComp.eval ((toBoundedTyped sys n bound).invert keys.2 y)) =
      (PMF.pi fun y : BitString (sys.targetLen n) =>
        (ProbComp.eval (sys.invert n keys.2 (encBitString (sys.targetLen n) y))).map
          (clipPreimageWord (sysInvBound sys n))).map (fun tbl y => widen (tbl y)) := by
    rw [map_pi_of_injective (fun _ => widen) (fun _ a b hab => by
        cases a <;> cases b <;> simp_all [widen, Subtype.ext_iff])]
    congr 1
    funext y
    simp only [toBoundedTyped, pmf_norm]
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
  dsimp only [Function.comp_def, widen]
  cases tbl y <;> rfl

private theorem wordSampleRealPair_eq_map (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (hbound : sysInvBound sys n ≤ bound) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (sys.keyGen n)).support) :
    ProbComp.eval (sys.wordSampleRealPair n keys.2) =
      (ProbComp.eval ((toBoundedTyped sys n bound).sampleRealPair keys.2)).map
        (fun yx => (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val)) := by
  simp only [WordTrapdoorPreimageSystem.wordSampleRealPair,
    TrapdoorPreimageSystem.sampleRealPair, toBoundedTyped, BitString.eval_sampleList,
    BitString.uniformList, ProbComp.eval_uniform, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun y _ =>
    PMF.bind_congr_on_support _ _ _ fun xOpt hx => ?_
  cases xOpt with
  | none => simp [clipPreimageWord]
  | some s => simp [clipPreimageWord, (sysInvBound_spec sys n hkeys y hx).trans hbound]

/-- Simulated word `PS` pairs match the encoded image of
`(toBoundedTyped sys n bound).sampleSimPair` when every simulated preimage has length at most
`bound`. -/
theorem wordSampleSimPair_eq_map (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    {keys : List Bool × List Bool}
    (hbound : ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound) :
    ProbComp.eval (sys.wordSampleSimPair n keys.1) =
      (ProbComp.eval ((toBoundedTyped sys n bound).sampleSimPair keys.1)).map
        (fun yx => (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val)) := by
  simp only [WordTrapdoorPreimageSystem.wordSampleSimPair, TrapdoorPreimageSystem.sampleSimPair,
    toBoundedTyped, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  simp [hbound s hs, encBitString_apply, BitString.ofFn_ofList (sys.eval_length n keys.1 s)]

/-- Decoding a bounded-length word `PS` oracle reply recovers the encoded typed pair. -/
theorem eval_bind_take_decodeWordPSReplyList
    {tLen bound psB : ℕ} {α : Type}
    {O_w : ProbComp (List Bool)} {O_t : ProbComp (BitString tLen × Option (BoundedWord bound))}
    (hO_bound : ∀ w ∈ (ProbComp.eval O_w).support, w.length ≤ psB)
    (hO_eq : ProbComp.eval O_w =
      (ProbComp.eval O_t).map fun yx =>
        encProd encBits (encSilentOption encBits) (encBitString tLen yx.1, yx.2.map Subtype.val))
    (k : List Bool × Option (List Bool) → PMF α) :
    (ProbComp.eval O_w).bind
      (fun yxWord => k (decodeWordPSReplyList tLen (List.take psB yxWord))) =
    (ProbComp.eval O_t).bind
      (fun yx => k (encBitString tLen yx.1, yx.2.map Subtype.val)) := by
  rw [hO_eq, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun yx hyx => ?_
  have hlen := hO_bound _ (by rw [hO_eq, PMF.mem_support_map_iff]; exact ⟨yx, hyx, rfl⟩)
  dsimp only [Function.comp_def]
  rw [List.take_of_length_le hlen,
    decodeWordPSReplyList_encProd _ (by simp [encBitString_apply])]

/-- Preimage resistance (`WordPreimageResistant`) implies negligible inverse target-space size
`2 ^ (-sys.targetLen n)`. -/
theorem negligible_inv_two_pow_targetLen_of_wordPreimageResistant
    (sys : WordTrapdoorPreimageSystem) (hInv : WordPreimageResistant sys) :
    Negligible fun n => (2 : ℝ≥0)⁻¹ ^ sys.targetLen n := by
  let I_const : WordPreimageInverter := fun _ _ => pure (some [])
  have hI_ppt : I_const.IsPPT := by realize_ppt [WordPreimageInverter.IsPPT, I_const]
  refine (hInv I_const hI_ppt).congr fun n => ?_
  have hsucc :
      ((ProbComp.eval (wordTargetGame sys I_const n)) true : ℝ≥0∞) =
        ((2 : ℝ≥0)⁻¹ ^ sys.targetLen n : ℝ≥0∞) := by
    rw [eval_wordTargetGame_eq]
    simp only [Signature.targetExperiment, TrapdoorPreimageSystem.toRawScheme,
      WordTrapdoorPreimageSystem.toTyped, WordPreimageInverter.toTyped, I_const,
      TrapdoorPreimageSystem.check, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.pure_bind, PMF.bind_apply]
    have hinner (keys : List Bool × List Bool) :
        (∑' y : BitString (sys.targetLen n),
          PMF.uniformOfFintype (BitString (sys.targetLen n)) y *
            PMF.pure (decide (BitString.ofList (sys.targetLen n) (sys.eval n keys.1 []) = y))
              true) = ((2 : ℝ≥0)⁻¹ ^ sys.targetLen n : ℝ≥0∞) := by
      set tgt := BitString.ofList (sys.targetLen n) (sys.eval n keys.1 [])
      rw [tsum_congr (g := fun y =>
          if y = tgt then ((Fintype.card (BitString (sys.targetLen n)) : ℝ≥0∞)⁻¹) else 0)
        (fun y => by
          rw [PMF.pure_apply, PMF.uniformOfFintype_apply]
          by_cases hy : y = tgt <;> simp [hy, eq_comm]),
        tsum_ite_eq]
      simp [Fintype.card_bool, ENNReal.inv_pow]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [← ENNReal.coe_inj, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  exact hsucc

/-- Filter a word-keyed random-oracle association cache to well-formed queries parsed by `parse`,
mapping stored values through `g`. -/
@[expose] def filterGoodCache {Q V V' : Type} (parse : List Bool → Option Q) (g : V → V')
    (cache : List (List Bool × V)) : List (Q × V') :=
  cache.filterMap fun e => (parse e.1).map fun q => (q, g e.2)

/-- Filter a word-keyed random-oracle association cache to malformed queries rejected by `parse`,
mapping stored values through `g`. -/
@[expose] def filterBadCache {Q V V' : Type} (parse : List Bool → Option Q) (g : V → V')
    (cache : List (List Bool × V)) : List (List Bool × V') :=
  cache.filterMap fun e => if (parse e.1).isNone then some (e.1, g e.2) else none

/-- Looking up a well-formed query `q` in `filterGoodCache` agrees with looking up `encodeQ q`
in the word cache when `parse` characterizes the image of `encodeQ`. -/
theorem lookup_filterGoodCache {Q V V' : Type} [DecidableEq Q]
    (parse : List Bool → Option Q) (encodeQ : Q ↪ List Bool)
    (hparse : ∀ w q, parse w = some q ↔ w = encodeQ q)
    (g : V → V') (cache : List (List Bool × V)) (q : Q) :
    (filterGoodCache parse g cache).lookup q = (cache.lookup (encodeQ q)).map g := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, y⟩
    simp only [filterGoodCache, List.filterMap_cons] at ih ⊢
    cases hp : parse w with
    | none =>
      have hne : (encodeQ q == w) = false :=
        beq_false_of_ne fun h => by have := (hparse w q).mpr h.symm; simp [hp] at this
      simp [List.lookup_cons, hne, ih]
    | some q' =>
      have heqW := (hparse w q').mp hp
      by_cases hqq : q = q'
      · subst hqq
        simp [heqW]
      · simp [List.lookup_cons, beq_false_of_ne hqq,
          beq_false_of_ne fun h => hqq (encodeQ.injective (h.trans heqW)), ih]

/-- Looking up a malformed query word `w` (`parse w = none`) in `filterBadCache` agrees with
looking up `w` in the word cache. -/
theorem lookup_filterBadCache {Q V V' : Type}
    (parse : List Bool → Option Q) (g : V → V')
    (cache : List (List Bool × V)) {w : List Bool} (hw : parse w = none) :
    (filterBadCache parse g cache).lookup w = (cache.lookup w).map g := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w', y⟩
    simp only [filterBadCache, List.filterMap_cons] at ih ⊢
    cases hp : parse w' with
    | none =>
      by_cases heq : w = w'
      · subst heq
        simp
      · simp only [Option.isNone_none, ↓reduceIte, List.lookup_cons, beq_false_of_ne heq, ih]
    | some _ =>
      have hne : (w == w') = false :=
        beq_false_of_ne fun h => by subst h; simp [hw] at hp
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, hne, ih]

/-- Lift an oracle-matched word-vs-typed `PS` distinguisher equality to both the real and
simulated `wordPsGame` worlds. -/
theorem eval_wordPsGame_eq_of_typed (sys : WordTrapdoorPreimageSystem)
    (psW : WordPSDistinguisher) (n bound : ℕ) (psBound : ℕ → ℕ)
    (hpsReal : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ p ∈ (ProbComp.eval (sys.wordSampleRealPair n keys.2)).support,
        (encProd encBits (encSilentOption encBits) p).length ≤ psBound n)
    (hpsSim : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ p ∈ (ProbComp.eval (sys.wordSampleSimPair n keys.1)).support,
        (encProd encBits (encSilentOption encBits) p).length ≤ psBound n)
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
            (fun yx => encProd encBits (encSilentOption encBits)
              (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val)) →
        ProbComp.eval ((psW n pk).run (fun _ => O_w)) =
          ProbComp.eval ((psT pk).run O_t)) :
    ProbComp.eval (wordPsGameReal sys psW n) =
        ProbComp.eval (psExperimentReal (toBoundedTyped sys n bound) psT) ∧
      ProbComp.eval (wordPsGameSim sys psW n) =
        ProbComp.eval (psExperimentSim (toBoundedTyped sys n bound) psT) := by
  have hbranch
      (sW : List Bool × List Bool → ProbComp (List Bool × Option (List Bool)))
      (sT : List Bool × List Bool →
        ProbComp (BitString (sys.targetLen n) × Option (BoundedWord bound)))
      (hb : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
        ∀ p ∈ (ProbComp.eval (sW keys)).support, (encWordOptPair p).length ≤ psBound n)
      (heq : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
        ProbComp.eval (sW keys) = (ProbComp.eval (sT keys)).map
          fun yx => (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val)) :
      ProbComp.eval (do let keys ← sys.keyGen n; (psW n keys.1).run fun _ =>
          encWordOptPair <$> sW keys) =
        ProbComp.eval (do let keys ← sys.keyGen n; (psT keys.1).run fun _ => sT keys) := by
    simp only [ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys =>
      hOfOracle pk sk hkeys _ _
        (fun _ hyx => by supp_cases hyx with ⟨p, hp, rfl⟩; exact hb (pk, sk) hkeys p hp)
        (by rw [ProbComp.eval_map, heq (pk, sk) hkeys, PMF.map_comp]; rfl)
  exact ⟨hbranch (fun k => sys.wordSampleRealPair n k.2)
      (fun k => (toBoundedTyped sys n bound).sampleRealPair k.2) hpsReal
      (fun _ hk => wordSampleRealPair_eq_map sys n bound hboundInv hk),
    hbranch (fun k => sys.wordSampleSimPair n k.1)
      (fun k => (toBoundedTyped sys n bound).sampleSimPair k.1) hpsSim
      (fun _ hk => wordSampleSimPair_eq_map sys n bound (hboundSample _ hk))⟩

/-- Evaluating `ProbComp.sampleDyadicIndex budget` agrees with casting a uniform draw on
`Fin ((dyadicSize budget - 1) + 1)` to `ℕ`. -/
theorem eval_sampleDyadicIndex_eq_map_val (budget : ℕ) :
    ProbComp.eval (ProbComp.sampleDyadicIndex budget) =
      (PMF.uniformOfFintype (Fin ((dyadicSize budget - 1) + 1))).map Fin.val := by
  rw [ProbComp.eval_sampleDyadicIndex]
  have : NeZero (dyadicSize budget) := ⟨Nat.ne_of_gt (dyadicSize_pos budget)⟩
  have hcast : ∀ {a b : ℕ} [NeZero a] [NeZero b], a = b →
      (PMF.uniformOfFintype (Fin a)).map Fin.val =
        (PMF.uniformOfFintype (Fin b)).map Fin.val := by
    rintro a b _ _ rfl; rfl
  exact hcast (Nat.sub_add_cancel (dyadicSize_pos budget)).symm

/-- Reduce `wordTargetGame` of a dyadic-guessing word inverter against `Signature.targetExperiment`
of a uniform-guessing typed inverter on `toBoundedTyped` to matching their inner
`(pk, yStar, jStar)` distributions. -/
theorem eval_wordTargetGame_eq_toBoundedTyped_of_dyadic
    (sys : WordTrapdoorPreimageSystem) (n bound budget : ℕ)
    (I_w : WordPreimageInverter)
    (I_t : List Bool → BitString (sys.targetLen n) → ProbComp (Option (BoundedWord bound)))
    (runW : List Bool → List Bool → ℕ → ProbComp (Option (List Bool)))
    (runT : List Bool → BitString (sys.targetLen n) → Fin (dyadicSize budget - 1 + 1) →
      ProbComp (Option (BoundedWord bound)))
    (hI_w : ∀ pk y, I_w n (pk, y) = (do
      let jVal ← ProbComp.sampleDyadicIndex budget
      runW pk y jVal))
    (hI_t : ∀ pk y, I_t pk y = (do
      let jStar ← ProbComp.unifFin (dyadicSize budget - 1)
      runT pk y jStar))
    (hmatch : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      ∀ (yStar : BitString (sys.targetLen n)) (jStar : Fin (dyadicSize budget - 1 + 1)),
        (ProbComp.eval (runW pk (encBitString (sys.targetLen n) yStar) jStar.val)).bind
          (fun xOpt => PMF.pure (sys.wordCheck n pk (encBitString (sys.targetLen n) yStar) xOpt)) =
        (ProbComp.eval (runT pk yStar jStar)).bind
          (fun xOpt => PMF.pure ((toBoundedTyped sys n bound).check pk yStar xOpt))) :
    ProbComp.eval (wordTargetGame sys I_w n) =
      ProbComp.eval (Signature.targetExperiment (toBoundedTyped sys n bound).toRawScheme
        (fun _ => ProbComp.uniform (BitString (sys.targetLen n))) I_t) := by
  simp only [wordTargetGame, Signature.targetExperiment, TrapdoorPreimageSystem.toRawScheme,
    toBoundedTyped, hI_w, hI_t, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    ProbComp.eval_unifFin, BitString.eval_sampleList, BitString.uniformList, pmf_norm,
    eval_sampleDyadicIndex_eq_map_val]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys =>
    PMF.bind_congr_on_support _ _ _ fun yStar _ =>
      PMF.bind_congr_on_support _ _ _ fun jStar _ =>
        hmatch pk sk hkeys yStar jStar

/-- Combined per-parameter length bound covering `sysInvBound`, `sys.samplePreimage`, and
extracted preimages from replayed `savedWordReplay` / `savedCoinForger` outputs. -/
theorem exists_savedWordReplay_forgePreimage_le (sys : WordTrapdoorPreimageSystem)
    {keyC keyD c d k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hreplay : IsOraclePPTOn ROMSignature.encReplayInput (encProd encBits encBits)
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
  obtain ⟨keyBound, _, _, _, hkeyLen, _, _⟩ := sys.exists_bounds
  obtain ⟨cOut, dOut, hout⟩ := hreplay.length_le
  let inBound (n : ℕ) := 2 * n + 4 + 2 * keyBound n + savedCoinBudget c d keyC keyD n
  let outBound (n : ℕ) := cOut * (inBound n + 1) ^ dOut
  let smpB := (exists_preimageLengthBounds sys).choose_spec.choose
  have hsmpB := (exists_preimageLengthBounds sys).choose_spec.choose_spec.2.2.2
  let bound (n : ℕ) := max (sysInvBound sys n) (max (smpB n) (outBound n))
  refine ⟨bound, fun n => ?_⟩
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
    rintro pk coins State oracle s s' res ⟨sk, hkeys⟩ hcoins hsup x hx
    have hpk : pk.length ≤ keyBound n := (hkeyLen n (pk, sk) hkeys).1
    have hin : (ROMSignature.encReplayInput (n, pk, coins)).length ≤ inBound n := by
      enc_len [ROMSignature.encReplayInput, hcoins, inBound]
    have hle := (hout (n, pk, coins) State oracle s s' res
      (by simpa only [ROMSignature.runWith_savedWordReplay] using hsup)).trans
      (Nat.mul_le_mul_left cOut (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) dOut))
    have hres : res.2.length ≤ outBound n := by enc_len [outBound] at hle ⊢
    exact ((hextract_le n res.2 x hx).trans hres).trans (le_max_of_le_right (le_max_right _ _))
  refine ⟨le_max_left _ _,
    fun keys hkeys s hs => (hsmpB n keys hkeys s hs).trans (le_max_of_le_right (le_max_left _ _)),
    hforgeOracle, ?_⟩
  intro keys coins State oracle s s' res hkeys hcoinsSup hsup x hx
  change (res, s') ∈ (OracleComp.runWith oracle
    (ROMSignature.savedWordReplay machine
      (fun op w => ROMSignature.wordQuery (encBitString (sys.targetLen n)) op w)
      c d keyC keyD (n, keys.1, coins)) s).support at hsup
  rw [ROMSignature.savedWordReplay_eq_interpret, OracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_interpret, ← OracleComp.runWith_eq_run_interpret] at hsup
  exact hforgeOracle keys.1 coins State
    (fun q st => (OracleComp.interpret oracle
      (ROMSignature.wordQuery (encBitString (sys.targetLen n)) q.1 q.2)).run st)
    s s' res ⟨keys.2, hkeys⟩ (support_sampleList_length hcoinsSup) hsup x hx

end Cslib.Crypto.UOV.HashAndSign
