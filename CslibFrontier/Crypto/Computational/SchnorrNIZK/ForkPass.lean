/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Native word-level Schnorr Fiat–Shamir NIZK extraction games and forking pass

Defines the option-commitment Schnorr Sigma protocol `schnorrOptSigma`, two pairs of native
word-level adaptive Fiat–Shamir NIZK extraction games over a `DecodablePrimeOrderGroupFamily`, and
one strict-PPT native forking pass (`schnorrNIZKForkPass`) realizing both two-pass forking
extractors (`fiatShamirNIZKSimExtractWith` and `fiatShamirNIZKSimExtract`):

1. **Witness-gated real-prove extraction (`checkWitness = true`)**:
   `schnorrNativeNIZKRealExtGameOn` and `schnorrNativeNIZKRealExtGame` expose
   `schnorrNIZKRealHandler`, whose prove channel checks caller-supplied `(x, y)` with `x • g = y`
   on a non-programmable random oracle and discards `sk`.
2. **Witness-free adaptive simulation-extractability (`checkWitness = false`)**:
   `schnorrNativeNIZKSimExtGameOn` and `schnorrNativeNIZKSimExtGame` expose
   `schnorrNIZKSimHandler`, whose prove channel takes a canonical statement `y` alone, runs the
   programmable-ROM simulator overwriting `(y, some t)` at the head of the shared cache, and logs
   `(y, some t)` in `proved`.

Plain random-oracle proof-of-knowledge extraction lives in
`CslibFrontier.Crypto.Computational.SchnorrNIZK.PoK`; two-pass simulation extractors, lazy
`PMF.pi` equivalence, and discrete-log security live in
`CslibFrontier.Crypto.Computational.SchnorrNIZK.Security`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrOptSigma`, `schnorrOptExtract`,
  `schnorrOptSimulate`: option-commitment Schnorr Sigma protocol.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.decodeNIZKPoint`, `schnorrNIZKSimCommit`,
  `schnorrNIZKHashHandler`, `schnorrNIZKRealHandler`, `schnorrNIZKSimHandler`,
  `schnorrNativeNIZKPost`: canonical `(y, t)` codec, handlers, and game post-processing.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNativeNIZKRealExtGameOn`,
  `schnorrNativeNIZKRealExtGame`, `schnorrNativeNIZKSimExtGameOn`, `schnorrNativeNIZKSimExtGame`:
  native witness-gated real-prove and witness-free simulation-extractability games.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKValid`, `schnorrNIZKSimRoute`,
  `decodeNIZKOutput`, `schnorrNIZKSimProver`, `NIZKSimCoin`, `NIZKQuerySlot`, `NIZKForkBanks`,
  `NIZKForkPassInput`, `NIZKForkResult`, `encodeQuerySlot`, `NIZKBanksMatch`, `nizkProveOut`,
  `nizkTypedSimRawStep`, `nizkQuerySlotOf`, `nizkTypedRunLog`, `schnorrNIZKForkPass`: typed
  adaptive prover interface and strict-PPT native forking pass.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrOptSigma_specialSoundness`,
  `schnorrOptSigma_specialHVZK`, `schnorrOptSigma_unpredictableCommitments`: Sigma-protocol
  properties of `schnorrOptSigma`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_schnorrNIZKForkPass`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.eval_schnorrNIZKSimForkPass`: strict-PPT certificate
  and exact agreement with `OracleComp.forkingAlgorithm` on `simForkingProg`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2 and 20.3.3–20.3.5.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability OracleComp Turing.MultiTapeTM Protocols Protocols.SigmaProtocol
  Protocols.ROMSignature PrimeOrderGroupFamily
open scoped ENNReal NNReal

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Option-commitment Schnorr Sigma protocol -/

section OptSigma

variable (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)

/-- Option-commitment wrapper around `F.schnorrBitSigma d hm`: honest commitments are `some t`,
while `none` always rejects. Having `T = Option (F.Carrier d)` keeps `T` finite for
`fiatShamirNIZKSimExtract` while letting word-level decoding map malformed commitments to `none`
without risking accidental verification. -/
@[expose] noncomputable def schnorrOptSigma :
    SigmaProtocol (ZMod (F.order d)) (F.Carrier d) (Option (F.Carrier d)) (BitString m)
      (ZMod (F.order d)) where
  State := ZMod (F.order d)
  commit x y := ((F.schnorrBitSigma d hm).commit x y).map fun (t, st) => (some t, st)
  respond x y st c := (F.schnorrBitSigma d hm).respond x y st c
  verify y t? c z := match t? with
    | none => false
    | some t => (F.schnorrBitSigma d hm).verify y t c z

/-- Special-soundness extractor for `schnorrOptSigma`: `(c - c')⁻¹ * (z - z')` in `ZMod q`. -/
@[expose] def schnorrOptExtract :
    F.Carrier d → Option (F.Carrier d) → BitString m → ZMod (F.order d) → BitString m →
      ZMod (F.order d) → ZMod (F.order d) :=
  fun _ _ c z c' z' =>
    ((F.challengeEmbedding d hm c - F.challengeEmbedding d hm c')⁻¹) * (z - z')

/-- Exact special-HVZK simulator for `schnorrOptSigma`. -/
@[expose] noncomputable def schnorrOptSimulate (u : F.Carrier d) (c : BitString m) :
    PMF (Option (F.Carrier d) × ZMod (F.order d)) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).map fun z =>
    (some (z • F.generator d - F.challengeEmbedding d hm c • u), z)

/-- `schnorrOptSigma` rejects the malformed `none` commitment. -/
@[simp]
theorem schnorrOptSigma_verify_none (y : F.Carrier d) (c : BitString m) (z : ZMod (F.order d)) :
    (F.schnorrOptSigma d hm).verify y none c z = false :=
  rfl

/-- `schnorrOptSigma` is special-sound for discrete-log statements. -/
theorem schnorrOptSigma_specialSoundness :
    (F.schnorrOptSigma d hm).SpecialSoundness (fun α u => α • F.generator d = u)
      (F.schnorrOptExtract d hm) := by
  rintro u (_ | t) c z c' z' hne h₁ h₂
  · simp [SigmaProtocol.Accepts] at h₁
  · exact schnorr_specialSoundness u t c z c' z' hne h₁ h₂

/-- `schnorrOptSigma` is special-HVZK with simulator `schnorrOptSimulate`. -/
theorem schnorrOptSigma_specialHVZK :
    (F.schnorrOptSigma d hm).SpecialHVZK (fun α u => α • F.generator d = u)
      (F.schnorrOptSimulate d hm) where
  accepts u c tz htz := by
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
    exact schnorr_accepts_iff.mpr (sub_add_cancel _ _).symm
  transcript_eq x u hxu c := by
    simp only [SigmaProtocol.transcript, schnorrOptSigma, schnorrOptSimulate, schnorrBitSigma,
      schnorr, linear, PMF.map_comp, Function.comp_def]
    relabel_uniform ← (· + F.challengeEmbedding d hm c * x) with r
    simp [add_smul, mul_smul, hxu]

/-- `schnorrOptSigma` has unpredictable commitments with collision bound `(F.order d)⁻¹`. -/
theorem schnorrOptSigma_unpredictableCommitments :
    (F.schnorrOptSigma d hm).UnpredictableCommitments (fun α u => α • F.generator d = u)
      (F.order d : ℝ≥0)⁻¹ := by
  rintro x y hxy (_ | t)
  · simp [schnorrOptSigma, PMF.map_comp, PMF.map_apply]
  · rw [show ((F.schnorrOptSigma d hm).commit x y).map Prod.fst =
        (((F.schnorrBitSigma d hm).commit x y).map Prod.fst).map some from by
      simp only [schnorrOptSigma, PMF.map_comp]
      rfl, PMF.map_apply]
    simp only [Option.some.injEq, tsum_ite_eq']
    exact schnorr_unpredictableCommitments (F.generator_ne_zero d) x y hxy t

/-- `schnorrOptSigma.verify` on a decoded word equals canonical membership and word verification. -/
theorem schnorrOptSigma_verify_decode (u : F.Carrier d) (tW zW : List Bool) (c : BitString m) :
    (F.schnorrOptSigma d hm).verify u (F.decode d tW) c (ofBits zW : ZMod (F.order d)) =
      (F.isElem (d, tW) && F.encodeSchnorrVerify d (F.encode d u) tW (List.ofFn c) zW) := by
  cases hdec : F.decode d tW with
  | none => simp [DecodablePrimeOrderGroupFamily.isElem, hdec]
  | some t =>
    simp only [schnorrOptSigma, DecodablePrimeOrderGroupFamily.isElem,
      F.encode_eq_of_decode_eq_some hdec, F.decode_encode, Option.isSome_some, Bool.true_and]
    rw [Bool.eq_iff_iff, F.encodeSchnorrVerify_eq_true_iff, (F.encode_injective d).eq_iff]
    refine (schnorr_accepts_iff (ι := F.challengeEmbedding d hm)).trans ?_
    rw [eq_sub_iff_add_eq, eq_comm]
    rfl

end OptSigma

/-! ### Canonical NIZK point codec and native word-level games -/

/-- Canonical encoding of a `(statement, commitment)` NIZK hash point. -/
private def encodeNIZKPoint (d : F.Desc) (y t : F.Carrier d) : List Bool :=
  encProd encBits encBits (F.encode d y, F.encode d t)

/-- Decode a raw hash-query word into a canonical `(statement, commitment)` pair, returning `none`
unless the word is the canonical pair encoding of `(F.encode d y, F.encode d t)`. -/
@[expose] def decodeNIZKPoint (d : F.Desc) (word : List Bool) :
    Option (F.Carrier d × F.Carrier d) :=
  let yt := (Decoder.bits.pair Decoder.bits).decode word
  if encProd encBits encBits yt == word then
    match F.decode d yt.1, F.decode d yt.2 with
    | some y, some t => some (y, t)
    | _, _ => none
  else none

/-- Polynomial-time predicate recognizing canonical `(statement, commitment)` NIZK hash points. -/
private def isCanonNIZKPoint (d : F.Desc) (word : List Bool) : Bool :=
  let yt := (Decoder.bits.pair Decoder.bits).decode word
  (encProd encBits encBits yt == word) && F.isElem (d, yt.1) && F.isElem (d, yt.2)

private theorem decodeNIZKPoint_eq_some_iff (d : F.Desc) (word : List Bool) (y t : F.Carrier d) :
    F.decodeNIZKPoint d word = some (y, t) ↔ word = F.encodeNIZKPoint d y t := by
  constructor
  · intro h
    simp only [decodeNIZKPoint] at h
    split_ifs at h with hrt
    rcases hy : F.decode d ((Decoder.bits.pair Decoder.bits).decode word).1 with _ | y' <;>
      rcases ht : F.decode d ((Decoder.bits.pair Decoder.bits).decode word).2 with _ | t' <;>
      simp only [hy, ht, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    rcases h with ⟨rfl, rfl⟩
    rw [← beq_iff_eq.mp hrt, encodeNIZKPoint, ← F.encode_eq_of_decode_eq_some hy,
      ← F.encode_eq_of_decode_eq_some ht]
  · rintro rfl
    simp only [decodeNIZKPoint, encodeNIZKPoint, Decoder.decode_enc, beq_self_eq_true, ↓reduceIte,
      F.decode_encode]

private theorem isCanonNIZKPoint_eq_isSome (d : F.Desc) (word : List Bool) :
    F.isCanonNIZKPoint d word = (F.decodeNIZKPoint d word).isSome := by
  simp only [isCanonNIZKPoint, decodeNIZKPoint, DecodablePrimeOrderGroupFamily.isElem]
  split_ifs <;> cases F.decode d _ <;> cases F.decode d _ <;> simp_all

@[local fun_prop] private theorem computableInPolyTime_isCanonNIZKPoint :
    ComputableInPolyTime (fun p : F.Desc × List Bool => F.isCanonNIZKPoint p.1 p.2)
      (encProd F.encDesc encBits) encBool := by
  have _ := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have _ := F.computableInPolyTime_isElem
  have _ : ComputableInPolyTime (fun q : List Bool × List Bool => encProd encBits encBits q)
      (encProd encBits encBits) encBits :=
    (ComputableInPolyTime.id' (encIn := encProd encBits encBits)).of_enc_eq fun _ => rfl
  unfold isCanonNIZKPoint
  realize_ppt

/-- Word-level random-oracle hash handler on canonical `(y, t)` points (malformed words return `[]`
without modifying the cache). -/
@[expose] noncomputable def schnorrNIZKHashHandler (d : F.Desc) (m : ℕ) (word : List Bool) :
    StateT (List ((F.Carrier d × Option (F.Carrier d)) × BitString m)) PMF (List Bool) :=
  fun cache =>
    match F.decodeNIZKPoint d word with
    | some (y, t) =>
      (ROMSignature.oracle (BitString m) (y, some t) cache).map fun (c, cache') =>
        (List.ofFn c, cache')
    | none => PMF.pure ([], cache)

/-- Word-level witness-gated adaptive NIZK proving and hashing handler parameterized by the prover's
scalar nonce distribution `nonceLaw`. Channel `false` decodes a witness-statement pair `(x, y)`,
checks `x • F.generator d = y`, runs honest proving on the non-programmable random oracle (returning
`true :: encProd (t, z)` and logging `(y, some t)` on valid pairs, or `[]` otherwise); channel
`true` hashes canonical `(y, t)` pairs. Because the caller must supply a valid witness `x` on every
prove query, this handler is witness-gated rather than a witness-free simulator oracle; see
`schnorrNIZKSimHandler` for witness-free simulation-extractability. -/
@[expose] noncomputable def schnorrNIZKRealHandler (d : F.Desc) (m : ℕ)
    (nonceLaw : PMF (ZMod (F.order d))) :
    Bool × List Bool →
    StateT (List ((F.Carrier d × Option (F.Carrier d)) × BitString m) ×
      List (F.Carrier d × Option (F.Carrier d))) PMF (List Bool)
  | (false, word) => fun (cache, proved) =>
    let xy := (Decoder.bits.pair Decoder.bits).decode word
    match F.decode d xy.2 with
    | none => PMF.pure ([], (cache, proved))
    | some y =>
      let x : ZMod (F.order d) := ofBits xy.1
      if decide (x • F.generator d = y) then do
        let r ← nonceLaw
        let t := r • F.generator d
        let (c, cache') ← ROMSignature.oracle (BitString m) (y, some t) cache
        let z := r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x
        return (true :: encProd encBits encBits (F.encode d t, F.encScalar d z),
          (cache', (y, some t) :: proved))
      else
        PMF.pure ([], (cache, proved))
  | (true, word) => fun (cache, proved) =>
    (F.schnorrNIZKHashHandler d m word cache).map fun (reply, cache') =>
      (reply, (cache', proved))

/-- Final verification and freshness verdict for native adaptive Schnorr NIZK extraction games
(`decodeOuter = true` decodes an outer statement guarded by `yW == pk`; `decodeOuter = false`
verifies directly against `pk`). -/
@[expose] noncomputable def schnorrNativeNIZKPost (d : F.Desc) {m : ℕ} (decodeOuter : Bool)
    (pk : List Bool)
    (res : (List Bool × List Bool) ×
      (List ((F.Carrier d × Option (F.Carrier d)) × BitString m) ×
        List (F.Carrier d × Option (F.Carrier d)))) : Game :=
  let ((a, b), (cache, proved)) := res
  if decodeOuter then
    let (tW, zW) := (Decoder.bits.pair Decoder.bits).decode b
    match F.decode d a, F.decode d tW with
    | some y, some t =>
      (ROMSignature.oracle (BitString m) (y, some t) cache).bind fun (ch, _) =>
        PMF.pure ((a == pk) && F.encodeSchnorrVerify d a tW (List.ofFn ch) zW &&
          !proved.contains (y, some t))
    | _, _ => PMF.pure false
  else
    match F.decode d pk, F.decode d a with
    | some u, some t =>
      (ROMSignature.oracle (BitString m) (u, some t) cache).bind fun (ch, _) =>
        PMF.pure (F.encodeSchnorrVerify d pk a (List.ofFn ch) b && !proved.contains (u, some t))
    | _, _ => PMF.pure false

/-- Native witness-gated real-prove Schnorr Fiat–Shamir NIZK extraction game (free output statement
guarded by `yW == pk`) using `F.schnorrSigKeyGen n d` and `F.sampleExp n d` nonces. Prove queries
are witness-gated via `schnorrNIZKRealHandler` on a non-programmable RO (with `sk` discarded); see
`schnorrNativeNIZKSimExtGameOn` for witness-free adaptive simulation-extractability. -/
@[expose] noncomputable def schnorrNativeNIZKRealExtGameOn (n : ℕ) (d : F.Desc) (m : ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) : Game :=
  (ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun (pk, _) =>
    (ProbOracleComp.runWith
      (F.schnorrNIZKRealHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast))
      (prover pk) ([], [])).bind (F.schnorrNativeNIZKPost d true pk)

/-- Native witness-gated real-prove Schnorr Fiat–Shamir NIZK extraction game targeting `pk`,
using `F.schnorrSigKeyGen n d` and `F.sampleExp n d` nonces. Prove queries are witness-gated via
`schnorrNIZKRealHandler` on a non-programmable RO; see `schnorrNativeNIZKSimExtGame` for
witness-free adaptive simulation-extractability. -/
@[expose] noncomputable def schnorrNativeNIZKRealExtGame (n : ℕ) (d : F.Desc) (m : ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) : Game :=
  (ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun (pk, _) =>
    (ProbOracleComp.runWith
      (F.schnorrNIZKRealHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast))
      (prover pk) ([], [])).bind (F.schnorrNativeNIZKPost d false pk)

/-- Word-level witness-free adaptive NIZK simulator and hashing handler parameterized by response
distribution `respLaw`. Channel `false` takes a canonical statement `yW` alone, samples uniform `c`
and `z ← respLaw`, sets `t := z • g - c • y`, programs `(y, some t) ↦ c` at the head of `cache`,
and logs `(y, some t)` in `proved`; channel `true` hashes canonical `(y, t)` pairs. -/
@[expose] noncomputable def schnorrNIZKSimHandler (d : F.Desc) (m : ℕ)
    (respLaw : PMF (ZMod (F.order d))) :
    Bool × List Bool →
    StateT (List ((F.Carrier d × Option (F.Carrier d)) × BitString m) ×
      List (F.Carrier d × Option (F.Carrier d))) PMF (List Bool)
  | (false, word) => fun (cache, proved) =>
    match F.decode d word with
    | none => PMF.pure ([], (cache, proved))
    | some y => do
      let c ← PMF.uniformOfFintype (BitString m)
      let z ← respLaw
      let t := z • F.generator d - (ofBits (List.ofFn c) : ZMod (F.order d)) • y
      return (true :: encProd encBits encBits (F.encode d t, F.encScalar d z),
        (((y, some t), c) :: cache, (y, some t) :: proved))
  | (true, word) => fun (cache, proved) =>
    (F.schnorrNIZKHashHandler d m word cache).map fun (reply, cache') =>
      (reply, (cache', proved))

/-- Native witness-free adaptive simulation-extractability game for Schnorr Fiat–Shamir NIZK (free
output statement guarded by `yW == pk`) using `F.schnorrSigKeyGen n d`, `F.sampleExp n d`, and the
programmable-ROM simulator oracle `schnorrNIZKSimHandler`. -/
@[expose] noncomputable def schnorrNativeNIZKSimExtGameOn (n : ℕ) (d : F.Desc) (m : ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) : Game :=
  (ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun (pk, _) =>
    (ProbOracleComp.runWith
      (F.schnorrNIZKSimHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast))
      (prover pk) ([], [])).bind (F.schnorrNativeNIZKPost d true pk)

/-- Native witness-free adaptive simulation-extractability game for Schnorr Fiat–Shamir NIZK
targeting `pk` directly, using `F.schnorrSigKeyGen n d`, `F.sampleExp n d`, and the
programmable-ROM simulator oracle `schnorrNIZKSimHandler`. -/
@[expose] noncomputable def schnorrNativeNIZKSimExtGame (n : ℕ) (d : F.Desc) (m : ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) : Game :=
  (ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun (pk, _) =>
    (ProbOracleComp.runWith
      (F.schnorrNIZKSimHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast))
      (prover pk) ([], [])).bind (F.schnorrNativeNIZKPost d false pk)

/-! ### Typed explicit-coin prover views of guarded saved-coin replays -/

/-- Prove-query validity predicate parameterized by `checkWitness`: checks `x • F.generator d = y`
when `checkWitness = true` (witness-gated real-prove mode) and accepts unconditionally when
`checkWitness = false` (witness-free simulation-extractability mode). -/
@[expose] def schnorrNIZKValid (d : F.Desc) (checkWitness : Bool) :
    ZMod (F.order d) → F.Carrier d → Bool :=
  if checkWitness then fun x y => decide (x • F.generator d = y) else fun _ _ => true

/-- Route a raw `(Bool, List Bool)` call into `NIZKDistinguisherSpec` for adaptive provers:
when `checkWitness = true`, channel `false` decodes a pair `(xW, yW)`; when `checkWitness = false`,
channel `false` reads `word` directly as the statement `yW` with dummy witness `0`. Non-canonical
prove or hash queries return `[]` without making an oracle call. -/
@[expose] def schnorrNIZKSimRoute (d : F.Desc) (m : ℕ) (checkWitness : Bool) :
    Bool → List Bool →
      OracleComp (NIZKDistinguisherSpec (ZMod (F.order d)) (F.Carrier d) (Option (F.Carrier d))
        (BitString m) (ZMod (F.order d))) (List Bool)
  | false, word =>
    let xy := if checkWitness then (Decoder.bits.pair Decoder.bits).decode word else ([], word)
    match F.decode d xy.2 with
    | none => pure []
    | some y =>
      (fun r => match r with
        | none => []
        | some (some t, z) => true :: encProd encBits encBits (F.encode d t, F.encScalar d z)
        | some (none, _) => []) <$>
        OracleComp.query
          (spec := NIZKDistinguisherSpec (ZMod (F.order d)) (F.Carrier d)
            (Option (F.Carrier d)) (BitString m) (ZMod (F.order d)))
          (.inl ((ofBits xy.1 : ZMod (F.order d)), y))
  | true, word =>
    match F.decodeNIZKPoint d word with
    | some (y, t) => List.ofFn <$>
        OracleComp.query
          (spec := NIZKDistinguisherSpec (ZMod (F.order d)) (F.Carrier d)
            (Option (F.Carrier d)) (BitString m) (ZMod (F.order d)))
          (.inr (y, some t))
    | none => pure []

/-- Decode a native `(a, b)` output word pair into a typed `(y, (t?, z))` NIZK candidate. -/
@[expose] def decodeNIZKOutput (d : F.Desc) (decodeOuter : Bool) (u : F.Carrier d)
    (out : List Bool × List Bool) : F.Carrier d × (Option (F.Carrier d) × ZMod (F.order d)) :=
  if decodeOuter then
    let tz := (Decoder.bits.pair Decoder.bits).decode out.2
    match F.decode d out.1 with
    | some y => (y, (F.decode d tz.1, (ofBits tz.2 : ZMod (F.order d))))
    | none => (u, (none, 0))
  else
    (u, (F.decode d out.1, (ofBits out.2 : ZMod (F.order d))))

/-- Typed explicit-coin adaptive prover view (free or fixed target via `decodeOuter`,
witness-gated or witness-free prove channel via `checkWitness`) of a guarded saved-coin replay
machine on challenge statement `u`. -/
@[expose] noncomputable def schnorrNIZKSimProver {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (m : ℕ) (decodeOuter checkWitness : Bool) (u : F.Carrier d) :
    NIZKSimProver (ZMod (F.order d)) (F.Carrier d) (Option (F.Carrier d)) (BitString m)
      (ZMod (F.order d)) where
  Coins := List Bool
  coins := BitString.uniformList (savedCoinBudget c e keyC keyD n)
  prove coins :=
    F.decodeNIZKOutput d decodeOuter u <$>
      savedWordReplay machine (F.schnorrNIZKSimRoute d m checkWitness) c e keyC keyD
        (n, F.encode d u, coins)

/-- `schnorrNIZKSimProver` makes at most `savedCoinBudget` prove and hash queries. -/
theorem callBounded_schnorrNIZKSimProver {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (m : ℕ) (decodeOuter checkWitness : Bool) (u : F.Carrier d) :
    (F.schnorrNIZKSimProver machine c e keyC keyD n d m decodeOuter checkWitness u).CallBounded
      (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n) := by
  intro coins
  have htotal := (isCostBounded_map_iff (F.decodeNIZKOutput d decodeOuter u) _ _).mpr <|
    isQueryBounded_savedWordReplay machine (F.schnorrNIZKSimRoute d m checkWitness) (by
      rintro (_ | _) word <;> dsimp only [schnorrNIZKSimRoute] <;>
        first
        | cases F.decode d _ <;>
            [exact .pure _ _; exact (isCostBounded_map_iff _ _ _).mpr (.query _)]
        | cases F.decodeNIZKPoint d word <;>
            [exact .pure _ _; exact (isCostBounded_map_iff _ _ _).mpr (.query _)])
      c e keyC keyD n (F.encode d u) coins
  exact ⟨htotal.of_le fun q => by cases q <;> simp, htotal.of_le fun q => by cases q <;> simp⟩

/-! ### Unified native forking pass structures and step -/

/-- A presampled statement-independent Schnorr simulator coin pair `(challenge, exponent)`. -/
structure NIZKSimCoin where
  /-- Binary challenge word. -/
  challenge : List Bool
  /-- Natural-number response exponent. -/
  exponent : ℕ

/-- Encoding of `NIZKSimCoin`: challenge bits followed by binary exponent. -/
enc_structure encNIZKSimCoin : NIZKSimCoin where
  challenge : encBits, exponent : encNat

/-- Per-call record of whether a call slot made a valid prove query and on which statement word. -/
structure NIZKQuerySlot where
  /-- `true` iff this call slot made a valid prove query. -/
  isProve : Bool
  /-- Encoded statement word queried (empty when `isProve = false`). -/
  stmt : List Bool

/-- Encoding of `NIZKQuerySlot`: prove flag followed by statement bits. -/
enc_structure encNIZKQuerySlot : NIZKQuerySlot where
  isProve : encBool, stmt : encBits

/-- State of one native Schnorr NIZK forking pass. -/
private structure NIZKForkState where
  /-- Oracle table mapping canonical `(y, t)` points to challenges and query tags. -/
  table : List SchnorrForkEntry
  /-- Canonical `(y, t)` points programmed by valid prove queries. -/
  log : List (List Bool)
  /-- Per-call prove-statement log in reverse call order. -/
  queried : List NIZKQuerySlot
  /-- Number of own canonical hash queries so far. -/
  count : ℕ
  /-- Number of canonical typed calls handled so far. -/
  used : ℕ

/-- Encoding of `NIZKForkState`, with both counters in unary. -/
private enc_structure encNIZKForkState : NIZKForkState where
  table : (encList encSchnorrForkEntry), log : (encList encBits),
  queried : (encList encNIZKQuerySlot), count : encUnary, used : encUnary

/-- Presampled banks for one native adaptive Schnorr NIZK forking pass. -/
structure NIZKForkBanks where
  /-- Primary presampled simulator coins (used in pass 1 and on matching statements in pass 2). -/
  coins₁ : List NIZKSimCoin
  /-- Secondary presampled simulator coins (used on fresh statements in pass 2). -/
  coins₂ : List NIZKSimCoin
  /-- Pass-1 per-call prove-statement log (empty in pass 1 and for statement-independent banks). -/
  prevQueries : List NIZKQuerySlot
  /-- Presampled hash challenge answers. -/
  answers : List (List Bool)

/-- Encoding of `NIZKForkBanks`. -/
enc_structure encNIZKForkBanks : NIZKForkBanks where
  coins₁ : (encList encNIZKSimCoin), coins₂ : (encList encNIZKSimCoin),
  prevQueries : (encList encNIZKQuerySlot), answers : (encList encBits)

/-- Input of one native Schnorr NIZK forking pass. -/
structure NIZKForkPassInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded target public key. -/
  publicKey : List Bool
  /-- Guarded prover coin tape. -/
  tape : List Bool
  /-- Presampled simulator coins and hash answers. -/
  banks : NIZKForkBanks

/-- Encoding of `NIZKForkPassInput`. -/
enc_structure encNIZKForkPassInput (F : DecodablePrimeOrderGroupFamily) : NIZKForkPassInput F where
  secParam : encUnary, desc : F.encDesc, publicKey : encBits, tape : encBits,
  banks : encNIZKForkBanks

/-- Output of one native Schnorr NIZK forking pass. -/
structure NIZKForkResult where
  /-- Fork index code (`0` for no fork, `j + 1` for query index `j`). -/
  index : ℕ
  /-- Challenge word at the output proof's point. -/
  challenge : List Bool
  /-- Response word of the output proof. -/
  response : List Bool
  /-- Per-call prove-statement log in chronological call order. -/
  queried : List NIZKQuerySlot

/-- Encoding of `NIZKForkResult`. -/
enc_structure encNIZKForkResult : NIZKForkResult where
  index : encUnary, challenge : encBits, response : encBits, queried : (encList encNIZKQuerySlot)

/-- Deterministic word-level Schnorr simulator commitment `z • g - c • y` from `coin`. -/
@[expose] def schnorrNIZKSimCommit (d : F.Desc) (yW : List Bool) (coin : NIZKSimCoin) :
    List Bool :=
  F.schnorrRecoverCommitBits (d, yW, coin.challenge, coin.exponent.bits)

theorem schnorrNIZKSimCommit_encode (d : F.Desc) (y : F.Carrier d) (coin : NIZKSimCoin) :
    F.schnorrNIZKSimCommit d (F.encode d y) coin =
      F.encode d ((coin.exponent : ZMod (F.order d)) • F.generator d -
        (ofBits coin.challenge : ZMod (F.order d)) • y) := by
  simp only [schnorrNIZKSimCommit, F.schnorrRecoverCommitBits_encode, ofBits_bits]

/-- Select the presampled simulator coin for call slot `used` on statement word `yW`: reuse
`banks.coins₁` if pass 1 made a prove query on `yW` at slot `used`, else take `banks.coins₂`. -/
@[expose] def nizkSelectCoin (banks : NIZKForkBanks) (used : ℕ) (yW : List Bool) : NIZKSimCoin :=
  let prev := banks.prevQueries.getD used ⟨false, []⟩
  if prev.isProve && (prev.stmt == yW) then
    banks.coins₁.getD used ⟨[], 0⟩
  else
    banks.coins₂.getD used ⟨[], 0⟩

/-- One step of the unified native Schnorr NIZK forking pass. Non-canonical hash or prove queries
return `[]` without modifying `state`. When `checkWitness = true`, prove queries encode `(x, y)`
and are gated on `x • g = y`; when `checkWitness = false`, prove queries carry a canonical statement
word `y` alone with no witness check. -/
private def schnorrNIZKForkStep (d : F.Desc) (checkWitness : Bool) (banks : NIZKForkBanks)
    (request : Bool × List Bool) (state : NIZKForkState) : List Bool × NIZKForkState :=
  if request.1 then
    if F.isCanonNIZKPoint d request.2 then
      (state.table.find? fun entry => entry.point == request.2).elim
        ((banks.answers[state.count]?).elim
          ([], ⟨state.table, state.log, ⟨false, []⟩ :: state.queried, state.count,
            state.used + 1⟩)
          fun ch =>
            (ch, ⟨⟨request.2, ch, state.count + 1⟩ :: state.table, state.log,
              ⟨false, []⟩ :: state.queried, state.count + 1, state.used + 1⟩))
        fun entry =>
          (entry.challenge, ⟨state.table, state.log, ⟨false, []⟩ :: state.queried, state.count,
            state.used + 1⟩)
    else ([], state)
  else
    let xy := if checkWitness then (Decoder.bits.pair Decoder.bits).decode request.2
      else ([], request.2)
    if F.isElem (d, xy.2) then
      if (!checkWitness) || (F.smul (d, ofBits xy.1, F.encode d (F.generator d)) == xy.2) then
        let coin := nizkSelectCoin banks state.used xy.2
        let tW := F.schnorrNIZKSimCommit d xy.2 coin
        let zW := (coin.exponent % F.order d).bits
        let pt := encProd encBits encBits (xy.2, tW)
        (true :: encProd encBits encBits (tW, zW),
          ⟨⟨pt, coin.challenge, 0⟩ :: state.table, pt :: state.log,
            ⟨true, xy.2⟩ :: state.queried, state.count, state.used + 1⟩)
      else
        ([], ⟨state.table, state.log, ⟨false, []⟩ :: state.queried, state.count, state.used + 1⟩)
    else ([], state)

/-- `schnorrNIZKForkStep` is computable in polynomial time. -/
private theorem computableInPolyTime_schnorrNIZKForkStep (checkWitness : Bool) :
    ComputableInPolyTime
      (fun (inp, req, st) => F.schnorrNIZKForkStep inp.desc checkWitness inp.banks req st)
      (encProd (encNIZKForkPassInput F) (encProd (encProd encBool encBits) encNIZKForkState))
      (encProd encBits encNIZKForkState) := by
  have _ := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have _ := ComputableInPolyTime.bitsToNat
  have _ := F.computableInPolyTime_isElem
  have _ := F.computableInPolyTime_schnorrRecoverCommitBits
  have _ : ComputableInPolyTime (fun p : List (List Bool) × ℕ => p.1[p.2]?)
      (encProd (encList encBits) encUnary) (encOption encBits) :=
    ComputableInPolyTime.getElem? (by fun_prop) (by fun_prop)
  have _ := F.toPrimeOrderGroupFamily.computableInPolyTime_mod_order_bits
    (encIn := encProd F.encDesc encNat) (d := Prod.fst) (k := Prod.snd) (by fun_prop) (by fun_prop)
  unfold schnorrNIZKForkStep schnorrNIZKSimCommit nizkSelectCoin
  cases checkWitness <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or, ↓reduceIte,
      Bool.false_eq_true] <;>
    realize_ppt

/-- Run the guarded saved-coin replay against `schnorrNIZKForkStep` from the empty state. -/
private noncomputable def schnorrNIZKForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (checkWitness : Bool) (input : NIZKForkPassInput F) :
    ProbComp ((List Bool × List Bool) × NIZKForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (fun request state =>
        pure (F.schnorrNIZKForkStep input.desc checkWitness input.banks request state)))
    (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c e keyC keyD
      (input.secParam, input.publicKey, input.tape))).run ⟨[], [], [], 0, 0⟩

/-- Every table challenge length is bounded by `(encNIZKForkBanks banks).length`. -/
private def NIZKForkInvariant (banks : NIZKForkBanks) (state : NIZKForkState) : Prop :=
  ∀ entry ∈ state.table, entry.challenge.length ≤ (encNIZKForkBanks banks).length

private theorem nizkForkInvariant_step (d : F.Desc) (checkWitness : Bool) (banks : NIZKForkBanks)
    (request : Bool × List Bool) (state : NIZKForkState) (h : NIZKForkInvariant banks state)
    {cE dE : ℕ} (henc : ∀ d' u, (F.encode d' u).length ≤ cE * ((F.encDesc d').length + 1) ^ dE) :
    NIZKForkInvariant banks (F.schnorrNIZKForkStep d checkWitness banks request state).2 ∧
      (F.schnorrNIZKForkStep d checkWitness banks request state).1.length ≤
        4 * ((encNIZKForkBanks banks).length + cE * ((F.encDesc d).length + 1) ^ dE +
          request.2.length + 1) ∧
      (encNIZKForkState (F.schnorrNIZKForkStep d checkWitness banks request state).2).length ≤
        (encNIZKForkState state).length +
          40 * ((encNIZKForkBanks banks).length + cE * ((F.encDesc d).length + 1) ^ dE +
            request.2.length + 1) := by
  rcases request with ⟨_ | _, word⟩
  · simp only [schnorrNIZKForkStep, Bool.false_eq_true, ite_false]
    set xy := if checkWitness then (Decoder.bits.pair Decoder.bits).decode word else ([], word)
    split_ifs with helem hgate
    · have hy : xy.2.length ≤ word.length := by
        cases checkWitness <;> [exact le_rfl; exact length_dropDelimited_le word]
      obtain ⟨y, _, hyEnc⟩ := F.exists_decode_eq_some_of_isElem helem
      set coin := nizkSelectCoin banks state.used xy.2
      have hcoinEnc : (encNIZKSimCoin coin).length ≤ (encNIZKForkBanks banks).length := by
        have hget (cs : List NIZKSimCoin) :
            (encNIZKSimCoin (cs.getD state.used ⟨[], 0⟩)).length ≤
              (encList encNIZKSimCoin cs).length + 2 := by
          rw [List.getD_eq_getElem?_getD]
          cases hcs : cs[state.used]? <;>
            [simp [encNIZKSimCoin_apply];
             simpa using (length_le_encList_of_mem encNIZKSimCoin
               (List.mem_of_getElem? hcs)).trans (Nat.le_add_right _ 2)]
        dsimp only [coin, nizkSelectCoin]
        split_ifs <;> exact (hget _).trans (by enc_len [encNIZKForkBanks_apply])
      have hmod : (coin.exponent % F.order d).bits.length ≤ (encNat coin.exponent).length := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (Nat.mod_le _ _)
      have htLen := hyEnc ▸ F.schnorrNIZKSimCommit_encode d y coin ▸ henc d _
      exact ⟨fun e he => (List.mem_cons.mp he).elim
          (· ▸ by enc_len [encNIZKSimCoin_apply] at hcoinEnc ⊢) (h e),
        by enc_len [encNIZKSimCoin_apply] at hcoinEnc hmod htLen hy ⊢,
        by enc_len [encNIZKForkState_apply, encSchnorrForkEntry_apply, encNIZKQuerySlot_apply,
          encNIZKSimCoin_apply] at hcoinEnc hmod htLen hy ⊢⟩
    · exact ⟨h, by simp, by enc_len [encNIZKForkState_apply, encNIZKQuerySlot_apply]⟩
    · exact ⟨h, by simp, by simp⟩
  · simp only [schnorrNIZKForkStep, ite_true]
    split_ifs
    · cases hfind : state.table.find? (fun entry => entry.point == word) <;>
        simp only [Option.elim_none, Option.elim_some]
      · cases hget : banks.answers[state.count]? <;>
          simp only [Option.elim_none, Option.elim_some]
        · exact ⟨h, by simp, by enc_len [encNIZKForkState_apply, encNIZKQuerySlot_apply]⟩
        · rename_i ch
          have hch : ch.length ≤ (encList encBits banks.answers).length := by
            simpa only [encBits_apply] using
              length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
          have hlen := length_le_length_encList encBits banks.answers
          have := (List.getElem?_eq_some_iff.mp hget).1
          have hbk : (encList encBits banks.answers).length ≤ (encNIZKForkBanks banks).length := by
            enc_len [encNIZKForkBanks_apply]
          exact ⟨fun e he => (List.mem_cons.mp he).elim (· ▸ hch.trans hbk) (h e), by omega,
            by enc_len [encNIZKForkState_apply, encSchnorrForkEntry_apply,
              encNIZKQuerySlot_apply] at hch hbk hlen ⊢⟩
      · have := h _ (List.mem_of_find?_eq_some hfind)
        exact ⟨h, by omega, by enc_len [encNIZKForkState_apply, encNIZKQuerySlot_apply]⟩
    · exact ⟨h, by simp, by simp⟩

/-- The unified native NIZK forking run is uniform strict PPT in its full input. -/
private theorem isPPTOn_schnorrNIZKForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (checkWitness : Bool) :
    IsPPTOn (encNIZKForkPassInput F) (encProd (encProd encBits encBits) encNIZKForkState)
      (F.schnorrNIZKForkRun machine c e keyC keyD checkWitness) := by
  obtain ⟨cE, dE, henc⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  refine (isOraclePPTOn_savedWordReplay machine c e keyC keyD).run_interpret_preprocess
    (input := encNIZKForkPassInput F) (operationEncoding := encBool)
    (stateEncoding := encNIZKForkState) (initial := fun _ => ⟨[], [], [], 0, 0⟩)
    (prepare := fun c : NIZKForkPassInput F => (c.secParam, c.publicKey, c.tape))
    (resources := fun c w => 40 * ((encNIZKForkPassInput F c).length +
      cE * ((F.encDesc c.desc).length + 1) ^ dE + w.length + 1))
    (by fun_prop) (F.computableInPolyTime_schnorrNIZKForkStep checkWitness).isPPTOn
    (ComputableInPolyTime.const _) (fun c st => NIZKForkInvariant c.banks st)
    (fun _ _ => by simp) (by fun_prop) fun x request state hstate result hresult => ?_
  obtain rfl : result = F.schnorrNIZKForkStep x.desc checkWitness x.banks request state := by
    simpa [ProbComp.eval_pure] using hresult
  obtain ⟨hinv, hreply, hgrowth⟩ :=
    nizkForkInvariant_step F x.desc checkWitness x.banks request state hstate henc
  have : (encNIZKForkBanks x.banks).length ≤ (encNIZKForkPassInput F x).length := by
    enc_len [encNIZKForkPassInput_apply]
  exact ⟨hinv, by omega, by omega⟩

/-! ### Final check and complete native pass -/

/-- Final check of one native Schnorr NIZK forking pass: extracts `(yW, tW, zW)` (either from the
outer pair `(yW, enc(tW, zW))` when `decodeOuter = true` or directly `(pk, (tW, zW))`), looks up
`(yW, tW)` in the oracle table, checks `yW == pk`, `F.isElem (d, tW)`, `encodeSchnorrVerify`, and
freshness against `state.log`, and returns the fork index code, challenge, response, and
chronological prove-query log. -/
private def schnorrNIZKForkFinish (d : F.Desc) (decodeOuter : Bool) (pk : List Bool)
    (answers : List (List Bool)) (out : (List Bool × List Bool) × NIZKForkState) :
    NIZKForkResult :=
  let ((a, b), state) := out
  let yW := if decodeOuter then a else pk
  let tz := if decodeOuter then (Decoder.bits.pair Decoder.bits).decode b else (a, b)
  let pt := encProd encBits encBits (yW, tz.1)
  let (ch, tag, cnt) :=
    (state.table.find? fun entry => entry.point == pt).elim
      (answers.getD state.count [], state.count + 1, state.count + 1)
      fun entry => (entry.challenge, entry.tag, state.count)
  let won := (yW == pk) && F.isElem (d, tz.1) &&
    F.encodeSchnorrVerify d yW tz.1 ch tz.2 && !state.log.contains pt
  let idx := if won && 0 < tag && tag ≤ answers.length && tag ≤ cnt then tag else 0
  ⟨idx, ch, tz.2, state.queried.reverse⟩

/-- `schnorrNIZKForkFinish` is computable in polynomial time. -/
private theorem computableInPolyTime_schnorrNIZKForkFinish (decodeOuter : Bool) :
    ComputableInPolyTime
      (fun (inp, out) =>
        F.schnorrNIZKForkFinish inp.desc decodeOuter inp.publicKey inp.banks.answers out)
      (encProd (encNIZKForkPassInput F) (encProd (encProd encBits encBits) encNIZKForkState))
      encNIZKForkResult := by
  have _ := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have _ := F.computableInPolyTime_isElem
  have _ := F.computableInPolyTime_encodeSchnorrVerify
  unfold schnorrNIZKForkFinish
  cases decodeOuter <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> realize_ppt

/-- Complete unified native Schnorr NIZK forking pass (`decodeOuter` selects free-vs-fixed output
statement; `checkWitness` selects witness-gated real-prove vs witness-free simulation-extractability
prove-channel routing). -/
noncomputable def schnorrNIZKForkPass {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (decodeOuter checkWitness : Bool) (input : NIZKForkPassInput F) : ProbComp NIZKForkResult :=
  F.schnorrNIZKForkFinish input.desc decodeOuter input.publicKey input.banks.answers <$>
    F.schnorrNIZKForkRun machine c e keyC keyD checkWitness input

/-- `schnorrNIZKForkPass` is uniform strict PPT in its full input. -/
theorem isPPTOn_schnorrNIZKForkPass {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (decodeOuter checkWitness : Bool) :
    IsPPTOn (encNIZKForkPassInput F) encNIZKForkResult
      (F.schnorrNIZKForkPass machine c e keyC keyD decodeOuter checkWitness) :=
  (F.isPPTOn_schnorrNIZKForkRun machine c e keyC keyD checkWitness).map_with
    (F.computableInPolyTime_schnorrNIZKForkFinish decodeOuter)

/-! ### Exact agreement between native pass and typed `forkingAlgorithm` -/

private abbrev NIZKTypedState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (S : Type) :=
  ForkingReduction.State (F.Carrier d × Option (F.Carrier d)) (BitString m)
    (F.Carrier d × Option (F.Carrier d)) S

private def encodeNIZKPointOpt (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    F.Carrier d × Option (F.Carrier d) → List Bool
  | (y, some t) => F.encodeNIZKPoint d y t
  | (_, none) => []

private def nizkNativeEntry (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : ℕ} :
    (F.Carrier d × Option (F.Carrier d)) × BitString m × Option ℕ → SchnorrForkEntry
  | (pt, ch, pos) => ⟨encodeNIZKPointOpt F d pt, List.ofFn ch, pos.elim 0 (· + 1)⟩

/-- Table entries and log entries only ever record `some t` commitments. -/
private def TypedStateCanon (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : ℕ} {S : Type}
    (st : NIZKTypedState F d m S) : Prop :=
  (∀ pt v, (pt, v) ∈ st.table → pt.2.isSome = true) ∧ (∀ l ∈ st.log, l.2.isSome = true)

private def nizkNativeState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : ℕ} {S : Type}
    (st : NIZKTypedState F d m S) (queried : List NIZKQuerySlot) (used : ℕ) : NIZKForkState :=
  ⟨st.table.map (nizkNativeEntry F d), st.log.map (encodeNIZKPointOpt F d), queried, st.count, used⟩

@[local simp]
private theorem encodeNIZKPointOpt_some (d : F.Desc) (y t : F.Carrier d) :
    encodeNIZKPointOpt F d (y, some t) = F.encodeNIZKPoint d y t :=
  rfl

private theorem encodeNIZKPointOpt_eq_iff (d : F.Desc) (y₁ y₂ t₁ t₂ : F.Carrier d) :
    encodeNIZKPointOpt F d (y₁, some t₁) = encodeNIZKPointOpt F d (y₂, some t₂) ↔
      y₁ = y₂ ∧ t₁ = t₂ := by
  simp only [encodeNIZKPointOpt, encodeNIZKPoint, (encProd encBits encBits).injective.eq_iff,
    Prod.mk.injEq, (F.encode_injective d).eq_iff]

private theorem find?_nizkNativeTable (d : F.Desc) {m : ℕ}
    (table : List ((F.Carrier d × Option (F.Carrier d)) × BitString m × Option ℕ))
    (hcanon : ∀ pt v, (pt, v) ∈ table → pt.2.isSome = true) (y t : F.Carrier d) :
    (table.map (nizkNativeEntry F d)).find? (fun e => e.point == F.encodeNIZKPoint d y t) =
      (@List.lookup _ _ instBEqOfDecidableEq (y, some t) table).map
        (fun v => nizkNativeEntry F d ((y, some t), v)) := by
  induction table with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨y', _ | t'⟩, ch, pos⟩
    · exact absurd (hcanon _ _ List.mem_cons_self) (by simp)
    · by_cases h : y = y' ∧ t = t'
      · rcases h with ⟨rfl, rfl⟩
        simp [nizkNativeEntry]
      · have hne : F.encodeNIZKPoint d y' t' ≠ F.encodeNIZKPoint d y t := fun he =>
          let ⟨hy, ht⟩ := (encodeNIZKPointOpt_eq_iff F d y' y t' t).mp he
          h ⟨hy.symm, ht.symm⟩
        simp [List.lookup, nizkNativeEntry, beq_false_of_ne hne,
          show @BEq.beq _ instBEqOfDecidableEq (y, some t) (y', some t') = false from
            decide_eq_false (by simp [h]),
          ih fun pt v hm => hcanon pt v (.tail _ hm)]

private theorem contains_nizkNativeLog (d : F.Desc)
    (log : List (F.Carrier d × Option (F.Carrier d)))
    (hcanon : ∀ l ∈ log, l.2.isSome = true) (y t : F.Carrier d) :
    (log.map (encodeNIZKPointOpt F d)).contains (F.encodeNIZKPoint d y t) =
      @List.contains _ instBEqOfDecidableEq log (y, some t) := by
  refine Bool.eq_iff_iff.mpr <| by
    simp only [List.contains_iff_mem, List.mem_map]
    refine ⟨?_, fun hm => ⟨(y, some t), hm, rfl⟩⟩
    rintro ⟨⟨y', _ | t'⟩, hm, heq⟩
    · exact absurd (hcanon _ hm) (by simp)
    · rcases (encodeNIZKPointOpt_eq_iff F d y' y t' t).mp heq with ⟨rfl, rfl⟩
      exact hm

/-- Slot-wise native-vs-typed simulator coin agreement at index `i`. -/
@[expose] def NIZKBanksMatch {m : ℕ} (d : F.Desc) {S : Type}
    (simEval : S → F.Carrier d → Option (F.Carrier d) × BitString m × ZMod (F.order d))
    (banks : NIZKForkBanks) (trs : List S) (fallback : S) (B : ℕ) : Prop :=
  ∀ i < B, ∀ y : F.Carrier d,
    let coin := nizkSelectCoin banks i (F.encode d y)
    let (optT, ch, z) := simEval (trs.getD i fallback) y
    ∃ t : F.Carrier d, optT = some t ∧
      F.schnorrNIZKSimCommit d (F.encode d y) coin = F.encode d t ∧
      coin.challenge = List.ofFn ch ∧
      (coin.exponent % F.order d).bits = F.encScalar d z

/-- Encode an optional queried statement `Option (F.Carrier d)` as a `NIZKQuerySlot`. -/
@[expose] def encodeQuerySlot (d : F.Desc) : Option (F.Carrier d) → NIZKQuerySlot
  | none => ⟨false, []⟩
  | some y => ⟨true, F.encode d y⟩

/-- `encodeQuerySlot` maps `none` to the empty non-prove slot. -/
@[simp]
theorem encodeQuerySlot_none (d : F.Desc) : F.encodeQuerySlot d none = ⟨false, []⟩ :=
  rfl

/-- `encodeQuerySlot` maps `some y` to a prove slot carrying `F.encode d y`. -/
@[simp]
theorem encodeQuerySlot_some (d : F.Desc) (y : F.Carrier d) :
    F.encodeQuerySlot d (some y) = ⟨true, F.encode d y⟩ :=
  rfl

/-- Typed raw step handler for adaptive NIZK simulation. -/
@[expose] noncomputable def nizkTypedSimRawStep (d : F.Desc) {m : ℕ} {S : Type}
    (checkWitness : Bool)
    (sig : ForkingReduction.Signer (ZMod (F.order d) × F.Carrier d)
      (Option (Option (F.Carrier d) × ZMod (F.order d)))
      (F.Carrier d × Option (F.Carrier d)) (BitString m)
      (F.Carrier d × Option (F.Carrier d)) S)
    (request : Bool × List Bool) :
    StateT (ForkingReduction.State (F.Carrier d × Option (F.Carrier d)) (BitString m)
      (F.Carrier d × Option (F.Carrier d)) S)
      (OracleComp (NIZKHashSpec (F.Carrier d) (Option (F.Carrier d)) (BitString m))) (List Bool) :=
  OracleComp.interpret (ForkingReduction.handler sig)
    (F.schnorrNIZKSimRoute d m checkWitness request.1 request.2)

/-- Per-call prove-statement slot recorded by `nizkTypedRunLog` on raw query `q`. -/
@[expose] def nizkQuerySlotOf (d : F.Desc) (checkWitness : Bool) (q : Bool × List Bool) :
    List (Option (F.Carrier d)) :=
  if q.1 then
    if (F.decodeNIZKPoint d q.2).isSome then [none] else []
  else
    let xy := if checkWitness then (Decoder.bits.pair Decoder.bits).decode q.2 else ([], q.2)
    match F.decode d xy.2 with
    | none => []
    | some y =>
      if F.schnorrNIZKValid d checkWitness (ofBits xy.1) y then [some y] else [none]

/-- Chronological per-call prove-statement log `List (Option (F.Carrier d))` recorded by running
`prog` under `nizkTypedSimRawStep` on `answers`. -/
@[expose] noncomputable def nizkTypedRunLog (d : F.Desc) {m : ℕ} {S α : Type}
    (checkWitness : Bool)
    (sig : ForkingReduction.Signer (ZMod (F.order d) × F.Carrier d)
      (Option (Option (F.Carrier d) × ZMod (F.order d)))
      (F.Carrier d × Option (F.Carrier d)) (BitString m)
      (F.Carrier d × Option (F.Carrier d)) S)
    (default : BitString m) (answers : List (BitString m))
    (prog : OracleComp RawWordSpec α)
    (st : ForkingReduction.State (F.Carrier d × Option (F.Carrier d)) (BitString m)
      (F.Carrier d × Option (F.Carrier d)) S) :
    List (Option (F.Carrier d)) :=
  match prog with
  | .pure _ => []
  | .liftBind q cont =>
    let ((reply, st'), _) := OracleComp.runWithAnswers default
      ((F.nizkTypedSimRawStep d checkWitness sig q).run st) (answers.drop st.count)
    F.nizkQuerySlotOf d checkWitness q ++
      nizkTypedRunLog d checkWitness sig default answers (cont reply) st'

/-- Format a simulated `(commitment?, challenge, response)` tuple as a raw prove-channel reply
word (`true :: encProd (encode t, encScalar z)` on `some t`, or `[]` on `none`). -/
@[expose] def nizkProveOut (d : F.Desc) {m : ℕ} :
    Option (F.Carrier d) × BitString m × ZMod (F.order d) → List Bool
  | (some t, _, z) => true :: encProd encBits encBits (F.encode d t, F.encScalar d z)
  | (none, _, _) => []

/-- Single-step characterization of `nizkTypedSimRawStep` for a `FiatShamirNIZK.signer` driven by
`simEval`: independently of `samples`, a raw query is either malformed (`nizkQuerySlotOf = []`,
state untouched), a canonical hash or invalid prove query (`nizkQuerySlotOf = [none]`, advancing
`samples` to `samples.tail` without reading its head), or a valid prove query on `y`
(`nizkQuerySlotOf = [some y]`, reading `simEval (samples.headD fallback) y` and programming `table`
and `log`). -/
theorem runWithAnswers_nizkTypedSimRawStep_cases (d : F.Desc) {m : ℕ} {S : Type}
    (checkWitness : Bool)
    (simEval : S → F.Carrier d → Option (F.Carrier d) × BitString m × ZMod (F.order d))
    (fallback : S) (answers : List (BitString m)) (default : BitString m)
    (table : List ((F.Carrier d × Option (F.Carrier d)) × BitString m × Option ℕ))
    (log : List (F.Carrier d × Option (F.Carrier d))) (count : ℕ) (q : Bool × List Bool) :
    let sig := FiatShamirNIZK.signer (F.schnorrNIZKValid d checkWitness) fallback
      fun r _ y _ => simEval r y
    (F.nizkQuerySlotOf d checkWitness q = [] ∧
      ∀ samples : List S, OracleComp.runWithAnswers default
        ((F.nizkTypedSimRawStep d checkWitness sig q).run ⟨table, log, count, samples⟩)
        (answers.drop count) =
        (([], ⟨table, log, count, samples⟩), [])) ∨
    (F.nizkQuerySlotOf d checkWitness q = [none] ∧
      ((∃ word y t, q = (true, word) ∧ F.decodeNIZKPoint d word = some (y, t) ∧
          match @List.lookup _ _ instBEqOfDecidableEq (y, some t) table with
          | some (ch, _) =>
            ∀ samples : List S, OracleComp.runWithAnswers default
              ((F.nizkTypedSimRawStep d checkWitness sig q).run ⟨table, log, count, samples⟩)
              (answers.drop count) =
              ((List.ofFn ch, ⟨table, log, count, samples.tail⟩), [])
          | none =>
            let c := (answers.drop count).headD default
            ∀ samples : List S, OracleComp.runWithAnswers default
              ((F.nizkTypedSimRawStep d checkWitness sig q).run ⟨table, log, count, samples⟩)
              (answers.drop count) =
              ((List.ofFn c, ⟨((y, some t), c, some count) :: table, log,
                count + 1, samples.tail⟩), [(y, some t)])) ∨
        (∃ word y, q = (false, word) ∧
          let xy := if checkWitness then (Decoder.bits.pair Decoder.bits).decode word
            else ([], word)
          F.decode d xy.2 = some y ∧
          F.schnorrNIZKValid d checkWitness (ofBits xy.1) y = false ∧
          ∀ samples : List S, OracleComp.runWithAnswers default
            ((F.nizkTypedSimRawStep d checkWitness sig q).run ⟨table, log, count, samples⟩)
            (answers.drop count) =
            (([], ⟨table, log, count, samples.tail⟩), [])))) ∨
    (∃ word y, q = (false, word) ∧
      let xy := if checkWitness then (Decoder.bits.pair Decoder.bits).decode word else ([], word)
      F.decode d xy.2 = some y ∧
      F.schnorrNIZKValid d checkWitness (ofBits xy.1) y = true ∧
      F.nizkQuerySlotOf d checkWitness q = [some y] ∧
      ∀ samples : List S,
        let (t?, c, z) := simEval (samples.headD fallback) y
        OracleComp.runWithAnswers default
          ((F.nizkTypedSimRawStep d checkWitness sig q).run ⟨table, log, count, samples⟩)
          (answers.drop count) =
          ((F.nizkProveOut d (t?, c, z),
            ⟨((y, t?), c, none) :: table, (y, t?) :: log, count, samples.tail⟩), [])) := by
  rcases q with ⟨_ | _, word⟩
  · set xy := if checkWitness then (Decoder.bits.pair Decoder.bits).decode word else ([], word)
    cases hdec : F.decode d xy.2 with
    | none =>
      exact Or.inl ⟨by simp [nizkQuerySlotOf, xy, hdec],
        fun _ => by simp [nizkTypedSimRawStep, schnorrNIZKSimRoute, xy, hdec]⟩
    | some y =>
      cases hv : F.schnorrNIZKValid d checkWitness (ofBits xy.1) y with
      | true =>
        refine Or.inr (Or.inr ⟨word, y, rfl, hdec, hv, by simp [nizkQuerySlotOf, xy, hdec, hv],
          fun samples => ?_⟩)
        dsimp only [xy] at hv
        simp only [nizkTypedSimRawStep, schnorrNIZKSimRoute, xy, hdec, interp_norm]
        simp only [ForkingReduction.handler, StateT.run, FiatShamirNIZK.signer,
          ForkingReduction.State.record, hv]
        rcases simEval (samples.headD fallback) y with ⟨_ | t, c, z⟩ <;> simp [nizkProveOut]
      | false =>
        exact Or.inr (Or.inl ⟨by simp [nizkQuerySlotOf, xy, hdec, hv],
          Or.inr ⟨word, y, rfl, hdec, hv, fun _ => by
            dsimp only [xy] at hv
            simp only [nizkTypedSimRawStep, schnorrNIZKSimRoute, xy, hdec, interp_norm]
            simp [ForkingReduction.handler, StateT.run, FiatShamirNIZK.signer,
              ForkingReduction.State.record, hv]⟩⟩)
  · cases hdec : F.decodeNIZKPoint d word with
    | none =>
      exact Or.inl ⟨by simp [nizkQuerySlotOf, hdec],
        fun _ => by simp [nizkTypedSimRawStep, schnorrNIZKSimRoute, hdec]⟩
    | some yt =>
      refine Or.inr (Or.inl ⟨by simp [nizkQuerySlotOf, hdec],
        Or.inl ⟨word, yt.1, yt.2, rfl, hdec, ?_⟩⟩)
      cases hlook : @List.lookup _ _ instBEqOfDecidableEq (yt.1, some yt.2) table <;>
        exact fun _ => by
          simp only [nizkTypedSimRawStep, schnorrNIZKSimRoute, hdec, interp_norm]
          simp [ForkingReduction.handler, StateT.run, hlook, OracleComp.runWithAnswers_map_query]

private abbrev NIZKTypedSigner (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (S : Type) :=
  ForkingReduction.Signer (ZMod (F.order d) × F.Carrier d)
    (Option (Option (F.Carrier d) × ZMod (F.order d)))
    (F.Carrier d × Option (F.Carrier d)) (BitString m)
    (F.Carrier d × Option (F.Carrier d)) S

/-- Native handler for `OracleComp RawWordSpec`. -/
private abbrev nizkNativeHandler (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (checkWitness : Bool) (banks : NIZKForkBanks) (request : Bool × List Bool) :
    StateT NIZKForkState ProbComp (List Bool) :=
  fun state => pure (F.schnorrNIZKForkStep d checkWitness banks request state)

section NativeAgree

variable {d : F.Desc}

private theorem run_nizkNativeHandler_agree {m : ℕ} {S : Type} (checkWitness : Bool)
    (sig : NIZKTypedSigner F d m S)
    (banks : NIZKForkBanks) (trs : List S) (answers : List (BitString m))
    (default : BitString m) (B : ℕ)
    (hstep : ∀ (st : NIZKTypedState F d m S) (queried : List NIZKQuerySlot) (used : ℕ),
      TypedStateCanon F d st → st.samples = trs.drop used → used < B →
      st.count < answers.length → ∀ q : Bool × List Bool,
      let ((reply₁, st₁), qs₁) := OracleComp.runWithAnswers default
        ((F.nizkTypedSimRawStep d checkWitness sig q).run st) (answers.drop st.count)
      ∃ queried₁ used₁,
        F.schnorrNIZKForkStep d checkWitness banks q (nizkNativeState F d st queried used) =
          (reply₁, nizkNativeState F d st₁ queried₁ used₁) ∧
        TypedStateCanon F d st₁ ∧ st₁.samples = trs.drop used₁ ∧
        st₁.count = st.count + qs₁.length ∧ qs₁.length ≤ 1 ∧ used₁ ≤ used + 1 ∧
        queried₁.reverse =
          queried.reverse ++ (F.nizkQuerySlotOf d checkWitness q).map (F.encodeQuerySlot d))
    {α : Type} {prog : OracleComp RawWordSpec α} {k : ℕ} (hk : IsQueryBounded prog k)
    (st : NIZKTypedState F d m S) (queried : List NIZKQuerySlot) (used : ℕ)
    (hcanon : TypedStateCanon F d st) (hsamples : st.samples = trs.drop used)
    (hused : used + k ≤ B) (hcount : st.count + k ≤ answers.length) :
    let ((out, st'), qs) := OracleComp.runWithAnswers default
      ((OracleComp.interpret (F.nizkTypedSimRawStep d checkWitness sig) prog).run st)
      (answers.drop st.count)
    ∃ queried' used',
      ProbComp.eval ((OracleComp.interpret (nizkNativeHandler F d checkWitness banks) prog).run
        (nizkNativeState F d st queried used)) =
          PMF.pure (out, nizkNativeState F d st' queried' used') ∧
      TypedStateCanon F d st' ∧ st'.samples = trs.drop used' ∧
      st'.count = st.count + qs.length ∧ qs.length ≤ k ∧
      queried'.reverse =
        queried.reverse ++
          (F.nizkTypedRunLog d checkWitness sig default answers prog st).map
            (F.encodeQuerySlot d) := by
  induction hk generalizing st queried used with
  | pure a n =>
    exact ⟨queried, used, by simp [ProbComp.eval_pure], hcanon, hsamples, by simp, by simp,
      by simp [show F.nizkTypedRunLog d checkWitness sig default answers (pure a) st = [] from rfl]⟩
  | liftBind q cont n hcont ih =>
    rcases hrun₁ : OracleComp.runWithAnswers default
      ((F.nizkTypedSimRawStep d checkWitness sig q).run st) (answers.drop st.count) with
      ⟨⟨reply, st₁⟩, qs₁⟩
    obtain ⟨q₁, u₁, hs, hcanon₁, hsamples₁, hcount₁, hlen₁, hu₁, hlog₁⟩ := by
      simpa only [hrun₁] using hstep st queried used hcanon hsamples (by omega) (by omega) q
    rcases hrun₂ : OracleComp.runWithAnswers default
      ((OracleComp.interpret (F.nizkTypedSimRawStep d checkWitness sig) (cont reply)).run st₁)
      (answers.drop st₁.count) with ⟨⟨out', st'⟩, qs'⟩
    obtain ⟨q', u', heval, hcanon', hsamples', hcount', hlen', hlog'⟩ := by
      simpa only [hrun₂] using ih reply st₁ q₁ u₁ hcanon₁ hsamples₁ (by omega) (by omega)
    dsimp only [StateT.run] at heval
    simp only [interp_norm, OracleComp.runWithAnswers_bind, hrun₁, List.drop_drop, ← hcount₁, hrun₂]
    exact ⟨q', u', by simp [nizkNativeHandler, StateT.run, hs, pmf_norm, heval], hcanon', hsamples',
      by simp only [List.length_append]; omega, by simp only [List.length_append]; omega, by
      change _ = queried.reverse ++ (F.nizkTypedRunLog d checkWitness sig default answers
        (.liftBind q cont) st).map _
      rw [nizkTypedRunLog, hrun₁]
      simp [hlog₁, hlog']⟩

private theorem TypedStateCanon.cons_table {m : ℕ} {S : Type}
    {table : List ((F.Carrier d × Option (F.Carrier d)) × BitString m × Option ℕ)}
    {log : List (F.Carrier d × Option (F.Carrier d))} {count : ℕ} {samples : List S}
    (hcanon : TypedStateCanon F d ⟨table, log, count, samples⟩) (y t : F.Carrier d)
    (v : BitString m × Option ℕ) :
    ∀ pt u, (pt, u) ∈ ((y, some t), v) :: table → pt.2.isSome = true :=
  fun pt u hm => (List.mem_cons.mp hm).elim (fun h => (Prod.mk.inj h).1 ▸ rfl) (hcanon.1 pt u)

private theorem nizkProveGate_of_decode (checkWitness : Bool) (word : List Bool)
    {y : F.Carrier d} {b : Bool}
    (hdec : F.decode d
      (if checkWitness then (Decoder.bits.pair Decoder.bits).decode word else ([], word)).2 =
      some y)
    (hv : F.schnorrNIZKValid d checkWitness
      (ofBits (if checkWitness then (Decoder.bits.pair Decoder.bits).decode word
        else ([], word)).1) y = b) :
    ((!checkWitness) || (F.smul (d, ofBits (if checkWitness then
        (Decoder.bits.pair Decoder.bits).decode word else ([], word)).1,
        F.encode d (F.generator d)) ==
      (if checkWitness then (Decoder.bits.pair Decoder.bits).decode word else ([], word)).2)) =
      b := by
  rw [F.encode_eq_of_decode_eq_some hdec, ← hv]
  cases checkWitness
  · simp [schnorrNIZKValid]
  · exact Bool.eq_iff_iff.mpr
      (by simp [schnorrNIZKValid, F.smul_encode, (F.encode_injective d).eq_iff])

private theorem nizkForkStep_sim_agree {m : ℕ} {S : Type} (checkWitness : Bool)
    (simEval : S → F.Carrier d → Option (F.Carrier d) × BitString m × ZMod (F.order d))
    (fallback : S) (banks : NIZKForkBanks) (trs : List S) (answers : List (BitString m))
    (default : BitString m) (B : ℕ)
    (hansEq : banks.answers = answers.map List.ofFn)
    (hmatch : F.NIZKBanksMatch d simEval banks trs fallback B)
    (st : NIZKTypedState F d m S) (queried : List NIZKQuerySlot) (used : ℕ)
    (hcanon : TypedStateCanon F d st) (hsamples : st.samples = trs.drop used)
    (hused : used < B) (hcount : st.count < answers.length) (q : Bool × List Bool) :
    let sig := FiatShamirNIZK.signer (F.schnorrNIZKValid d checkWitness) fallback
      fun r _ y _ => simEval r y
    let ((reply₁, st₁), qs₁) := OracleComp.runWithAnswers default
      ((F.nizkTypedSimRawStep d checkWitness sig q).run st) (answers.drop st.count)
    ∃ queried₁ used₁,
      F.schnorrNIZKForkStep d checkWitness banks q (nizkNativeState F d st queried used) =
        (reply₁, nizkNativeState F d st₁ queried₁ used₁) ∧
      TypedStateCanon F d st₁ ∧ st₁.samples = trs.drop used₁ ∧
      st₁.count = st.count + qs₁.length ∧ qs₁.length ≤ 1 ∧ used₁ ≤ used + 1 ∧
      queried₁.reverse =
        queried.reverse ++ (F.nizkQuerySlotOf d checkWitness q).map (F.encodeQuerySlot d) := by
  obtain ⟨table, log, count, samples⟩ := st
  dsimp only at hcanon hsamples hcount ⊢
  rcases F.runWithAnswers_nizkTypedSimRawStep_cases d checkWitness simEval fallback answers default
      table log count q with ⟨hslot, hrun⟩ | ⟨hslot, ⟨word, y, t, rfl, hdec, hlook⟩ |
        ⟨word, y, rfl, hdec, hv, hrun⟩⟩ | ⟨word, y, rfl, hdec, hv, hslot, hrun⟩
  · rw [hrun samples, hslot]
    refine ⟨queried, used, ?_, hcanon, hsamples, by simp, by simp, by omega, by simp⟩
    rcases q with ⟨_ | _, word⟩
    · simp only [nizkQuerySlotOf, Bool.false_eq_true, ↓reduceIte] at hslot
      cases hd : F.decode d (if checkWitness then (Decoder.bits.pair Decoder.bits).decode word
          else ([], word)).2
      · simp [schnorrNIZKForkStep, DecodablePrimeOrderGroupFamily.isElem, hd]
      · simp only [hd] at hslot
        split_ifs at hslot
    · simp [schnorrNIZKForkStep, F.isCanonNIZKPoint_eq_isSome,
        show F.decodeNIZKPoint d word = none by
          simpa [nizkQuerySlotOf, Option.isSome_eq_false_iff] using hslot]
  · have hword := (F.decodeNIZKPoint_eq_some_iff d word y t).mp hdec
    have hcanonT : F.isCanonNIZKPoint d (F.encodeNIZKPoint d y t) = true := by
      simp [← hword, F.isCanonNIZKPoint_eq_isSome, hdec]
    have hfind := find?_nizkNativeTable F d table hcanon.1 y t
    cases hlk : @List.lookup _ _ instBEqOfDecidableEq (y, some t) table <;>
      rw [hlk] at hlook hfind <;>
      rw [hlook samples, hslot] <;>
      refine ⟨⟨false, []⟩ :: queried, used + 1, ?_, ?_, by simp [hsamples, List.tail_drop],
        by simp, by simp, le_rfl, by simp⟩
    · simp [schnorrNIZKForkStep, hword, hcanonT, nizkNativeState, hfind, hansEq, hcount,
        List.headD_eq_head?_getD, List.head?_drop, nizkNativeEntry]
    · exact ⟨TypedStateCanon.cons_table F hcanon y t _, hcanon.2⟩
    · simp [schnorrNIZKForkStep, hword, hcanonT, nizkNativeState, hfind, nizkNativeEntry]
    · exact hcanon
  · rw [hrun samples, hslot]
    exact ⟨⟨false, []⟩ :: queried, used + 1, by
      simp [schnorrNIZKForkStep, DecodablePrimeOrderGroupFamily.isElem, hdec,
        nizkProveGate_of_decode F checkWitness word hdec hv, nizkNativeState],
      hcanon, by simp [hsamples, List.tail_drop], by simp, by simp, le_rfl, by simp⟩
  · rw [hrun samples, hslot]
    rcases hvEq : simEval (trs.getD used fallback) y with ⟨_, ch, z⟩
    obtain ⟨t, rfl, hcommit, hch, hz⟩ := by simpa only [hvEq] using hmatch used hused y
    rw [show samples.headD fallback = trs.getD used fallback by
      simp [hsamples, List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD], hvEq]
    refine ⟨⟨true, F.encode d y⟩ :: queried, used + 1, ?_,
      ⟨TypedStateCanon.cons_table F hcanon y t _,
        fun l hl => (List.mem_cons.mp hl).elim (· ▸ rfl) (hcanon.2 l)⟩,
      by simp [hsamples, List.tail_drop], by simp, by simp, le_rfl, by simp⟩
    simp only [schnorrNIZKForkStep, Bool.false_eq_true, ite_false,
      DecodablePrimeOrderGroupFamily.isElem, hdec, Option.isSome_some, ite_true,
      nizkProveGate_of_decode F checkWitness word hdec hv, nizkNativeState]
    simp [F.encode_eq_of_decode_eq_some hdec, hcommit, hch, hz, nizkProveOut, nizkNativeEntry,
      encodeNIZKPoint]

/-- Final-check agreement: `schnorrNIZKForkFinish` matches `forkIndexCode` of `validIndex`, and
whenever the typed fork succeeds (`index = some j`), matches its challenge, response scalar, and
message `u`. -/
private theorem schnorrNIZKForkFinish_agree {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    {S : Type} (decodeOuter : Bool) (u : F.Carrier d)
    (answers : List (BitString m)) (default : BitString m) (out : List Bool × List Bool)
    (st : NIZKTypedState F d m S) (queried : List NIZKQuerySlot) (used : ℕ)
    (queries : List (F.Carrier d × Option (F.Carrier d)))
    (hcanon : TypedStateCanon F d st) (hcount : st.count = queries.length)
    (hlt : st.count < answers.length) :
    let admissible : F.Carrier d → Bool := fun y => if decodeOuter then decide (y = u) else true
    let typedOut := F.decodeNIZKOutput d decodeOuter u out
    let ((finIdx, finOut), finQs) := OracleComp.runWithAnswers default
      (ForkingReduction.finish (FiatShamirNIZK.check (F.schnorrOptSigma d hm) admissible)
        (typedOut, st))
      (answers.drop queries.length)
    let res := F.schnorrNIZKForkFinish d decodeOuter (F.encode d u) (answers.map List.ofFn)
      (out, nizkNativeState F d st queried used)
    let idx := OracleComp.validIndex answers.length (queries ++ finQs).length finIdx
    res.index = forkIndexCode idx ∧
      (∀ j, idx = some j →
        res.challenge = List.ofFn finOut.challenge ∧
        (ofBits res.response : ZMod (F.order d)) = finOut.response ∧
        finOut.message = u) := by
  obtain ⟨a, b⟩ := out
  set yW := if decodeOuter then a else F.encode d u
  set tz := if decodeOuter then (Decoder.bits.pair Decoder.bits).decode b else (a, b)
  by_cases hy : yW = F.encode d u ∧ F.isElem (d, tz.1) = true
  · obtain ⟨t, htDec, _⟩ := F.exists_decode_eq_some_of_isElem hy.2
    have htypedOut : F.decodeNIZKOutput d decodeOuter u (a, b) =
        (u, (some t, (ofBits tz.2 : ZMod (F.order d)))) := by
      cases decodeOuter <;> simp_all [decodeNIZKOutput, yW, tz, F.decode_encode]
    have hver (c : BitString m) :=
      (F.decode_encode d t ▸ F.schnorrOptSigma_verify_decode d hm u (F.encode d t) tz.2 c).trans
        (by rw [F.isElem_encode, Bool.true_and])
    dsimp only [tz] at hver
    rw [show F.decodeNIZKOutput d decodeOuter u (a, b) = _ from htypedOut]
    simp only [schnorrNIZKForkFinish, yW, tz, hy.1, F.encode_eq_of_decode_eq_some htDec,
      F.isElem_encode, beq_self_eq_true, Bool.true_and, nizkNativeState, List.length_map,
      show encProd encBits encBits (F.encode d u, F.encode d t) = F.encodeNIZKPoint d u t from rfl,
      find?_nizkNativeTable F d st.table hcanon.1 u t,
      contains_nizkNativeLog F d st.log hcanon.2 u t, ForkingReduction.finish,
      FiatShamirNIZK.check]
    rcases @List.lookup _ _ instBEqOfDecidableEq (u, some t) st.table with _ | ⟨ch, _ | j⟩
    · have hans := List.getElem?_eq_getElem hlt
      simp only [Option.map_none, Option.elim_none, List.getD_eq_getElem?_getD, List.getElem?_map,
        hans, Option.map_some, Option.getD_some, OracleComp.runWithAnswers_map_query,
        ForkingReduction.verdict, decide_true, ite_self, Bool.true_and, hver, List.length_append,
        List.length_singleton, ← hcount, forkIndexCode_validIndex]
      simp [hans]
    · simp [nizkNativeEntry, OracleComp.runWithAnswers_pure, ForkingReduction.verdict,
        forkIndexCode, OracleComp.validIndex]
    · simp only [nizkNativeEntry, Option.map_some, Option.elim_some,
        OracleComp.runWithAnswers_pure, List.append_nil, ForkingReduction.verdict, decide_true,
        ite_self, Bool.true_and, hver, ← hcount, forkIndexCode_validIndex]
      exact ⟨rfl, fun _ _ => by simp⟩
  · have hwonFalse : ((yW == F.encode d u) && F.isElem (d, tz.1)) = false :=
      Bool.eq_false_iff.mpr fun h => hy (by simpa [Bool.and_eq_true, beq_iff_eq] using h)
    have htypedFalse (c : BitString m) :
        (FiatShamirNIZK.check (F.schnorrOptSigma d hm)
          (fun y => if decodeOuter then decide (y = u) else true)).accepts
          (F.decodeNIZKOutput d decodeOuter u (a, b)).1
          (F.decodeNIZKOutput d decodeOuter u (a, b)).2.1 c
          (F.decodeNIZKOutput d decodeOuter u (a, b)).2.2 = false := by
      cases decodeOuter <;> simp only [decodeNIZKOutput, FiatShamirNIZK.check, yW, tz,
        Bool.false_eq_true, ↓reduceIte] at hwonFalse ⊢
      · cases ha : F.decode d a <;>
          simp_all [DecodablePrimeOrderGroupFamily.isElem, schnorrOptSigma]
      · rcases ha : F.decode d a with _ | y
        · simp [schnorrOptSigma]
        · cases ht : F.decode d ((Decoder.bits.pair Decoder.bits).decode b).1
          · simp [schnorrOptSigma]
          · simp only [DecodablePrimeOrderGroupFamily.isElem, ht, Option.isSome_some,
              Bool.and_true, beq_eq_false_iff_ne] at hwonFalse
            simp [show y ≠ u from fun h => hwonFalse (h ▸ F.encode_eq_of_decode_eq_some ha)]
    simp only [schnorrNIZKForkFinish, yW, tz, hwonFalse, Bool.false_and, Bool.false_eq_true,
      ite_false, ForkingReduction.finish]
    cases @List.lookup _ _ instBEqOfDecidableEq _ st.table <;>
      simp only [OracleComp.runWithAnswers_pure, OracleComp.runWithAnswers_map_query,
        ForkingReduction.verdict, htypedFalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        OracleComp.validIndex, forkIndexCode] <;>
      exact ⟨rfl, fun _ h => by simp at h⟩

end NativeAgree

/-- Exact native-to-typed agreement for adaptive simulation-extractability forking
(`simForkingProg`), covering both `fiatShamirNIZKSimExtractWith` (`decodeOuter = true`) and
`fiatShamirNIZKSimExtract` (`decodeOuter = false`, both passes), in either witness-gated
(`checkWitness = true`) or witness-free (`checkWitness = false`) mode. -/
theorem eval_schnorrNIZKSimForkPass {m k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (hm : 2 ^ m ≤ F.order d) (decodeOuter checkWitness : Bool) (u : F.Carrier d)
    (coins : List Bool)
    {simulate : F.Carrier d → BitString m → PMF (Option (F.Carrier d) × ZMod (F.order d))}
    (src : SimCoinSource (F.Carrier d) (Option (F.Carrier d)) (BitString m) (ZMod (F.order d))
      simulate)
    (banks : NIZKForkBanks) (trs : List src.Coins)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m) (default : BitString m)
    (hansEq : banks.answers = (List.ofFn answers).map List.ofFn)
    (hmatch : F.NIZKBanksMatch d src.eval banks trs src.coins.support_nonempty.some
      (savedCoinBudget c e keyC keyD n)) :
    let valid : ZMod (F.order d) → F.Carrier d → Bool := F.schnorrNIZKValid d checkWitness
    let admissible : F.Carrier d → Bool := fun y => if decodeOuter then decide (y = u) else true
    let (runIdx, (_, runOut), _) := OracleComp.forkingAlgorithm default
      (savedCoinBudget c e keyC keyD n + 1)
      (simForkingProg (F.schnorrOptSigma d hm) src valid admissible
        (F.schnorrNIZKSimProver machine c e keyC keyD n d m decodeOuter checkWitness u))
      (coins, trs) answers
    let rawProg : OracleComp RawWordSpec (List Bool × List Bool) :=
      savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        c e keyC keyD (n, F.encode d u, coins)
    ∃ res : NIZKForkResult,
      ProbComp.eval (F.schnorrNIZKForkPass machine c e keyC keyD decodeOuter checkWitness
        ⟨n, d, F.encode d u, coins, banks⟩) = PMF.pure res ∧
      res.index = forkIndexCode runIdx ∧
      res.queried = (F.nizkTypedRunLog d checkWitness (simSigner src valid) default
        (List.ofFn answers) rawProg ⟨[], [], 0, trs⟩).map (F.encodeQuerySlot d) ∧
      (∀ j, runIdx = some j →
        res.challenge = List.ofFn runOut.challenge ∧
        (ofBits res.response : ZMod (F.order d)) = runOut.response ∧
        runOut.message = u) := by
  let B := savedCoinBudget c e keyC keyD n
  let rawProg : OracleComp RawWordSpec (List Bool × List Bool) :=
    savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
      c e keyC keyD (n, F.encode d u, coins)
  let st₀ : NIZKTypedState F d m src.Coins := ⟨[], [], 0, trs⟩
  let valid := F.schnorrNIZKValid d checkWitness
  have hagree := run_nizkNativeHandler_agree F checkWitness (simSigner src valid) banks trs
    (List.ofFn answers) default B
    (nizkForkStep_sim_agree F checkWitness src.eval src.coins.support_nonempty.some banks trs
      (List.ofFn answers) default B hansEq hmatch)
    (isQueryBounded_savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec)
      (op, word)) (fun _ _ => IsCostBounded.query _) c e keyC keyD n (F.encode d u) coins)
    st₀ [] 0 ⟨by simp [st₀], by simp [st₀]⟩ (by simp [st₀]) (by omega) (by simp [st₀])
  rcases hrun : OracleComp.runWithAnswers default
    ((OracleComp.interpret (F.nizkTypedSimRawStep d checkWitness (simSigner src valid)) rawProg).run
      st₀) ((List.ofFn answers).drop st₀.count) with ⟨⟨out, st⟩, qs⟩
  rw [hrun] at hagree
  obtain ⟨q', u', heval, hcanon, -, hcount, hlen, hlog⟩ := hagree
  simp only [st₀, List.drop_zero, Nat.zero_add] at hrun hcount
  have hfin := schnorrNIZKForkFinish_agree F hm decodeOuter u (List.ofFn answers) default out st q'
    u' qs hcanon hcount (by simp only [List.length_ofFn]; omega)
  rw [List.length_ofFn] at hfin
  dsimp only [OracleComp.forkingAlgorithm, simForkingProg, ForkingReduction.program,
    schnorrNIZKSimProver]
  dsimp only [rawProg, st₀] at hrun
  rw [OracleComp.runWithAnswers_bind, savedWordReplay_eq_interpret, OracleComp.interpret_map,
    OracleComp.interpret_interpret, StateT.run_map, OracleComp.runWithAnswers_map,
    show (fun q => OracleComp.interpret (ForkingReduction.handler (simSigner src valid))
      (F.schnorrNIZKSimRoute d m checkWitness q.1 q.2)) =
      F.nizkTypedSimRawStep d checkWitness (simSigner src valid) from rfl, hrun]
  refine ⟨F.schnorrNIZKForkFinish d decodeOuter (F.encode d u)
      ((List.ofFn answers).map List.ofFn) (out, nizkNativeState F d st q' u'),
    ?_, hfin.1, by simpa [schnorrNIZKForkFinish, nizkNativeState] using hlog, hfin.2⟩
  simp only [schnorrNIZKForkPass, schnorrNIZKForkRun, interpret_sumHandler_savedWordReplay,
    ProbComp.eval_map, hansEq]
  exact (congrArg (PMF.map _) heval).trans (PMF.pure_map ..)

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
