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

This module defines the option-commitment Schnorr Sigma protocol `schnorrOptSigma`, two pairs of
native word-level adaptive Fiat–Shamir NIZK extraction games over a
`DecodablePrimeOrderGroupFamily`, and one strict-PPT native forking pass (`schnorrNIZKForkPass`)
realizing both two-pass forking extractors (`fiatShamirNIZKSimExtractWith` with
statement-independent presampled `(c, z)` coins, and `fiatShamirNIZKSimExtract` with lazy two-pass
`PMF.pi` simulation):

1. **Witness-gated real-prove extraction (`checkWitness = true`)**:
   `schnorrNativeNIZKRealExtGameOn` and `schnorrNativeNIZKRealExtGame` expose
   `schnorrNIZKRealHandler`, whose prove channel takes an encoded `(x, y)` pair, checks
   `x • g = y`, runs honest proving on a non-programmable random oracle, and discards `sk`.
   Because the adversary must supply a witness `x` on every prove query, these games capture
   witness-gated real-prove extraction rather than witness-free adaptive simulation-extractability.
2. **Witness-free adaptive simulation-extractability (`checkWitness = false`)**:
   `schnorrNativeNIZKSimExtGameOn` and `schnorrNativeNIZKSimExtGame` expose
   `schnorrNIZKSimHandler`, whose prove channel takes a canonical encoded statement `y` alone (no
   witness supplied or checked), runs the programmable-ROM simulator (`nizkSimProve` /
   `schnorrOptSampledSimulate`, overwriting `(y, some t)` at the head of the shared cache), and logs
   `(y, some t)` in `proved`, matching `fiatShamirNIZKSimExtGameOn` with `valid := fun _ _ => true`.

Plain random-oracle proof-of-knowledge extraction (`fiatShamirNIZKExtract`) lives in
`CslibFrontier.Crypto.Computational.SchnorrNIZK.PoK`. The two-pass simulation extractors, lazy
`PMF.pi` equivalence, and asymptotic discrete-logarithm security steps live in
`CslibFrontier.Crypto.Computational.SchnorrNIZK.Security`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrOptSigma`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrOptExtract`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrOptSimulate`: option-commitment Schnorr
  Sigma protocol over a `DecodablePrimeOrderGroupFamily`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.decodeNIZKPoint`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKSimCommit`: canonical `(y, t)` hash-point
  decoder and deterministic word-level simulator commitment step.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKHashHandler`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKRealHandler`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNativeNIZKRealExtGameOn`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNativeNIZKRealExtGame`: native word-level
  witness-gated real-prove Schnorr Fiat–Shamir NIZK games with actual `schnorrSigKeyGen` and
  `sampleExp` sampling on a non-programmable random oracle.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKSimHandler`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNativeNIZKSimExtGameOn`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNativeNIZKSimExtGame`: native word-level
  witness-free adaptive simulation-extractability games with programmable-ROM proof simulation using
  `schnorrSigKeyGen` and `sampleExp`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKValid`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKSimRoute`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.decodeNIZKOutput`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKSimProver`: witness-gating predicate,
  raw-to-typed routing, output decoder, and typed explicit-coin adaptive prover view of guarded
  saved-coin native replays.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.NIZKSimCoin`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.NIZKQuerySlot`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.NIZKForkBanks`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.NIZKForkPassInput`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.NIZKForkResult`: coin, query-slot, bank, input, and
  output structures with `enc_structure` encodings.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.encodeQuerySlot`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.NIZKBanksMatch`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.nizkProveOut`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.nizkTypedSimRawStep`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.nizkQuerySlotOf`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.nizkTypedRunLog`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKForkPass`: native adaptive forking pass
  and typed-to-native step interface.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrOptSigma_specialSoundness`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrOptSigma_specialHVZK`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrOptSigma_unpredictableCommitments`:
  Sigma-protocol properties of `schnorrOptSigma`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_schnorrNIZKForkPass`: uniform strict-PPT
  certificate for the native pass.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.eval_schnorrNIZKSimForkPass`: exact agreement
  between the native pass and `OracleComp.forkingAlgorithm` on `simForkingProg`.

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

/-- Option-commitment wrapper around `F.schnorrBitSigma d hm`: honest commitments are `some t`,
while `none` always rejects. Having `T = Option (F.Carrier d)` keeps `T` finite for
`fiatShamirNIZKSimExtract` while letting word-level decoding map malformed commitments to `none`
without risking accidental verification. -/
@[expose] noncomputable def schnorrOptSigma (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    SigmaProtocol (ZMod (F.order d)) (F.Carrier d) (Option (F.Carrier d)) (BitString m)
      (ZMod (F.order d)) where
  State := ZMod (F.order d)
  commit x y := ((F.schnorrBitSigma d hm).commit x y).map fun (t, st) => (some t, st)
  respond x y st c := (F.schnorrBitSigma d hm).respond x y st c
  verify y t? c z := match t? with
    | none => false
    | some t => (F.schnorrBitSigma d hm).verify y t c z

/-- Special-soundness extractor for `schnorrOptSigma`: `(c - c')⁻¹ * (z - z')` in `ZMod q`. -/
@[expose] def schnorrOptExtract (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    F.Carrier d → Option (F.Carrier d) → BitString m → ZMod (F.order d) → BitString m →
      ZMod (F.order d) → ZMod (F.order d) :=
  fun _ _ c z c' z' =>
    ((F.challengeEmbedding d hm c - F.challengeEmbedding d hm c')⁻¹) * (z - z')

/-- Exact special-HVZK simulator for `schnorrOptSigma`. -/
@[expose] noncomputable def schnorrOptSimulate (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (u : F.Carrier d) (c : BitString m) : PMF (Option (F.Carrier d) × ZMod (F.order d)) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).map fun z =>
    (some (z • F.generator d - F.challengeEmbedding d hm c • u), z)

theorem schnorrOptSigma_specialSoundness (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.schnorrOptSigma d hm).SpecialSoundness (fun α u => α • F.generator d = u)
      (F.schnorrOptExtract d hm) := by
  intro u t? c z c' z' hne h₁ h₂
  cases t? with
  | none => simp [SigmaProtocol.Accepts, schnorrOptSigma] at h₁
  | some t => exact schnorr_specialSoundness u t c z c' z' hne h₁ h₂

theorem schnorrOptSigma_specialHVZK (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.schnorrOptSigma d hm).SpecialHVZK (fun α u => α • F.generator d = u)
      (F.schnorrOptSimulate d hm) where
  accepts u c tz htz := by
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
    change (F.schnorrBitSigma d hm).Accepts u _ c z
    rw [schnorrBitSigma, schnorr_accepts_iff, sub_add_cancel]
  transcript_eq x u hxu c := by
    simp only [SigmaProtocol.transcript, schnorrOptSigma, schnorrOptSimulate, schnorrBitSigma,
      schnorr, linear, PMF.map_comp, Function.comp_def]
    relabel_uniform ← (· + F.challengeEmbedding d hm c * x) with r
    simp only [add_smul, mul_smul, hxu, add_sub_cancel_right, LinearMap.toSpanSingleton_apply,
      smul_eq_mul]

theorem schnorrOptSigma_unpredictableCommitments (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.schnorrOptSigma d hm).UnpredictableCommitments (fun α u => α • F.generator d = u)
      (F.order d : ℝ≥0)⁻¹ := by
  intro x y hxy t?
  have hmap : ((F.schnorrOptSigma d hm).commit x y).map Prod.fst =
      (((F.schnorrBitSigma d hm).commit x y).map Prod.fst).map some := by
    simp only [schnorrOptSigma, PMF.map_comp]; rfl
  rw [hmap, PMF.map_apply]
  cases t? with
  | none => simp
  | some t =>
    simp only [Option.some.injEq, tsum_ite_eq']
    exact schnorr_unpredictableCommitments (F.generator_ne_zero d) x y hxy t

theorem schnorrOptSigma_verify_decode (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (u : F.Carrier d) (tW zW : List Bool) (c : BitString m) :
    (F.schnorrOptSigma d hm).verify u (F.decode d tW) c (ofBits zW : ZMod (F.order d)) =
      (F.isElem (d, tW) && F.encodeSchnorrVerify d (F.encode d u) tW (List.ofFn c) zW) := by
  cases hdec : F.decode d tW with
  | none => simp [schnorrOptSigma, DecodablePrimeOrderGroupFamily.isElem, hdec]
  | some t =>
    have ht : tW = F.encode d t := F.encode_eq_of_decode_eq_some hdec
    simp only [schnorrOptSigma, DecodablePrimeOrderGroupFamily.isElem, hdec, Option.isSome_some,
      Bool.true_and]
    rw [ht]
    apply Bool.eq_iff_iff.mpr
    change (F.schnorrBitSigma d hm).Accepts u t c (ofBits zW : ZMod (F.order d)) ↔ _
    rw [F.encodeSchnorrVerify_eq_true_iff, schnorrBitSigma, schnorr_accepts_iff,
      (F.encode_injective d).eq_iff]
    change _ = t + (ofBits (List.ofFn c) : ZMod (F.order d)) • u ↔
      t = _ - (ofBits (List.ofFn c) : ZMod (F.order d)) • u
    exact ⟨fun h => eq_sub_iff_add_eq.mpr h.symm, fun h => by rw [h, sub_add_cancel]⟩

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
    cases hy : F.decode d ((Decoder.bits.pair Decoder.bits).decode word).1 <;> rw [hy] at h
    · simp at h
    · cases ht : F.decode d ((Decoder.bits.pair Decoder.bits).decode word).2 <;> rw [ht] at h
      · simp at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have heq : encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode word) = word :=
          beq_iff_eq.mp hrt
        rw [← heq, encodeNIZKPoint, ← F.encode_eq_of_decode_eq_some hy,
          ← F.encode_eq_of_decode_eq_some ht]
  · rintro rfl
    simp only [decodeNIZKPoint, encodeNIZKPoint, Decoder.decode_enc, beq_self_eq_true, ↓reduceIte,
      F.decode_encode]

private theorem isCanonNIZKPoint_eq_isSome (d : F.Desc) (word : List Bool) :
    F.isCanonNIZKPoint d word = (F.decodeNIZKPoint d word).isSome := by
  simp only [isCanonNIZKPoint, decodeNIZKPoint, DecodablePrimeOrderGroupFamily.isElem]
  cases hrt : (encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode word) == word)
  · simp
  · cases F.decode d ((Decoder.bits.pair Decoder.bits).decode word).1 <;>
      cases F.decode d ((Decoder.bits.pair Decoder.bits).decode word).2 <;> simp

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

/-- Native witness-gated real-prove Schnorr Fiat–Shamir NIZK extraction game (free output statement
guarded by `yW == pk`) using actual `F.schnorrSigKeyGen n d` and `F.sampleExp n d` nonces. The
challenge secret key is discarded and prove queries are gated on caller-supplied valid witnesses
`(x, y)` via `schnorrNIZKRealHandler` on a non-programmable random oracle; for witness-free
adaptive simulation-extractability against a programmable-ROM simulator oracle, see
`schnorrNativeNIZKSimExtGameOn`. On the hash channel, `schnorrNIZKHashHandler` answers canonical
`(y, t)` points (`decodeNIZKPoint`) and returns `[]` without modifying the cache on non-canonical
hash words. -/
@[expose] noncomputable def schnorrNativeNIZKRealExtGameOn (n : ℕ) (d : F.Desc) (m : ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) : Game := do
  let (pk, _) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((yW, proofW), (cache, proved)) ← ProbOracleComp.runWith
    (F.schnorrNIZKRealHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast))
    (prover pk) ([], [])
  let (tW, zW) := (Decoder.bits.pair Decoder.bits).decode proofW
  match F.decode d yW, F.decode d tW with
  | some y, some t =>
    let (c, _) ← ROMSignature.oracle (BitString m) (y, some t) cache
    return (yW == pk) && F.encodeSchnorrVerify d yW tW (List.ofFn c) zW &&
      !proved.contains (y, some t)
  | _, _ => return false

/-- Native witness-gated real-prove Schnorr Fiat–Shamir NIZK extraction game targeting the challenge
public key `pk` directly, using actual `F.schnorrSigKeyGen n d` and `F.sampleExp n d` nonces. The
challenge secret key is discarded and prove queries are gated on caller-supplied valid witnesses
`(x, y)` via `schnorrNIZKRealHandler` on a non-programmable random oracle; for witness-free
adaptive simulation-extractability against a programmable-ROM simulator oracle, see
`schnorrNativeNIZKSimExtGame`. On the hash channel, `schnorrNIZKHashHandler` answers canonical
`(y, t)` points (`decodeNIZKPoint`) and returns `[]` without modifying the cache on non-canonical
hash words. -/
@[expose] noncomputable def schnorrNativeNIZKRealExtGame (n : ℕ) (d : F.Desc) (m : ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) : Game := do
  let (pk, _) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((tW, zW), (cache, proved)) ← ProbOracleComp.runWith
    (F.schnorrNIZKRealHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast))
    (prover pk) ([], [])
  match F.decode d pk, F.decode d tW with
  | some u, some t =>
    let (c, _) ← ROMSignature.oracle (BitString m) (u, some t) cache
    return F.encodeSchnorrVerify d pk tW (List.ofFn c) zW && !proved.contains (u, some t)
  | _, _ => return false

/-- Word-level witness-free adaptive NIZK simulator and hashing handler parameterized by the
simulator's response-scalar distribution `respLaw`. Channel `false` takes a canonical encoded
statement word `yW` alone (no witness is supplied or checked), samples a uniform `m`-bit challenge
`c` and response `z ← respLaw`, sets `t := z • g - c • y`, programs `(y, some t) ↦ c` at the head
of the shared random-oracle cache (matching `nizkSimProve`), logs `(y, some t)` in `proved`, and
returns `true :: encProd encBits encBits (F.encode d t, F.encScalar d z)` (returning `[]` without
modifying state if `yW` does not decode); channel `true` hashes canonical `(y, t)` pairs. -/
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
output statement guarded by `yW == pk`) using actual `F.schnorrSigKeyGen n d` and `F.sampleExp n d`.
On channel `false`, `schnorrNIZKSimHandler` accepts a canonical statement word `yW` alone (no
witness required, including `pk` itself) and returns a programmable-ROM simulated proof, updating
the shared cache at `(y, some t)` and logging `(y, some t)` in `proved`. On channel `true`,
`schnorrNIZKHashHandler` answers canonical `(y, t)` points and returns `[]` without modifying the
cache on non-canonical words. -/
@[expose] noncomputable def schnorrNativeNIZKSimExtGameOn (n : ℕ) (d : F.Desc) (m : ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) : Game := do
  let (pk, _) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((yW, proofW), (cache, proved)) ← ProbOracleComp.runWith
    (F.schnorrNIZKSimHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast))
    (prover pk) ([], [])
  let (tW, zW) := (Decoder.bits.pair Decoder.bits).decode proofW
  match F.decode d yW, F.decode d tW with
  | some y, some t =>
    let (c, _) ← ROMSignature.oracle (BitString m) (y, some t) cache
    return (yW == pk) && F.encodeSchnorrVerify d yW tW (List.ofFn c) zW &&
      !proved.contains (y, some t)
  | _, _ => return false

/-- Native witness-free adaptive simulation-extractability game for Schnorr Fiat–Shamir NIZK
targeting the challenge public key `pk` directly, using actual `F.schnorrSigKeyGen n d` and
`F.sampleExp n d`. Channel `false` provides a witness-free programmable-ROM simulator oracle
(`schnorrNIZKSimHandler`) taking a statement word `yW` alone (including `pk` itself); channel `true`
answers canonical `(y, t)` points via `schnorrNIZKHashHandler` and returns `[]` on non-canonical
words. -/
@[expose] noncomputable def schnorrNativeNIZKSimExtGame (n : ℕ) (d : F.Desc) (m : ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) : Game := do
  let (pk, _) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((tW, zW), (cache, proved)) ← ProbOracleComp.runWith
    (F.schnorrNIZKSimHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast))
    (prover pk) ([], [])
  match F.decode d pk, F.decode d tW with
  | some u, some t =>
    let (c, _) ← ROMSignature.oracle (BitString m) (u, some t) cache
    return F.encodeSchnorrVerify d pk tW (List.ofFn c) zW && !proved.contains (u, some t)
  | _, _ => return false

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

theorem callBounded_schnorrNIZKSimProver {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (m : ℕ) (decodeOuter checkWitness : Bool) (u : F.Carrier d) :
    (F.schnorrNIZKSimProver machine c e keyC keyD n d m decodeOuter checkWitness u).CallBounded
      (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n) := by
  intro coins
  have hroute : ∀ op word, IsQueryBounded (F.schnorrNIZKSimRoute d m checkWitness op word) 1 := by
    intro op word
    cases op with
    | false =>
      dsimp only [schnorrNIZKSimRoute]
      cases F.decode d
          (if checkWitness then (Decoder.bits.pair Decoder.bits).decode word else ([], word)).2 with
      | none => exact .pure _ _
      | some _ => exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)
    | true =>
      dsimp only [schnorrNIZKSimRoute]
      cases F.decodeNIZKPoint d word with
      | none => exact .pure _ _
      | some _ => exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)
  have htotal : IsQueryBounded
      (F.decodeNIZKOutput d decodeOuter u <$>
        savedWordReplay machine (F.schnorrNIZKSimRoute d m checkWitness) c e keyC keyD
          (n, F.encode d u, coins))
      (savedCoinBudget c e keyC keyD n) :=
    (isCostBounded_map_iff _ _ _).mpr
      (isQueryBounded_savedWordReplay machine _ hroute c e keyC keyD n (F.encode d u) coins)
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

private example (d : F.Desc) (checkWitness : Bool) (banks : NIZKForkBanks)
    (state : NIZKForkState) :
    F.schnorrNIZKForkStep d checkWitness banks (true, []) state = ([], state) := by
  simp [schnorrNIZKForkStep, isCanonNIZKPoint]

/-- `schnorrNIZKForkStep` is computable in polynomial time. -/
private theorem computableInPolyTime_schnorrNIZKForkStep (checkWitness : Bool) :
    ComputableInPolyTime
      (fun (inp, req, st) => F.schnorrNIZKForkStep inp.desc checkWitness inp.banks req st)
      (encProd (encNIZKForkPassInput F) (encProd (encProd encBool encBits) encNIZKForkState))
      (encProd encBits encNIZKForkState) := by
  have _ := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have _ : ComputableInPolyTime ofBits encBits encNat := ComputableInPolyTime.bitsToNat
  have _ := F.computableInPolyTime_isElem
  have _ := F.computableInPolyTime_schnorrRecoverCommitBits
  have _ : ComputableInPolyTime (fun p : List (List Bool) × ℕ => p.1[p.2]?)
      (encProd (encList encBits) encUnary) (encOption encBits) :=
    ComputableInPolyTime.getElem? (by fun_prop) (by fun_prop)
  have _ : ComputableInPolyTime (fun p : F.Desc × ℕ => (p.2 % F.order p.1).bits)
      (encProd F.encDesc encNat) encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_mod_order_bits (by fun_prop) (by fun_prop)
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

private theorem length_coin_le_banks (cs : List NIZKSimCoin) (used : ℕ) :
    (encNIZKSimCoin (cs.getD used ⟨[], 0⟩)).length ≤ (encList encNIZKSimCoin cs).length + 2 := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : cs[used]? with
  | none => simp [encNIZKSimCoin_apply]
  | some c =>
    have hmem := length_le_encList_of_mem encNIZKSimCoin (List.mem_of_getElem? hget)
    simp only [Option.getD_some]; omega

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
  obtain ⟨coins₁, coins₂, prevQ, answers⟩ := banks
  obtain ⟨table, log, queried, count, used⟩ := state
  rcases request with ⟨_ | _, word⟩
  · set E := cE * ((F.encDesc d).length + 1) ^ dE
    simp only [schnorrNIZKForkStep, Bool.false_eq_true, ite_false]
    set xy := if checkWitness then (Decoder.bits.pair Decoder.bits).decode word else ([], word)
    have hbanks : (encList encNIZKSimCoin coins₁).length + (encList encNIZKSimCoin coins₂).length +
        2 ≤ (encNIZKForkBanks ⟨coins₁, coins₂, prevQ, answers⟩).length := by
      enc_len [encNIZKForkBanks_apply]
    cases helem : F.isElem (d, xy.2) with
    | false => exact ⟨h, by simp, by simp⟩
    | true =>
      simp only [ite_true]
      cases hvalid :
          ((!checkWitness) || (F.smul (d, ofBits xy.1, F.encode d (F.generator d)) == xy.2)) with
      | false =>
        exact ⟨h, by simp, by simp only [Bool.false_eq_true, ite_false]
                              enc_len [encNIZKForkState_apply, encNIZKQuerySlot_apply]⟩
      | true =>
        simp only [ite_true]
        have hy : xy.2.length ≤ word.length := by
          cases checkWitness
          · exact le_rfl
          · exact length_dropDelimited_le word
        obtain ⟨y, _, hyEnc⟩ := F.exists_decode_eq_some_of_isElem helem
        set coin := nizkSelectCoin ⟨coins₁, coins₂, prevQ, answers⟩ used xy.2
        have hcoinEnc : (encNIZKSimCoin coin).length ≤
            (encList encNIZKSimCoin coins₁).length + (encList encNIZKSimCoin coins₂).length +
              2 := by
          dsimp only [coin, nizkSelectCoin]
          split_ifs
          · exact (length_coin_le_banks coins₁ used).trans (by omega)
          · exact (length_coin_le_banks coins₂ used).trans (by omega)
        have hmod : (coin.exponent % F.order d).bits.length ≤ (encNat coin.exponent).length := by
          rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
          exact Nat.size_le_size (Nat.mod_le _ _)
        have hchB : coin.challenge.length ≤
            (encNIZKForkBanks ⟨coins₁, coins₂, prevQ, answers⟩).length := by
          enc_len [encNIZKSimCoin_apply] at hcoinEnc hbanks ⊢
        have hzB : (coin.exponent % F.order d).bits.length ≤
            (encNIZKForkBanks ⟨coins₁, coins₂, prevQ, answers⟩).length := by
          enc_len [encNIZKSimCoin_apply] at hcoinEnc hbanks hmod ⊢
        have htLen : (F.schnorrNIZKSimCommit d xy.2 coin).length ≤ E :=
          hyEnc ▸ F.schnorrNIZKSimCommit_encode d y coin ▸ henc d _
        refine ⟨fun e he => (List.mem_cons.mp he).elim (· ▸ hchB) (h e),
          by enc_len at htLen hy hchB hzB ⊢,
          by enc_len [encNIZKForkState_apply, encSchnorrForkEntry_apply,
            encNIZKQuerySlot_apply] at htLen hy hchB hzB ⊢⟩
  · have hbanks : (encList encBits answers).length ≤
        (encNIZKForkBanks ⟨coins₁, coins₂, prevQ, answers⟩).length := by
      enc_len [encNIZKForkBanks_apply]
    simp only [schnorrNIZKForkStep, ite_true]
    cases hcanon : F.isCanonNIZKPoint d word with
    | false => exact ⟨h, by simp, by simp⟩
    | true =>
      simp only [ite_true]
      cases hfind : table.find? (fun entry => entry.point == word) with
      | some entry =>
        have hch := h _ (List.mem_of_find?_eq_some hfind)
        exact ⟨h, by simp only [Option.elim_some]; omega,
          by simp only [Option.elim_some]
             enc_len [encNIZKForkState_apply, encNIZKQuerySlot_apply]⟩
      | none =>
        cases hget : answers[count]? with
        | none =>
          exact ⟨h, by simp,
            by simp only [Option.elim_none]
               enc_len [encNIZKForkState_apply, encNIZKQuerySlot_apply]⟩
        | some ch =>
          have hch : ch.length ≤ (encList encBits answers).length := by
            simpa only [encBits_apply] using
              length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
          have hcount : count < answers.length := (List.getElem?_eq_some_iff.mp hget).1
          have hlen := length_le_length_encList encBits answers
          simp only [Option.elim_none, Option.elim_some]
          refine ⟨fun e he => (List.mem_cons.mp he).elim
              (fun h' => by subst h'; exact hch.trans hbanks) (h e),
            by omega, by enc_len [encNIZKForkState_apply, encSchnorrForkEntry_apply,
              encNIZKQuerySlot_apply] at hch hbanks hlen ⊢⟩

/-- The unified native NIZK forking run is uniform strict PPT in its full input. -/
private theorem isPPTOn_schnorrNIZKForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (checkWitness : Bool) :
    IsPPTOn (encNIZKForkPassInput F) (encProd (encProd encBits encBits) encNIZKForkState)
      (F.schnorrNIZKForkRun machine c e keyC keyD checkWitness) := by
  obtain ⟨cE, dE, henc⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  have hhandler : IsPPTOn
      (encProd (encNIZKForkPassInput F) (encProd (encProd encBool encBits) encNIZKForkState))
      (encProd encBits encNIZKForkState)
      (fun ⟨caller, request, state⟩ =>
        pure (F.schnorrNIZKForkStep caller.desc checkWitness caller.banks request state)) :=
    (F.computableInPolyTime_schnorrNIZKForkStep checkWitness).isPPTOn
  refine (isOraclePPTOn_savedWordReplay machine c e keyC keyD).run_interpret_preprocess
    (input := encNIZKForkPassInput F) (operationEncoding := encBool)
    (stateEncoding := encNIZKForkState)
    (handler := fun caller request state =>
      pure (F.schnorrNIZKForkStep caller.desc checkWitness caller.banks request state))
    (prepare := fun caller : NIZKForkPassInput F => (caller.secParam, caller.publicKey,
      caller.tape))
    (initial := fun _ => (⟨[], [], [], 0, 0⟩ : NIZKForkState))
    (resources := fun caller word =>
      40 * ((encNIZKForkPassInput F caller).length +
        cE * ((F.encDesc caller.desc).length + 1) ^ dE + word.length + 1))
    (by fun_prop) hhandler (ComputableInPolyTime.const _)
    (fun caller state => NIZKForkInvariant caller.banks state) (fun _ _ => by simp)
    (by fun_prop) ?_
  intro caller request state hstate result hresult
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
  subst hresult
  obtain ⟨hinv, hreply, hgrowth⟩ :=
    nizkForkInvariant_step F caller.desc checkWitness caller.banks request state hstate henc
  have hbanks : (encNIZKForkBanks caller.banks).length ≤
      (encNIZKForkPassInput F caller).length := by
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
    obtain ⟨⟨y', t'?⟩, ch, pos⟩ := hd
    have ht' : t'?.isSome = true := hcanon _ _ (List.mem_cons_self ..)
    cases t'? with
    | none => simp at ht'
    | some t' =>
      have htl : ∀ pt v, (pt, v) ∈ tl → pt.2.isSome = true :=
        fun pt v hmem => hcanon pt v (List.mem_cons_of_mem _ hmem)
      by_cases h : (y, some t) = (y', some t')
      · obtain ⟨rfl, htEq⟩ := Prod.mk.inj h
        cases Option.some.inj htEq
        simp only [List.map_cons, List.find?_cons, nizkNativeEntry, encodeNIZKPointOpt,
          beq_self_eq_true, List.lookup, Option.map_some]
      · have hne : (encodeNIZKPointOpt F d (y', some t') == F.encodeNIZKPoint d y t) = false := by
          apply Bool.eq_false_iff.mpr
          intro heq
          have heq' : encodeNIZKPointOpt F d (y', some t') = encodeNIZKPointOpt F d (y, some t) :=
            beq_iff_eq.mp heq
          obtain ⟨rfl, rfl⟩ := (encodeNIZKPointOpt_eq_iff F d y' y t' t).mp heq'
          exact h rfl
        have hbeq : @BEq.beq _ instBEqOfDecidableEq (y, some t) (y', some t') = false :=
          decide_eq_false h
        simp only [List.map_cons, List.find?_cons, nizkNativeEntry, hne, List.lookup, hbeq]
        exact ih htl

private theorem contains_nizkNativeLog (d : F.Desc)
    (log : List (F.Carrier d × Option (F.Carrier d)))
    (hcanon : ∀ l ∈ log, l.2.isSome = true) (y t : F.Carrier d) :
    (log.map (encodeNIZKPointOpt F d)).contains (F.encodeNIZKPoint d y t) =
      @List.contains _ instBEqOfDecidableEq log (y, some t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨⟨y', t'?⟩, hmem, heq⟩
    have ht' : t'?.isSome = true := hcanon _ hmem
    cases t'? with
    | none => simp at ht'
    | some t' =>
      change encodeNIZKPointOpt F d (y', some t') = encodeNIZKPointOpt F d (y, some t) at heq
      obtain ⟨rfl, rfl⟩ := (encodeNIZKPointOpt_eq_iff F d y' y t' t).mp heq
      exact hmem
  · intro hmem
    exact ⟨(y, some t), hmem, rfl⟩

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
        fun samples => by simp [nizkTypedSimRawStep, schnorrNIZKSimRoute, xy, hdec]⟩
    | some y =>
      cases hv : F.schnorrNIZKValid d checkWitness (ofBits xy.1) y with
      | true =>
        refine Or.inr (Or.inr ⟨word, y, rfl, hdec, hv, by simp [nizkQuerySlotOf, xy, hdec, hv],
          fun samples => ?_⟩)
        simp only [nizkTypedSimRawStep, schnorrNIZKSimRoute, xy, hdec, OracleComp.interpret_map,
          OracleComp.interpret_query]
        rw [StateT.run_map]; dsimp only [xy] at hv
        simp only [ForkingReduction.handler, StateT.run, FiatShamirNIZK.signer,
          ForkingReduction.State.record, hv]
        rcases simEval (samples.headD fallback) y with ⟨t?, c, z⟩
        cases t? <;> simp [nizkProveOut]
      | false =>
        refine Or.inr (Or.inl ⟨by simp [nizkQuerySlotOf, xy, hdec, hv],
          Or.inr ⟨word, y, rfl, hdec, hv, fun samples => ?_⟩⟩)
        simp only [nizkTypedSimRawStep, schnorrNIZKSimRoute, xy, hdec, OracleComp.interpret_map,
          OracleComp.interpret_query]
        rw [StateT.run_map]; dsimp only [xy] at hv
        simp [ForkingReduction.handler, StateT.run, FiatShamirNIZK.signer,
          ForkingReduction.State.record, hv]
  · cases hdec : F.decodeNIZKPoint d word with
    | none =>
      exact Or.inl ⟨by simp [nizkQuerySlotOf, hdec],
        fun samples => by simp [nizkTypedSimRawStep, schnorrNIZKSimRoute, hdec]⟩
    | some yt =>
      obtain ⟨y, t⟩ := yt
      refine Or.inr (Or.inl ⟨by simp [nizkQuerySlotOf, hdec], Or.inl ⟨word, y, t, rfl, hdec, ?_⟩⟩)
      cases hlook : @List.lookup _ _ instBEqOfDecidableEq (y, some t) table with
      | some e =>
        intro samples
        simp only [nizkTypedSimRawStep, schnorrNIZKSimRoute, hdec, OracleComp.interpret_map,
          OracleComp.interpret_query]
        rw [StateT.run_map]
        simp [ForkingReduction.handler, StateT.run, hlook]
      | none =>
        intro samples
        have hrun : (F.nizkTypedSimRawStep d checkWitness (FiatShamirNIZK.signer
            (F.schnorrNIZKValid d checkWitness) fallback
            fun r _ y _ => simEval r y) (true, word)).run ⟨table, log, count, samples⟩ =
            (fun ch => (List.ofFn ch, ⟨((y, some t), ch, some count) :: table, log,
              count + 1, samples.tail⟩)) <$> OracleComp.query (y, some t) := by
          simp only [nizkTypedSimRawStep, schnorrNIZKSimRoute, hdec, OracleComp.interpret_map,
            OracleComp.interpret_query]
          rw [StateT.run_map]
          simp [ForkingReduction.handler, StateT.run, hlook]
        simp [hrun, OracleComp.runWithAnswers_map_query]

/-- Native handler for `OracleComp RawWordSpec`. -/
private abbrev nizkNativeHandler (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (checkWitness : Bool) (banks : NIZKForkBanks) (request : Bool × List Bool) :
    StateT NIZKForkState ProbComp (List Bool) :=
  fun state => pure (F.schnorrNIZKForkStep d checkWitness banks request state)

private theorem runWithAnswers_interpret_query_bind (d : F.Desc) {m : ℕ} {S α : Type}
    (step : Bool × List Bool → StateT (NIZKTypedState F d m S)
      (OracleComp (NIZKHashSpec (F.Carrier d) (Option (F.Carrier d)) (BitString m))) (List Bool))
    (default : BitString m) (answers : List (BitString m))
    (q : Bool × List Bool) (cont : List Bool → OracleComp RawWordSpec α)
    (st st₁ : NIZKTypedState F d m S) (reply : List Bool)
    (qs₁ : List (F.Carrier d × Option (F.Carrier d)))
    (hrun₁ : OracleComp.runWithAnswers default ((step q).run st) (answers.drop st.count) =
      ((reply, st₁), qs₁))
    (hcount₁ : st₁.count = st.count + qs₁.length) :
    OracleComp.runWithAnswers default
      ((OracleComp.interpret step (OracleComp.query q >>= cont)).run st) (answers.drop st.count) =
      let r := OracleComp.runWithAnswers default
        ((OracleComp.interpret step (cont reply)).run st₁) (answers.drop st₁.count)
      (r.1, qs₁ ++ r.2) := by
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
    OracleComp.runWithAnswers_bind, hrun₁, List.drop_drop, ← hcount₁]

private theorem run_nizkNativeHandler_agree (d : F.Desc) {m : ℕ} {S : Type} (checkWitness : Bool)
    (sig : ForkingReduction.Signer (ZMod (F.order d) × F.Carrier d)
      (Option (Option (F.Carrier d) × ZMod (F.order d)))
      (F.Carrier d × Option (F.Carrier d)) (BitString m)
      (F.Carrier d × Option (F.Carrier d)) S)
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
      by change queried.reverse = queried.reverse ++
          (F.nizkTypedRunLog d checkWitness sig default answers (.pure a) st).map
            (F.encodeQuerySlot d)
         simp [nizkTypedRunLog]⟩
  | liftBind q cont n hcont ih =>
    obtain ⟨q₁, u₁, hs, hcanon₁, hsamples₁, hcount₁, hlen₁, hu₁, hlog₁⟩ :=
      hstep st queried used hcanon hsamples (by omega) (by omega) q
    generalize hrun₁ : OracleComp.runWithAnswers default
      ((F.nizkTypedSimRawStep d checkWitness sig q).run st)
      (answers.drop st.count) = run₁ at hs hcanon₁ hsamples₁ hcount₁ hlen₁
    obtain ⟨⟨reply, st₁⟩, qs₁⟩ := run₁
    dsimp only at hs hcanon₁ hsamples₁ hcount₁ hlen₁ hu₁ hlog₁
    have hrunBind := runWithAnswers_interpret_query_bind F d
      (F.nizkTypedSimRawStep d checkWitness sig) default answers q cont st st₁ reply qs₁ hrun₁
      hcount₁
    obtain ⟨q', u', heval, hcanon', hsamples', hcount', hlen', hlog'⟩ :=
      ih reply st₁ q₁ u₁ hcanon₁ hsamples₁ (by omega) (by omega)
    rcases hrun₂ : OracleComp.runWithAnswers default
      ((OracleComp.interpret (F.nizkTypedSimRawStep d checkWitness sig) (cont reply)).run st₁)
      (answers.drop st₁.count) with ⟨⟨out', st'⟩, qs'⟩
    simp only [hrun₂] at heval hcanon' hsamples' hcount' hlen' hlog' hrunBind
    refine ⟨q', u', ?_, by rw [hrunBind]; exact hcanon', by rw [hrunBind]; exact hsamples',
      by rw [hrunBind]; simp only [List.length_append]; omega,
      by rw [hrunBind]; simp only [List.length_append]; omega, ?_⟩
    · rw [hrunBind]
      have hq : (nizkNativeHandler F d checkWitness banks q).run
            (nizkNativeState F d st queried used) =
          pure (reply, nizkNativeState F d st₁ q₁ u₁) := by rw [← hs]; rfl
      simp only [interp_norm, pmf_norm, hq, heval]
    · have hlb : (F.nizkTypedRunLog d checkWitness sig default answers
            (OracleComp.query q >>= cont) st).map (F.encodeQuerySlot d) =
          (F.nizkQuerySlotOf d checkWitness q).map (F.encodeQuerySlot d) ++
            (F.nizkTypedRunLog d checkWitness sig default answers (cont reply) st₁).map
              (F.encodeQuerySlot d) := by
        change (F.nizkTypedRunLog d checkWitness sig default answers (.liftBind q cont) st).map _ =
          _
        rw [nizkTypedRunLog, hrun₁, List.map_append]
      rw [hlb, ← List.append_assoc, ← hlog₁, hlog']

private theorem nizkProveGate_eq_valid (d : F.Desc) (checkWitness : Bool) (xW : List Bool)
    (y : F.Carrier d) :
    ((!checkWitness) || (F.smul (d, ofBits xW, F.encode d (F.generator d)) == F.encode d y)) =
      F.schnorrNIZKValid d checkWitness (ofBits xW) y := by
  cases checkWitness
  · simp [schnorrNIZKValid]
  · rw [F.smul_encode]
    exact Bool.eq_iff_iff.mpr (by simp [schnorrNIZKValid, (F.encode_injective d).eq_iff])

private theorem nizkForkStep_sim_agree (d : F.Desc) {m : ℕ} {S : Type} (checkWitness : Bool)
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
    have hstep : F.schnorrNIZKForkStep d checkWitness banks q
        (nizkNativeState F d ⟨table, log, count, samples⟩ queried used) =
        ([], nizkNativeState F d ⟨table, log, count, samples⟩ queried used) := by
      rcases q with ⟨_ | _, word⟩
      · have hnone : F.decode d (if checkWitness then (Decoder.bits.pair Decoder.bits).decode word
            else ([], word)).2 = none := by
          cases hd : F.decode d (if checkWitness then (Decoder.bits.pair Decoder.bits).decode word
              else ([], word)).2 with
          | none => rfl
          | some y =>
            simp only [nizkQuerySlotOf, Bool.false_eq_true, ↓reduceIte, hd] at hslot
            split_ifs at hslot
        simp [schnorrNIZKForkStep, DecodablePrimeOrderGroupFamily.isElem, hnone]
      · have hnone : F.decodeNIZKPoint d word = none := by
          simpa [nizkQuerySlotOf, Option.isSome_eq_false_iff] using hslot
        simp [schnorrNIZKForkStep, F.isCanonNIZKPoint_eq_isSome, hnone]
    exact ⟨queried, used, hstep, hcanon, hsamples, by simp, by simp, by omega, by simp⟩
  · have hcanonT : F.isCanonNIZKPoint d word = true := by simp [F.isCanonNIZKPoint_eq_isSome, hdec]
    have hword := (F.decodeNIZKPoint_eq_some_iff d word y t).mp hdec
    have hfind := find?_nizkNativeTable F d table hcanon.1 y t
    cases hlk : @List.lookup _ _ instBEqOfDecidableEq (y, some t) table with
    | some e =>
      rw [hlk] at hlook hfind
      rw [hlook samples, hslot]
      refine ⟨⟨false, []⟩ :: queried, used + 1, ?_, hcanon, by simp [hsamples, List.tail_drop],
        by simp, by simp, le_rfl, by simp [encodeQuerySlot]⟩
      simp only [schnorrNIZKForkStep, ite_true, hcanonT, nizkNativeState]
      rw [hword, hfind]
      simp [nizkNativeEntry]
    | none =>
      rw [hlk] at hlook hfind
      rw [hlook samples, hslot]
      have hhead : (answers.drop count).headD default = answers[count] := by
        simp [List.headD_eq_head?_getD, List.head?_drop, hcount]
      refine ⟨⟨false, []⟩ :: queried, used + 1, ?_,
        ⟨fun pt v hm =>
          (List.mem_cons.mp hm).elim (fun h => (Prod.mk.inj h).1 ▸ rfl) (hcanon.1 pt v),
          hcanon.2⟩, by simp [hsamples, List.tail_drop], by simp, by simp, le_rfl,
        by simp [encodeQuerySlot]⟩
      simp only [schnorrNIZKForkStep, ite_true, hcanonT, nizkNativeState]
      rw [hword, hfind, hhead]
      simp [hansEq, hcount, nizkNativeEntry, encodeNIZKPointOpt]
  · rw [hrun samples, hslot]
    have hy := F.encode_eq_of_decode_eq_some hdec
    have hsmul : ((!checkWitness) || (F.smul (d, ofBits (if checkWitness then
        (Decoder.bits.pair Decoder.bits).decode word else ([], word)).1,
        F.encode d (F.generator d)) ==
        (if checkWitness then (Decoder.bits.pair Decoder.bits).decode word else ([], word)).2)) =
        false := by
      rw [hy, nizkProveGate_eq_valid, hv]
    refine ⟨⟨false, []⟩ :: queried, used + 1, ?_, hcanon, by simp [hsamples, List.tail_drop],
      by simp, by simp, le_rfl, by simp [encodeQuerySlot]⟩
    simp [schnorrNIZKForkStep, DecodablePrimeOrderGroupFamily.isElem, hdec, hsmul, nizkNativeState]
  · rw [hrun samples, hslot]
    have hy := F.encode_eq_of_decode_eq_some hdec
    have hsmul : ((!checkWitness) || (F.smul (d, ofBits (if checkWitness then
        (Decoder.bits.pair Decoder.bits).decode word else ([], word)).1,
        F.encode d (F.generator d)) ==
        (if checkWitness then (Decoder.bits.pair Decoder.bits).decode word else ([], word)).2)) =
        true := by
      rw [hy, nizkProveGate_eq_valid, hv]
    have hhead : samples.headD fallback = trs.getD used fallback := by
      rw [hsamples, List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
    obtain ⟨t, ht, hcommit, hch, hz⟩ := hmatch used hused y
    rcases hvEq : simEval (trs.getD used fallback) y with ⟨optT, ch, z⟩
    rw [hvEq] at ht hch hz
    dsimp only at ht hch hz
    subst ht
    rw [hhead, hvEq]
    refine ⟨⟨true, F.encode d y⟩ :: queried, used + 1, ?_,
      ⟨fun pt v hm =>
        (List.mem_cons.mp hm).elim (fun h => (Prod.mk.inj h).1 ▸ rfl) (hcanon.1 pt v),
        fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ rfl) (hcanon.2 l)⟩,
      by simp [hsamples, List.tail_drop], by simp, by simp, le_rfl, by simp [encodeQuerySlot]⟩
    simp only [schnorrNIZKForkStep, Bool.false_eq_true, ite_false,
      DecodablePrimeOrderGroupFamily.isElem, hdec, Option.isSome_some, ite_true, hsmul,
      nizkNativeState]
    rw [hy, hcommit, hch, hz]
    simp [nizkProveOut, nizkNativeEntry, encodeNIZKPointOpt, encodeNIZKPoint]

/-- Final-check agreement: `schnorrNIZKForkFinish` matches `forkIndexCode` of `validIndex`, and
whenever the typed fork succeeds (`index = some j`), matches its challenge, response scalar, and
message `u`. -/
private theorem schnorrNIZKForkFinish_agree (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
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
    have htEnc : tz.1 = F.encode d t := F.encode_eq_of_decode_eq_some htDec
    have htypedOut : F.decodeNIZKOutput d decodeOuter u (a, b) =
        (u, (some t, (ofBits tz.2 : ZMod (F.order d)))) := by
      cases decodeOuter
      · simp only [decodeNIZKOutput, Bool.false_eq_true, ite_false]
        simp only [tz, Bool.false_eq_true, ite_false] at htDec ⊢
        rw [htDec]
      · simp only [decodeNIZKOutput, ite_true]
        have hyEq := hy.1
        simp only [yW, tz, ite_true] at hyEq htDec ⊢
        rw [hyEq, F.decode_encode, htDec]
    have hfind := find?_nizkNativeTable F d st.table hcanon.1 u t
    have hlog := contains_nizkNativeLog F d st.log hcanon.2 u t
    have hver (c : BitString m) :
        (F.schnorrOptSigma d hm).verify u (some t) c (ofBits tz.2 : ZMod (F.order d)) =
          F.encodeSchnorrVerify d (F.encode d u) (F.encode d t) (List.ofFn c) tz.2 := by
      simpa [F.decode_encode, F.isElem_encode] using
        F.schnorrOptSigma_verify_decode d hm u (F.encode d t) tz.2 c
    have hpt : encProd encBits encBits (F.encode d u, F.encode d t) =
        F.encodeNIZKPoint d u t := rfl
    cases hlookup : @List.lookup _ _ instBEqOfDecidableEq (u, some t) st.table with
    | some entry =>
      obtain ⟨ch, pos⟩ := entry
      dsimp only
      rw [htypedOut]
      simp only [schnorrNIZKForkFinish, yW, tz, hy.1, htEnc, F.isElem_encode, beq_self_eq_true,
        Bool.true_and, nizkNativeState, List.length_map, hpt, hfind, hlookup, hlog,
        nizkNativeEntry, Option.map_some, Option.elim_some, ForkingReduction.finish,
        FiatShamirNIZK.check, OracleComp.runWithAnswers_pure, List.append_nil,
        ForkingReduction.verdict, decide_true, ite_self, hver]
      cases pos with
      | none => simp [forkIndexCode, OracleComp.validIndex]
      | some j =>
        simp only [Option.elim_some, ← hcount, forkIndexCode_validIndex]
        exact ⟨rfl, fun _ _ => by simp⟩
    | none =>
      have hans : answers[st.count]? = some answers[st.count] := List.getElem?_eq_getElem hlt
      have hget : (answers.map List.ofFn).getD st.count [] = List.ofFn answers[st.count] := by
        simp [List.getD_eq_getElem?_getD, hans]
      dsimp only
      rw [htypedOut]
      simp only [schnorrNIZKForkFinish, yW, tz, hy.1, htEnc, F.isElem_encode, beq_self_eq_true,
        Bool.true_and, nizkNativeState, List.length_map, hpt, hfind, hlookup, hlog,
        Option.map_none, Option.elim_none, hget, ForkingReduction.finish, FiatShamirNIZK.check,
        OracleComp.runWithAnswers_map_query, ForkingReduction.verdict, decide_true, ite_self, hver,
        List.length_append, List.length_singleton, ← hcount, forkIndexCode_validIndex]
      simp [hans]
  · have hwonFalse : ((yW == F.encode d u) && F.isElem (d, tz.1)) = false := by
      cases h1 : (yW == F.encode d u) <;> cases h2 : F.isElem (d, tz.1) <;> simp_all
    have htypedFalse (c : BitString m) :
        let (my, mt, mz) := F.decodeNIZKOutput d decodeOuter u (a, b)
        (FiatShamirNIZK.check (F.schnorrOptSigma d hm)
          (fun y => if decodeOuter then decide (y = u) else true)).accepts my mt c mz = false := by
      cases decodeOuter with
      | false =>
        have hdec : F.decode d a = none := by
          simpa [yW, tz, DecodablePrimeOrderGroupFamily.isElem, Option.isSome_eq_false_iff] using
            hwonFalse
        simp [decodeNIZKOutput, FiatShamirNIZK.check, hdec, schnorrOptSigma]
      | true =>
        simp only [decodeNIZKOutput, ite_true]
        cases hyDec : F.decode d a with
        | none => simp [FiatShamirNIZK.check, schnorrOptSigma]
        | some y =>
          by_cases hyu : y = u
          · subst hyu
            have ha := F.encode_eq_of_decode_eq_some hyDec
            have hdec : F.decode d ((Decoder.bits.pair Decoder.bits).decode b).1 = none := by
              simpa [yW, tz, ha, DecodablePrimeOrderGroupFamily.isElem, Option.isSome_eq_false_iff]
                using hwonFalse
            simp [FiatShamirNIZK.check, hdec, schnorrOptSigma]
          · simp [FiatShamirNIZK.check, hyu]
    have hidxNone :
        let ((finIdx, _), _) := OracleComp.runWithAnswers default
          (ForkingReduction.finish (FiatShamirNIZK.check (F.schnorrOptSigma d hm)
            (fun y => if decodeOuter then decide (y = u) else true))
            (F.decodeNIZKOutput d decodeOuter u (a, b), st))
          (answers.drop queries.length)
        finIdx = none := by
      rcases hdecOut : F.decodeNIZKOutput d decodeOuter u (a, b) with ⟨my, mt, mz⟩
      rw [hdecOut] at htypedFalse
      dsimp only at htypedFalse
      simp only [ForkingReduction.finish]
      cases @List.lookup _ _ instBEqOfDecidableEq
          ((FiatShamirNIZK.check (F.schnorrOptSigma d hm)
            (fun y => if decodeOuter then decide (y = u) else true)).point my mt) st.table <;>
        simp only [OracleComp.runWithAnswers_pure, OracleComp.runWithAnswers_map_query,
          ForkingReduction.verdict, htypedFalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hres0 : (F.schnorrNIZKForkFinish d decodeOuter (F.encode d u) (answers.map List.ofFn)
        ((a, b), nizkNativeState F d st queried used)).index = 0 := by
      simp only [schnorrNIZKForkFinish, yW, tz, hwonFalse, Bool.false_and, Bool.false_eq_true,
        ite_false]
    dsimp only at hidxNone ⊢
    simp only [hres0, hidxNone, OracleComp.validIndex, forkIndexCode]
    exact ⟨rfl, fun _ h => by simp at h⟩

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
  have hR : IsQueryBounded rawProg B :=
    isQueryBounded_savedWordReplay machine _ (fun _ _ => IsCostBounded.query _) c e keyC keyD n
      (F.encode d u) coins
  let st₀ : NIZKTypedState F d m src.Coins := ⟨[], [], 0, trs⟩
  let valid : ZMod (F.order d) → F.Carrier d → Bool := F.schnorrNIZKValid d checkWitness
  obtain ⟨q', u', heval, hcanon, -, hcount, hlen, hlog⟩ := run_nizkNativeHandler_agree F d
    checkWitness (simSigner src valid) banks trs (List.ofFn answers) default B
    (fun st queried used hcanon hsamples hused hcount q =>
      nizkForkStep_sim_agree F d checkWitness src.eval src.coins.support_nonempty.some banks trs
        (List.ofFn answers) default B hansEq hmatch st queried used hcanon hsamples hused
        hcount q)
    hR st₀ [] 0 ⟨by simp [st₀], by simp [st₀]⟩ (by simp [st₀]) (by omega) (by simp [st₀, B])
  generalize hrun : OracleComp.runWithAnswers default
    ((OracleComp.interpret (F.nizkTypedSimRawStep d checkWitness (simSigner src valid)) rawProg).run
      st₀)
    ((List.ofFn answers).drop st₀.count) = run at heval hcanon hcount hlen
  obtain ⟨⟨out, st⟩, qs⟩ := run
  dsimp only at hcanon hlen
  simp only [st₀, List.drop_zero] at hrun
  simp only [st₀, Nat.zero_add] at hcount
  have hforge : (OracleComp.interpret (ForkingReduction.handler (simSigner src valid))
      ((F.schnorrNIZKSimProver machine c e keyC keyD n d m decodeOuter checkWitness u).prove
        coins)).run st₀ =
      Prod.map (F.decodeNIZKOutput d decodeOuter u) id <$>
        (OracleComp.interpret (F.nizkTypedSimRawStep d checkWitness (simSigner src valid))
          rawProg).run st₀ := by
    simp only [schnorrNIZKSimProver, rawProg]
    rw [savedWordReplay_eq_interpret, OracleComp.interpret_map, OracleComp.interpret_interpret,
      StateT.run_map]
    rfl
  have hfin := schnorrNIZKForkFinish_agree F d hm decodeOuter u (List.ofFn answers)
    default out st q' u' qs hcanon hcount (by rw [List.length_ofFn]; omega)
  rw [List.length_ofFn] at hfin
  refine ⟨F.schnorrNIZKForkFinish d decodeOuter (F.encode d u) ((List.ofFn answers).map List.ofFn)
    (out, nizkNativeState F d st q' u'), ?_, ?_, ?_, ?_⟩
  · simp only [schnorrNIZKForkPass, schnorrNIZKForkRun, interpret_sumHandler_savedWordReplay,
      ProbComp.eval_map, hansEq]
    change (ProbComp.eval ((OracleComp.interpret (nizkNativeHandler F d checkWitness banks)
      rawProg).run (nizkNativeState F d st₀ [] 0))).map _ = _
    rw [heval, PMF.pure_map]
  · simp only [simForkingProg, ForkingReduction.program, OracleComp.runWithAnswers_bind]
    rw [hforge, OracleComp.runWithAnswers_map, hrun]
    exact hfin.1
  · simpa [schnorrNIZKForkFinish, nizkNativeState] using hlog
  · simp only [simForkingProg, ForkingReduction.program, OracleComp.runWithAnswers_bind]
    rw [hforge, OracleComp.runWithAnswers_map, hrun]
    exact hfin.2

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
