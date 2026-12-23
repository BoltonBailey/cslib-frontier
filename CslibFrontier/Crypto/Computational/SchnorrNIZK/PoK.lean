/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.SingleOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Schnorr NIZK Proof of Knowledge and Random-Key Unforgeability in the Random Oracle Model

This module certifies plain random-oracle Fiat-Shamir NIZK extraction for bit-encoded Schnorr over
`PrimeOrderGroupFamily`, bridging `FiatShamirNIZK` (`FiatShamirNIZK.lean`) to native uniform
strict-PPT two-pass extractors (`schnorrNIZKPokExtractor` returning `Option (List Bool)`, and its
`List Bool` discrete-logarithm wrapper `schnorrNIZKPokForkingAdversary`).

It separates two distinct security properties:

1. **Unconditional per-statement proof-of-knowledge extraction** (`wordNIZKPokGameOn`,
   `wordNIZKExtractGame`, `schnorrNIZKPokExtractor`, `isPPTOn_schnorrNIZKPokExtractor`,
   `succProbability_wordNIZKPokGameOn_bound`, `exists_schnorrNIZKPokExtractor`): for every
   group-description-aware single-channel uniform oracle-PPT prover (`IsOraclePPTOn
   F.encDiscreteLogInput (encProd encBits encBits)`), every group description `d` within a
   polynomial description-length cap with `2 ^ width n ≤ F.order d`, and every fixed canonical
   statement `u : F.Carrier d`, the uniform strict-PPT extractor extracts a discrete logarithm of
   `u` with `ε ≤ (Q n + 1) / 2 ^ width n + √((Q n + 1) * ε')`. No hardness assumption or key
   averaging is used, and `Option (List Bool)` distinguishes fork failure (`none`) from witness `0`
   (`some []`).
2. **Random-key direct-attack unforgeability under `DiscreteLog`** (`wordNIZKPokGame`,
   `schnorrNIZKPokForkingAdversary`, `isPPTOn_schnorrNIZKPokForkingAdversary`,
   `discreteLogGame_schnorrNIZKPokForkingAdversary`, `succProbability_wordNIZKPokGame_bound`,
   `DiscreteLog.negligible_wordNIZKPokGame`): sampling `d ← setup n` and a fresh key pair
   `(pk, _) ← schnorrSigKeyGen n d` and passing `(d, pk)` to the prover, every uniform oracle-PPT
   `d`-aware prover succeeds with negligible probability under `F.DiscreteLog setup`.

Because the plain proof-of-knowledge experiment (`FiatShamirNIZK.plainSigner`) makes no proving
queries, the native extractors need no simulated transcripts and reuse the guarded saved-coin pass
`schnorrForkRun`, final resolver `schnorrForkResolve`, and `Option` extraction step
`schnorrForkOption` (`SchnorrSignature.ForkPass`). Arbitrary
query bitstrings `w : List Bool` from a native `d`-aware prover
`ℕ → F.Desc × List Bool → FunctionOracleComp Unit (List Bool × List Bool)` are embedded injectively
into the `List Bool × (Bool × List Bool)` query space of `FiatShamirNIZK` via `parseHashWord`.

This certification is instance-scoped to Schnorr over `PrimeOrderGroupFamily`, canonical statements
`F.encode d u` (malformed words outside `Set.range (F.encode d)` are not rejected by
`encodeSchnorrVerify`), and uniform oracle-PPT single-channel `d`-aware word provers without
auxiliary input; non-Schnorr protocols, adaptive prover-chosen statements over non-decodable group
families, and auxiliary-input extraction remain open (`#5293`), while witness-free adaptive
simulation-extractability (`schnorrNativeNIZKSimExtGameOn`, `schnorrNativeNIZKSimExtGame`) and
witness-gated real-prove extraction (`schnorrNativeNIZKRealExtGameOn`,
`schnorrNativeNIZKRealExtGame`) over `DecodablePrimeOrderGroupFamily` are certified in
`CslibFrontier.Crypto.Computational.SchnorrNIZK.Security`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.parseHashWord`: injective parser routing canonical
  pair-encoded `(y, t)` words to `(y, (true, t))` and malformed words to `([], (false, w))`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKWordSigma`: word-level Schnorr Sigma protocol
  for `FiatShamirNIZK` over `List Bool` statements and `(Bool × List Bool)` commitments.
* `Cslib.Crypto.PrimeOrderGroupFamily.wordNIZKHashHandler`: stateful lazy random-oracle handler
  answering raw bitstring queries with uniform `m`-bit challenges.
* `Cslib.Crypto.PrimeOrderGroupFamily.wordNIZKPokGameOn`: per-statement native word-level Schnorr
  NIZK proof-of-knowledge experiment on a fixed `(d, pk)` for a `d`-aware prover.
* `Cslib.Crypto.PrimeOrderGroupFamily.wordNIZKExtractGame`: per-statement extraction verification
  game for an `Option (List Bool)` witness extractor on `(d, u)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.wordNIZKPokGame`: random-key direct-attack unforgeability
  experiment drawing `d ← setup` and `(pk, _) ← schnorrSigKeyGen n d` and running
  `wordNIZKPokGameOn`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKPokExtractor`: uniform strict-PPT two-pass
  `Option (List Bool)` discrete-logarithm extractor for `d`-aware single-channel Schnorr NIZK
  provers.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKPokForkingAdversary`: `List Bool` discrete-log
  adversary wrapper around `schnorrNIZKPokExtractor`.
* `Cslib.Crypto.PrimeOrderGroupFamily.savedNIZKProver`: saved-coin `NIZKProver` adapter of a
  `d`-aware single-channel `MultiTapePTM` for `FiatShamirNIZK`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.parseHashWord_encProd`,
  `Cslib.Crypto.PrimeOrderGroupFamily.parseHashWord_injective`: canonical pair parsing and
  injectivity of `parseHashWord`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKWordSigma_specialSound_encode`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKWordSigma_specialSoundOn`: per-statement and
  random-key special soundness of `schnorrNIZKWordSigma`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_schnorrNIZKPokExtractor`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_schnorrNIZKPokForkingAdversary`: strict PPT
  certificates for `schnorrNIZKPokExtractor` and `schnorrNIZKPokForkingAdversary`.
* `Cslib.Crypto.PrimeOrderGroupFamily.map_eval_schnorrNIZKPokExtractor`,
  `Cslib.Crypto.PrimeOrderGroupFamily.map_eval_schnorrNIZKPokForkingAdversary`: exact pointwise
  per-statement output laws of `schnorrNIZKPokExtractor` and `schnorrNIZKPokForkingAdversary`.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_wordNIZKPokGameOn_bound`,
  `Cslib.Crypto.PrimeOrderGroupFamily.exists_schnorrNIZKPokExtractor`: unconditional per-statement
  ROM proof-of-knowledge extraction bounds for every canonical statement `u : F.Carrier d`.
* `Cslib.Crypto.PrimeOrderGroupFamily.discreteLogGame_schnorrNIZKPokForkingAdversary`: exact
  equality between `discreteLogGame` of `schnorrNIZKPokForkingAdversary` and `oneWayGame` of
  `fiatShamirNIZKExtract`.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_wordNIZKPokGame_bound`: concrete
  random-key direct-attack unforgeability bound for `wordNIZKPokGame` over arbitrary setups.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.negligible_wordNIZKPokGame`: discrete-log
  hardness on `setup` implies negligible random-key success in `wordNIZKPokGame` for every
  uniform oracle-PPT `d`-aware word prover.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.6.1 and 20.3.3–20.3.4.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986].
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Protocols.ROMSignature
  OracleComp
open scoped ENNReal NNReal

/-! ### Injective hash word parser and word NIZK Sigma protocol -/

/-- Parse a raw random-oracle query word `w` into `(y, (true, t))` when `w` is a canonical
pair encoding of `(y, t)`, and into `([], (false, w))` otherwise. -/
@[expose] def parseHashWord (w : List Bool) : List Bool × (Bool × List Bool) :=
  let yt := (Decoder.bits.pair Decoder.bits).decode w
  if encProd encBits encBits yt == w then (yt.fst, (true, yt.snd)) else ([], (false, w))

/-- Map `(y, (true, t))` back to the canonical pair encoding and malformed tags to the payload. -/
private def unparseHashWord : List Bool × (Bool × List Bool) → List Bool
  | (y, (tag, t)) => if tag then encProd encBits encBits (y, t) else t

private theorem unparseHashWord_parseHashWord (w : List Bool) :
    unparseHashWord (parseHashWord w) = w := by
  dsimp only [parseHashWord]
  split
  · rename_i h
    simpa only [unparseHashWord, ↓reduceIte] using beq_iff_eq.mp h
  · rfl

/-- Canonical pair encodings `(y, t)` parse to `(y, (true, t))`. -/
theorem parseHashWord_encProd (y t : List Bool) :
    parseHashWord (encProd encBits encBits (y, t)) = (y, (true, t)) := by
  have hdec :
      (Decoder.bits.pair Decoder.bits).decode (encProd encBits encBits (y, t)) = (y, t) :=
    (Decoder.bits.pair Decoder.bits).decode_enc (y, t)
  simp only [parseHashWord, hdec, beq_self_eq_true, ↓reduceIte]

/-- `parseHashWord` is injective on all raw query words. -/
theorem parseHashWord_injective : Function.Injective parseHashWord := by
  intro w₁ w₂ h
  have h' := congrArg unparseHashWord h
  rwa [unparseHashWord_parseHashWord, unparseHashWord_parseHashWord] at h'

variable (F : PrimeOrderGroupFamily)

/-- Word-level Schnorr Sigma protocol whose commitments carry a canonical well-formedness tag,
matching `parseHashWord` on valid `(pk, t)` queries and rejecting malformed tags. -/
@[expose] noncomputable def schnorrNIZKWordSigma (d : F.Desc) (m : ℕ) :
    SigmaProtocol (ZMod (F.order d)) (List Bool) (Bool × List Bool) (BitString m)
      (List Bool) where
  State := (F.schnorrWordSigma d m).State
  commit x _ := ((F.schnorrWordSigma d m).commit x 0).map fun p => ((true, p.fst), p.snd)
  respond x _ st c := (F.schnorrWordSigma d m).respond x 0 st c
  verify y t c z := t.fst && F.encodeSchnorrVerify d y t.snd (List.ofFn c) z

/-- At every canonical encoded statement `F.encode d u`, `schnorrNIZKWordSigma` satisfies special
soundness with `schnorrWordExtract` whenever `2 ^ m ≤ F.order d`. -/
theorem schnorrNIZKWordSigma_specialSound_encode (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (u : F.Carrier d) (t : Bool × List Bool) (c₁ : BitString m) (z₁ : List Bool)
    (c₂ : BitString m) (z₂ : List Bool) (hc : c₁ ≠ c₂)
    (hv₁ : (F.schnorrNIZKWordSigma d m).Accepts (F.encode d u) t c₁ z₁)
    (hv₂ : (F.schnorrNIZKWordSigma d m).Accepts (F.encode d u) t c₂ z₂) :
    F.schnorrWordExtract d 0 [] c₁ z₁ c₂ z₂ • F.generator d = u := by
  simp only [SigmaProtocol.Accepts, schnorrNIZKWordSigma, Bool.and_eq_true] at hv₁ hv₂
  exact F.schnorrWordSigma_specialSoundness d hm u t.snd c₁ z₁ c₂ z₂ hc hv₁.2 hv₂.2

/-- `schnorrNIZKWordSigma` satisfies special soundness on the ideal discrete-log key
distribution with the existing `schnorrWordExtract` extractor. -/
theorem schnorrNIZKWordSigma_specialSoundOn (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.schnorrNIZKWordSigma d m).SpecialSoundOn
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun α =>
        (α, F.encode d (α • F.generator d)))
      (fun α y => F.encode d (α • F.generator d) = y)
      (fun _ _ c z c' z' => F.schnorrWordExtract d 0 [] c z c' z') := by
  intro key hkey t c₁ z₁ c₂ z₂ hc hv₁ hv₂
  simp only [PMF.mem_support_map_iff] at hkey
  obtain ⟨α, -, hkey_eq⟩ := hkey
  rw [← hkey_eq] at hv₁ hv₂ ⊢
  exact congrArg (F.encode d)
    (F.schnorrNIZKWordSigma_specialSound_encode d hm (α • F.generator d) t c₁ z₁ c₂ z₂ hc hv₁ hv₂)

/-! ### Native word NIZK proof-of-knowledge and random-key games -/

/-- Stateful lazy random-oracle handler answering raw bitstring queries with uniform `m`-bit
challenge words. -/
@[expose] noncomputable def wordNIZKHashHandler (m : ℕ) :
    Unit × List Bool → StateT (List (List Bool × BitString m)) PMF (List Bool) :=
  fun q st => (ROMSignature.oracle (BitString m) q.snd st).map (Prod.map List.ofFn id)

/-- Per-statement native word-level Schnorr NIZK proof-of-knowledge game at group description `d`,
challenge width `m`, and fixed statement word `pk`: run the `d`-aware word prover on `(d, pk)`
against `wordNIZKHashHandler m`, and verify at `encProd encBits encBits (pk, commit)`. Matches
`FiatShamirNIZK.fiatShamirNIZKPokGame`. -/
@[expose] noncomputable def wordNIZKPokGameOn (d : F.Desc) (m : ℕ) (pk : List Bool)
    (prover : F.Desc × List Bool → FunctionOracleComp Unit (List Bool × List Bool)) : Game := do
  let ((commit, resp), cache) ← ProbOracleComp.runWith (wordNIZKHashHandler m) (prover (d, pk)) []
  let (vc, _) ←
    (ROMSignature.oracle (BitString m) (encProd encBits encBits (pk, commit))).run cache
  return F.encodeSchnorrVerify d pk commit (List.ofFn vc) resp

/-- Per-statement discrete-logarithm extraction game for an `Option (List Bool)` witness extractor
at group description `d` and statement `u : F.Carrier d`: returns `false` on `none` (distinguishing
extraction failure from witness `0`) and tests `(ofBits w : ZMod (F.order d)) • F.generator d = u`
on `some w`. -/
@[expose] noncomputable def wordNIZKExtractGame (d : F.Desc) (u : F.Carrier d)
    (ext : ProbComp (Option (List Bool))) : Game := do
  let res ← ProbComp.eval ext
  return match res with
    | none => false
    | some w => decide ((ofBits w : ZMod (F.order d)) • F.generator d = u)

/-- Random-key direct-attack unforgeability game for native word-level Schnorr NIZK at security
parameter `n`, group-description setup law `setup`, and challenge width `m`: draw `d ← setup` and a
fresh key pair `(pk, _) ← schnorrSigKeyGen n d`, and run `wordNIZKPokGameOn d m pk prover`. Because
the statement is sampled freshly at random rather than fixed adversarially, negligible success in
this game expresses random-key direct-attack unforgeability under `DiscreteLog` rather than
per-statement or adaptive proof of knowledge (see `wordNIZKPokGameOn` and
`exists_schnorrNIZKPokExtractor`). -/
@[expose] noncomputable def wordNIZKPokGame (n : ℕ) (setup : PMF F.Desc) (m : ℕ)
    (prover : F.Desc × List Bool → FunctionOracleComp Unit (List Bool × List Bool)) : Game := do
  let d ← setup
  let (pk, _) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  F.wordNIZKPokGameOn d m pk prover

/-! ### Native NIZK pass, `Option` extractor, and two-pass forking adversary -/

/-- One native pass of the Schnorr NIZK forking extractor: forward `(d, pk)` as
`encProd F.encDesc encBits (d, input.publicKey)` into the guarded saved-coin replay
`schnorrForkRun`, then resolve `(pk, t)` via `schnorrForkResolve`. -/
private noncomputable def schnorrNIZKPokPass {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ) (d : F.Desc)
    (input : SchnorrForkPassInput) : ProbComp (ℕ × List Bool × List Bool) :=
  (fun ((t, z), state) =>
      F.schnorrForkResolve d input.publicKey input.banks.answers
        (encProd encBits encBits (input.publicKey, t)) t z true state) <$>
    schnorrForkRun (machine.singleOracle true) c e keyC keyD
      ⟨input.secParam, encProd F.encDesc encBits (d, input.publicKey), input.tape, input.banks⟩

private theorem isPPTOn_schnorrNIZKPokPass {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encSchnorrForkPassInput) (encProd encUnary (encProd encBits encBits))
      (fun (d, input) => F.schnorrNIZKPokPass machine c e keyC keyD d input) := by
  have hrun := isPPTOn_schnorrForkRun (machine.singleOracle true) c e keyC keyD
  have hres := F.computableInPolyTime_schnorrForkResolve
  have _ : ComputableInPolyTime (fun q : F.Desc × List Bool => encProd F.encDesc encBits q)
      (encProd F.encDesc encBits) encBits :=
    (ComputableInPolyTime.id' (encIn := encProd F.encDesc encBits)).of_enc_eq fun _ => rfl
  unfold schnorrNIZKPokPass
  realize_ppt

/-- **The native two-pass NIZK proof-of-knowledge extractor** returning `Option (List Bool)`:
sample the saved coin tape and two banks of `B + 1` uniform `width n`-bit challenges (with empty
simulated transcript banks), run `schnorrNIZKPokPass` twice with spliced answers after the first
pass's named query, and apply `schnorrForkOption` so fork failure (`none`) is distinguished from
witness `0` (`some []`). -/
noncomputable def schnorrNIZKPokExtractor {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (Option (List Bool)) := do
  let (d, pk) := input
  let budget := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList budget
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let first ← F.schnorrNIZKPokPass machine c e keyC keyD d ⟨n, pk, tape, ⟨[], answers⟩⟩
  let second ← F.schnorrNIZKPokPass machine c e keyC keyD d
    ⟨n, pk, tape, ⟨[], answers.take (first.fst - 1) ++ answers'.drop (first.fst - 1)⟩⟩
  return F.schnorrForkOption d answers answers' first second

/-- **`schnorrNIZKPokExtractor` is uniform strict PPT** whenever `width` is computable in
polynomial time. -/
theorem isPPTOn_schnorrNIZKPokExtractor {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput (encOption encBits)
      (fun input => F.schnorrNIZKPokExtractor machine c e keyC keyD width
        input.fst input.snd) := by
  have hpass := F.isPPTOn_schnorrNIZKPokPass machine c e keyC keyD
  have hout := F.computableInPolyTime_schnorrForkOption
  unfold schnorrNIZKPokExtractor encDiscreteLogInput
  realize_ppt

/-- **The native two-pass NIZK forking adversary** for discrete logarithms: runs
`schnorrNIZKPokExtractor` and falls back to `[]` on `none`. -/
noncomputable def schnorrNIZKPokForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  (fun opt => opt.getD []) <$> F.schnorrNIZKPokExtractor machine c e keyC keyD width n input

/-- **`schnorrNIZKPokForkingAdversary` is uniform strict PPT** whenever `width` is computable in
polynomial time. -/
theorem isPPTOn_schnorrNIZKPokForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input => F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width
        input.fst input.snd) :=
  (F.isPPTOn_schnorrNIZKPokExtractor machine c e keyC keyD hwidth).map (by fun_prop)

/-! ### Saved-coin NIZK prover adapter -/

/-- Saved-coin explicit-coins `NIZKProver` built from a `d`-aware single-channel `MultiTapePTM` via
`savedWordReplay (machine.singleOracle true)` on `encProd F.encDesc encBits (d, y)`, translating
each raw word query `w` via `parseHashWord` into `NIZKHashSpec` and returning `((true, t), z)`. -/
@[expose] noncomputable def savedNIZKProver {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (c e keyC keyD : ℕ) (d : F.Desc) (m n : ℕ) :
    NIZKProver (List Bool) (Bool × List Bool) (BitString m) (List Bool) where
  Coins := List Bool
  coins := BitString.uniformList (savedCoinBudget c e keyC keyD n)
  prove y tape :=
    (fun prf : List Bool × List Bool => ((true, prf.fst), prf.snd)) <$>
      savedWordReplay (machine.singleOracle true)
        (fun _ w => List.ofFn <$>
          OracleComp.query (spec := NIZKHashSpec (List Bool) (Bool × List Bool) (BitString m))
            (parseHashWord w))
        c e keyC keyD (n, encProd F.encDesc encBits (d, y), tape)

private theorem isQueryBounded_savedNIZKProver {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (c e keyC keyD : ℕ) (d : F.Desc) (m n : ℕ) (y : List Bool) (coins : List Bool) :
    IsQueryBounded ((F.savedNIZKProver machine c e keyC keyD d m n).prove y coins)
      (savedCoinBudget c e keyC keyD n) := by
  dsimp only [savedNIZKProver]
  refine (isCostBounded_map_iff _ _ _).mpr ?_
  exact isQueryBounded_savedWordReplay (machine.singleOracle true)
    (fun _ w => List.ofFn <$>
      OracleComp.query (spec := NIZKHashSpec (List Bool) (Bool × List Bool) (BitString m))
        (parseHashWord w))
    (fun _ _ => (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)) c e keyC keyD n
    (encProd F.encDesc encBits (d, y)) coins

/-! ### Agreement of one native pass with `FiatShamirNIZK.plainForkingProg` -/

section Agreement

open OracleComp FiatShamirNIZK

private abbrev TypedNIZKState (m : ℕ) :=
  ForkingReduction.State (List Bool × (Bool × List Bool)) (BitString m)
    (List Bool × (Bool × List Bool)) Unit

private def nizkPositionTag : Option ℕ → ℕ
  | none => 0
  | some i => i + 1

private def nizkNativeEntry {m : ℕ} :
    (List Bool × (Bool × List Bool)) × BitString m × Option ℕ → SchnorrForkEntry
  | (yt, c, position) => ⟨unparseHashWord yt, List.ofFn c, nizkPositionTag position⟩

private def nizkNativeState {m : ℕ} (st : TypedNIZKState m) (used : ℕ) : SchnorrForkState :=
  ⟨st.table.map nizkNativeEntry, [], st.count, used⟩

private def CanonicalNIZKTable {m : ℕ}
    (table : List ((List Bool × (Bool × List Bool)) × BitString m × Option ℕ)) : Prop :=
  ∀ e ∈ table, ∃ w, parseHashWord w = e.fst

private abbrev SingleRawSpec : OracleSpec (List Bool) := fun _ => List Bool

private noncomputable def rawNIZKReplay {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (input : ℕ × List Bool × List Bool) : OracleComp SingleRawSpec (List Bool × List Bool) :=
  savedWordReplay (machine.singleOracle true)
    (fun _ word => OracleComp.query (spec := SingleRawSpec) word) c e keyC keyD input

private theorem savedWordReplay_singleOracle_eq_interpret {k : ℕ} {Control Query : Type}
    {spec : OracleSpec Query} (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (query : Bool → List Bool → OracleComp spec (List Bool)) (c e keyC keyD : ℕ)
    (input : ℕ × List Bool × List Bool) :
    savedWordReplay (machine.singleOracle true) query c e keyC keyD input =
      OracleComp.interpret (fun word : List Bool => query true word)
        (rawNIZKReplay machine c e keyC keyD input) := by
  rcases input with ⟨n, pk, tape⟩
  simp only [rawNIZKReplay, savedWordReplay, savedRawWordReplay]
  split <;> simp [_root_.Turing.MultiTapePTM.runCoins_singleOracle,
    OracleComp.interpret_map, _root_.Turing.MultiTapePTM.interpret_runCoins,
    OracleComp.interpret_query]

private noncomputable def typedNIZKRawStep {m : ℕ} (word : List Bool) :
    StateT (TypedNIZKState m)
      (OracleComp (NIZKHashSpec (List Bool) (Bool × List Bool) (BitString m))) (List Bool) :=
  List.ofFn <$>
    ForkingReduction.handler (FiatShamirNIZK.plainSigner (Z := List Bool))
      (Sum.inr (parseHashWord word))

private theorem find?_nizkNativeTable {m : ℕ}
    (table : List ((List Bool × (Bool × List Bool)) × BitString m × Option ℕ))
    (hc : CanonicalNIZKTable table) (w : List Bool) :
    (table.map nizkNativeEntry).find? (fun entry => entry.point == w) =
      (@List.lookup _ _ instBEqOfDecidableEq (parseHashWord w) table).map
        fun (c, position) => nizkNativeEntry (parseHashWord w, c, position) := by
  induction table with
  | nil => rfl
  | cons entry table ih =>
    obtain ⟨yt, c, position⟩ := entry
    obtain ⟨w₀, rfl⟩ := hc _ List.mem_cons_self
    have hc' : CanonicalNIZKTable table := fun e he => hc e (List.mem_cons_of_mem _ he)
    by_cases hw : w₀ = w
    · subst hw
      simp [nizkNativeEntry, unparseHashWord_parseHashWord]
    · have hne : @BEq.beq _ instBEqOfDecidableEq (parseHashWord w) (parseHashWord w₀) = false := by
        simpa only [beq_eq_false_iff_ne] using fun h => hw (parseHashWord_injective h).symm
      simp [nizkNativeEntry, unparseHashWord_parseHashWord, List.lookup_cons, hw, hne, ih hc']

private theorem schnorrForkStep_nizkNativeState {m : ℕ} (answers : List (BitString m))
    (default : BitString m) (st : TypedNIZKState m) (used : ℕ)
    (hc : CanonicalNIZKTable st.table) (hsamples : st.samples = [])
    (hcount : st.count < answers.length) (word : List Bool) :
    let run := runWithAnswers default ((typedNIZKRawStep word).run st) (answers.drop st.count)
    schnorrForkStep ⟨[], answers.map List.ofFn⟩ (true, word) (nizkNativeState st used) =
      (run.1.1, nizkNativeState run.1.2 (used + 1)) ∧
      CanonicalNIZKTable run.1.2.table ∧ run.1.2.samples = [] ∧
      run.1.2.count = st.count + run.2.length ∧ run.2.length ≤ 1 := by
  obtain ⟨answer, hanswer⟩ : ∃ answer, answers[st.count]? = some answer :=
    ⟨answers[st.count], List.getElem?_eq_getElem hcount⟩
  have hnext : (answers.drop st.count).headD default = answer := by
    rw [List.headD_eq_head?_getD, List.head?_drop, hanswer, Option.getD_some]
  simp only [typedNIZKRawStep, StateT.run_map, runWithAnswers_map]
  have hfind := find?_nizkNativeTable st.table hc word
  cases hlookup : @List.lookup _ _ instBEqOfDecidableEq (parseHashWord word) st.table with
  | some entry =>
    obtain ⟨c', position⟩ := entry
    have hrun : (ForkingReduction.handler (FiatShamirNIZK.plainSigner (Z := List Bool))
        (Sum.inr (parseHashWord word))).run st =
        pure (c', { st with samples := st.samples.tail }) := by
      simp only [ForkingReduction.handler, StateT.run, hlookup]
    rw [hrun, runWithAnswers_pure]
    refine ⟨?_, hc, by simp [hsamples], by simp, by simp⟩
    rw [hlookup] at hfind
    simp only [schnorrForkStep, ite_true, nizkNativeState, hfind, Option.map_some, nizkNativeEntry]
  | none =>
    have hrun : (ForkingReduction.handler (FiatShamirNIZK.plainSigner (Z := List Bool))
        (Sum.inr (parseHashWord word))).run st =
        (fun c => (c, ⟨(parseHashWord word, c, some st.count) :: st.table, st.log,
          st.count + 1, st.samples.tail⟩)) <$> OracleComp.query (parseHashWord word) := by
      simp only [ForkingReduction.handler, StateT.run, hlookup]
    rw [hrun, runWithAnswers_map_query, hnext]
    refine ⟨?_, ?_, by simp [hsamples], by simp, by simp⟩
    · rw [hlookup] at hfind
      have hget : (answers.map List.ofFn)[st.count]? = some (List.ofFn answer) := by
        rw [List.getElem?_map, hanswer]
        rfl
      simp only [schnorrForkStep, ite_true, nizkNativeState, hfind, Option.map_none, hget,
        List.map_cons, nizkNativeEntry, nizkPositionTag, unparseHashWord_parseHashWord]
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨word, rfl⟩
      · exact hc e he

private abbrev nizkNativeHandler (answers : List (List Bool)) (word : List Bool) :
    StateT SchnorrForkState ProbComp (List Bool) :=
  fun state => pure (schnorrForkStep ⟨[], answers⟩ (true, word) state)

private theorem run_nizkNativeHandler {m : ℕ} (answers : List (BitString m))
    (default : BitString m) {α : Type} {program : OracleComp SingleRawSpec α} {k : ℕ}
    (hk : IsQueryBounded program k) (st : TypedNIZKState m) (used : ℕ)
    (hc : CanonicalNIZKTable st.table) (hsamples : st.samples = [])
    (hcount : st.count + k ≤ answers.length) :
    let run := runWithAnswers default ((interpret typedNIZKRawStep program).run st)
      (answers.drop st.count)
    ∃ used', ProbComp.eval ((interpret (nizkNativeHandler (answers.map List.ofFn)) program).run
        (nizkNativeState st used)) = PMF.pure (run.1.1, nizkNativeState run.1.2 used') ∧
      CanonicalNIZKTable run.1.2.table ∧ run.1.2.samples = [] ∧
      run.1.2.count = st.count + run.2.length ∧ run.2.length ≤ k := by
  induction hk generalizing st used with
  | pure a n =>
    refine ⟨used, ?_, hc, hsamples, by simp, by simp⟩
    simp [ProbComp.eval_pure]
  | liftBind q cont n hcont ih =>
    obtain ⟨hstep, hc₁, hsamples₁, hcount₁, hlen₁⟩ :=
      schnorrForkStep_nizkNativeState answers default st used hc hsamples (by omega) q
    generalize hrun₁ : runWithAnswers default ((typedNIZKRawStep q).run st)
      (answers.drop st.count) = run₁ at hstep hc₁ hsamples₁ hcount₁ hlen₁
    obtain ⟨⟨reply, st₁⟩, queries₁⟩ := run₁
    dsimp only at hstep hc₁ hsamples₁ hcount₁ hlen₁
    obtain ⟨used', heval, hc', hsamples', hcount', hlen'⟩ :=
      ih reply st₁ (used + 1) hc₁ hsamples₁ (by omega)
    refine ⟨used', ?_, ?_, ?_, ?_, ?_⟩
    · have hq : (nizkNativeHandler (answers.map List.ofFn) q).run
          (nizkNativeState st used) = pure (reply, nizkNativeState st₁ (used + 1)) := by
        rw [← hstep]; rfl
      simp only [interp_norm, pmf_norm, hq, heval, runWithAnswers_bind, hrun₁, List.drop_drop,
        hcount₁]
    · simpa only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁] using hc'
    · simpa only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁] using hsamples'
    · simp only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁, hcount']; omega
    · simp only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁]; omega

private theorem run_interpret_handler_nizkProver {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (d : F.Desc) (m n : ℕ) (pk coins : List Bool) (st : TypedNIZKState m) :
    (interpret (ForkingReduction.handler (FiatShamirNIZK.plainSigner (Z := List Bool)))
      (liftPlainProve pk ((F.savedNIZKProver machine c e keyC keyD d m n).prove pk coins))).run st =
      Prod.map (fun prf : List Bool × List Bool => (pk, ((true, prf.fst), prf.snd))) id <$>
        (interpret typedNIZKRawStep
          (rawNIZKReplay machine c e keyC keyD
            (n, encProd F.encDesc encBits (d, pk), coins))).run st := by
  simp only [savedNIZKProver, liftPlainProve]
  rw [savedWordReplay_singleOracle_eq_interpret machine _ c e keyC keyD
      (n, encProd F.encDesc encBits (d, pk), coins),
    OracleComp.interpret_map, OracleComp.interpret_map]
  simp only [OracleComp.interpret_interpret, OracleComp.interpret_map,
    OracleComp.interpret_query, StateT.run_map, Functor.map_map]
  rfl

private theorem schnorrForkResolve_nizkNativeState (d : F.Desc) {m : ℕ}
    (pk : List Bool) (answers : List (BitString m))
    (default : BitString m) (t z : List Bool) (st : TypedNIZKState m) (used : ℕ)
    (queries : List (List Bool × (Bool × List Bool))) (hc : CanonicalNIZKTable st.table)
    (hlog : st.log = []) (hcount : st.count = queries.length) (hlt : st.count < answers.length) :
    let chk := FiatShamirNIZK.check (F.schnorrNIZKWordSigma d m) (fun y' => decide (y' = pk))
    let fin := runWithAnswers default
      (ForkingReduction.finish chk ((pk, ((true, t), z)), st)) (answers.drop queries.length)
    F.schnorrForkResolve d pk (answers.map List.ofFn) (encProd encBits encBits (pk, t)) t z true
        (nizkNativeState st used) =
      (forkIndexCode (validIndex answers.length (queries ++ fin.2).length fin.1.1),
        List.ofFn fin.1.2.challenge, fin.1.2.response) := by
  have hpoint : parseHashWord (encProd encBits encBits (pk, t)) = (pk, (true, t)) :=
    parseHashWord_encProd pk t
  have hfind := find?_nizkNativeTable st.table hc (encProd encBits encBits (pk, t))
  rw [hpoint] at hfind
  simp only [schnorrForkResolve, nizkNativeState, Bool.and_true]
  cases hlookup : @List.lookup _ _ instBEqOfDecidableEq (pk, (true, t)) st.table with
  | some entry =>
    obtain ⟨ch, position⟩ := entry
    rw [hlookup] at hfind
    have hrun : ForkingReduction.finish (FiatShamirNIZK.check (F.schnorrNIZKWordSigma d m)
        (fun y' => decide (y' = pk))) ((pk, (true, t), z), st) =
        pure (ForkingReduction.verdict (FiatShamirNIZK.check (F.schnorrNIZKWordSigma d m)
          (fun y' => decide (y' = pk))) ((pk, (true, t), z), st) ch position) := by
      simp only [ForkingReduction.finish, FiatShamirNIZK.check, hlookup]
    simp only [hfind, Option.map_some, Option.elim_some, nizkNativeEntry, hrun,
      runWithAnswers_pure, List.append_nil]
    simp only [ForkingReduction.verdict, FiatShamirNIZK.check, schnorrNIZKWordSigma, hlog,
      decide_true, Bool.true_and, List.contains_nil, Bool.not_false, Bool.and_true]
    cases position with
    | none => simp [nizkPositionTag, forkIndexCode, validIndex]
    | some j =>
      simp only [nizkPositionTag, List.length_map, ← hcount, forkIndexCode_validIndex]
      congr 4
  | none =>
    rw [hlookup] at hfind
    obtain ⟨answer, hanswer⟩ : ∃ answer, answers[st.count]? = some answer :=
      ⟨answers[st.count], List.getElem?_eq_getElem hlt⟩
    have hnext : (answers.drop queries.length).headD default = answer := by
      rw [← hcount, List.headD_eq_head?_getD, List.head?_drop, hanswer, Option.getD_some]
    have hget : (answers.map List.ofFn).getD st.count [] = List.ofFn answer := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hanswer]; rfl
    have hrun : ForkingReduction.finish (FiatShamirNIZK.check (F.schnorrNIZKWordSigma d m)
        (fun y' => decide (y' = pk))) ((pk, (true, t), z), st) =
        (fun c => ForkingReduction.verdict (FiatShamirNIZK.check (F.schnorrNIZKWordSigma d m)
          (fun y' => decide (y' = pk))) ((pk, (true, t), z), st) c (some st.count)) <$>
          OracleComp.query (pk, (true, t)) := by
      simp only [ForkingReduction.finish, FiatShamirNIZK.check, hlookup]
    simp only [hfind, Option.map_none, Option.elim_none]
    rw [hrun, runWithAnswers_map_query, hnext, hget]
    simp only [ForkingReduction.verdict, FiatShamirNIZK.check, schnorrNIZKWordSigma, hlog,
      decide_true, Bool.true_and, List.contains_nil, Bool.not_false, Bool.and_true,
      List.length_map, List.length_append, List.length_singleton, ← hcount,
      forkIndexCode_validIndex]

private theorem log_runWithAnswers_typedNIZKRawStep {m : ℕ} (answers : List (BitString m))
    (default : BitString m) (program : OracleComp SingleRawSpec (List Bool × List Bool))
    (st₀ : TypedNIZKState m) (h₀ : st₀.log = []) :
    (runWithAnswers default ((interpret typedNIZKRawStep program).run st₀) answers).1.2.log =
      [] := by
  refine runWithAnswers_run_interpret_invariant default (typedNIZKRawStep (m := m)) answers
    (fun s _ => s.log = []) (fun q s _ hlog' => ?_) program st₀ [] h₀
  simp only [typedNIZKRawStep, StateT.run_map, runWithAnswers_map]
  cases hlookup : @List.lookup _ _ instBEqOfDecidableEq (parseHashWord q) s.table with
  | some entry =>
    have hrun₁ : (ForkingReduction.handler (FiatShamirNIZK.plainSigner (Z := List Bool))
        (Sum.inr (parseHashWord q))).run s =
        pure (entry.fst, { s with samples := s.samples.tail }) := by
      simp only [ForkingReduction.handler, StateT.run, hlookup]
    simp [hrun₁, runWithAnswers_pure, hlog']
  | none =>
    have hrun₁ : (ForkingReduction.handler (FiatShamirNIZK.plainSigner (Z := List Bool))
        (Sum.inr (parseHashWord q))).run s =
        (fun c => (c, ⟨(parseHashWord q, c, some s.count) :: s.table, s.log,
          s.count + 1, s.samples.tail⟩)) <$> OracleComp.query (parseHashWord q) := by
      simp only [ForkingReduction.handler, StateT.run, hlookup]
    simp [hrun₁, runWithAnswers_map_query, hlog']

private theorem eval_schnorrNIZKPokPass {m k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD n : ℕ)
    (d : F.Desc) (pk coins : List Bool)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m) (default : BitString m) :
    ProbComp.eval (F.schnorrNIZKPokPass machine c e keyC keyD d
        ⟨n, pk, coins, ⟨[], (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (forkRunWords (forkingAlgorithm default (savedCoinBudget c e keyC keyD n + 1)
        (plainForkingProg (F.schnorrNIZKWordSigma d m)
          (F.savedNIZKProver machine c e keyC keyD d m n) pk) coins answers)) := by
  let inp := encProd F.encDesc encBits (d, pk)
  have hR : (rawNIZKReplay machine c e keyC keyD (n, inp, coins)).IsQueryBounded
      (savedCoinBudget c e keyC keyD n) :=
    isQueryBounded_savedWordReplay (machine.singleOracle true)
      (fun _ word => OracleComp.query (spec := SingleRawSpec) word)
      (fun _ _ => IsCostBounded.query _) c e keyC keyD n inp coins
  let st₀ : TypedNIZKState m := ⟨[], [], 0, []⟩
  obtain ⟨used, heval, hc, -, hcount, hlen⟩ := run_nizkNativeHandler (List.ofFn answers) default
    hR st₀ 0 (fun _ h => by simp [st₀] at h) rfl (by simp [st₀])
  generalize hrun : runWithAnswers default
    ((interpret typedNIZKRawStep (rawNIZKReplay machine c e keyC keyD (n, inp, coins))).run st₀)
    ((List.ofFn answers).drop st₀.count) = run at heval hc hcount hlen
  obtain ⟨⟨⟨t, z⟩, st⟩, queries⟩ := run
  dsimp only at hc hcount hlen
  have hlog : st.log = [] := by
    have hlogeq := log_runWithAnswers_typedNIZKRawStep ((List.ofFn answers).drop st₀.count) default
      (rawNIZKReplay machine c e keyC keyD (n, inp, coins)) st₀ rfl
    rwa [hrun] at hlogeq
  have hnative : ProbComp.eval (F.schnorrNIZKPokPass machine c e keyC keyD d
      ⟨n, pk, coins, ⟨[], (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (F.schnorrForkResolve d pk ((List.ofFn answers).map List.ofFn)
        (encProd encBits encBits (pk, t)) t z true (nizkNativeState st used)) := by
    simp only [schnorrNIZKPokPass, ProbComp.eval_map, schnorrForkRun]
    rw [savedWordReplay_singleOracle_eq_interpret machine _ c e keyC keyD (n, inp, coins),
      OracleComp.interpret_interpret]
    simp only [ProbOracleComp.interpret_query]
    change PMF.map _
      (ProbComp.eval ((interpret (nizkNativeHandler ((List.ofFn answers).map List.ofFn))
        (rawNIZKReplay machine c e keyC keyD (n, inp, coins))).run (nizkNativeState st₀ 0))) = _
    rw [heval, PMF.pure_map]
  rw [hnative]
  simp only [forkingAlgorithm, plainForkingProg, ForkingReduction.program, runWithAnswers_bind,
    run_interpret_handler_nizkProver F machine c e keyC keyD d m n pk coins ⟨[], [], 0, []⟩,
    runWithAnswers_map]
  simp only [st₀, List.drop_zero, Nat.zero_add] at hrun hcount
  have hfinish := schnorrForkResolve_nizkNativeState F d pk (List.ofFn answers) default t z st
    used queries hc hlog hcount (by rw [List.length_ofFn]; omega)
  rw [List.length_ofFn] at hfinish
  rw [hrun, hfinish]
  simp only [Prod.map, id, forkNamedPosition, runWithAnswersOutput, forkRunWords]

end Agreement

/-! ### Exact extractor laws, per-statement extraction, and random-key `DiscreteLog` security -/

section Law

open OracleComp FiatShamirNIZK

/-- Pointwise per-statement output law of `schnorrNIZKPokExtractor`: at every group description `d`
and every statement word `pk`, decoding its `Option (List Bool)` output as an optional scalar in
`ZMod (F.order d)` agrees exactly with two-pass `Probability.Forking.fork` on `plainForkingProg`
with `schnorrWordExtract` (definitionally `fiatShamirNIZKExtract`). -/
theorem map_eval_schnorrNIZKPokExtractor {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) (pk : List Bool) :
    (ProbComp.eval (F.schnorrNIZKPokExtractor machine c e keyC keyD width n (d, pk))).map
        (Option.map fun guess => (ofBits guess : ZMod (F.order d))) =
      (Probability.Forking.fork (F.savedNIZKProver machine c e keyC keyD d (width n) n).coins
        (forkingAlgorithm (Classical.arbitrary (BitString (width n)))
          (savedCoinBudget c e keyC keyD n + 1)
          (plainForkingProg (F.schnorrNIZKWordSigma d (width n))
            (F.savedNIZKProver machine c e keyC keyD d (width n) n) pk))).map fun
        | none => none
        | some (_, (out, _), (out', _)) =>
          some (F.schnorrWordExtract d 0 [] out.2.challenge out.2.response
            out'.2.challenge out'.2.response) := by
  have hcoins : (F.savedNIZKProver machine c e keyC keyD d (width n) n).coins =
      BitString.uniformList (savedCoinBudget c e keyC keyD n) := rfl
  simp only [schnorrNIZKPokExtractor, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, ProbComp.eval_replicate_sampleList, PMF.bind_map]
  simp only [Probability.Forking.fork, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map_bind, PMF.pure_map, Function.comp_def]
  rw [hcoins]
  refine congrArg _ (funext fun tape => congrArg _ (funext fun answers =>
    congrArg _ (funext fun answers' => ?_)))
  rw [F.eval_schnorrTwoPassForkOption_of_pass d
    (forkingAlgorithm (Classical.arbitrary (BitString (width n)))
      (savedCoinBudget c e keyC keyD n + 1)
      (plainForkingProg (F.schnorrNIZKWordSigma d (width n))
        (F.savedNIZKProver machine c e keyC keyD d (width n) n) pk))
    tape answers answers'
    (fun bank : List (List Bool) => F.schnorrNIZKPokPass machine c e keyC keyD d
      ⟨n, pk, tape, ⟨[], bank⟩⟩)
    (fun ans => eval_schnorrNIZKPokPass F machine c e keyC keyD n d pk tape ans
      (Classical.arbitrary _))]
  cases Probability.Forking.onTapes
      (forkingAlgorithm (Classical.arbitrary (BitString (width n)))
        (savedCoinBudget c e keyC keyD n + 1)
        (plainForkingProg (F.schnorrNIZKWordSigma d (width n))
          (F.savedNIZKProver machine c e keyC keyD d (width n) n) pk))
      tape answers answers' <;>
    rfl

/-- Pointwise per-statement output law of `schnorrNIZKPokForkingAdversary`: at every group
description `d` and every statement word `pk`, decoding its word output as a scalar in
`ZMod (F.order d)` agrees exactly with `Probability.Forking.fork` on `plainForkingProg` with
`schnorrWordExtract` and fallback `0` (definitionally
`(fiatShamirNIZKExtract …).map (·.getD 0)`). -/
theorem map_eval_schnorrNIZKPokForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) (pk : List Bool) :
    (ProbComp.eval (F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width n (d, pk))).map
        (fun guess => (ofBits guess : ZMod (F.order d))) =
      ((Probability.Forking.fork (F.savedNIZKProver machine c e keyC keyD d (width n) n).coins
        (forkingAlgorithm (Classical.arbitrary (BitString (width n)))
          (savedCoinBudget c e keyC keyD n + 1)
          (plainForkingProg (F.schnorrNIZKWordSigma d (width n))
            (F.savedNIZKProver machine c e keyC keyD d (width n) n) pk))).map fun
        | none => none
        | some (_, (out, _), (out', _)) =>
          some (F.schnorrWordExtract d 0 [] out.2.challenge out.2.response
            out'.2.challenge out'.2.response)).map (fun w => w.getD 0) := by
  rw [← F.map_eval_schnorrNIZKPokExtractor machine c e keyC keyD width n d pk]
  simp only [schnorrNIZKPokForkingAdversary, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  refine congrArg (fun f => PMF.map f _) (funext fun opt => ?_)
  cases opt <;> simp [ofBits]

/-- **The discrete-log game of `schnorrNIZKPokForkingAdversary` equals the one-way game of
`FiatShamirNIZK.fiatShamirNIZKExtract`** at every group description and challenge width. -/
theorem discreteLogGame_schnorrNIZKPokForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (d : F.Desc) (n : ℕ) :
    F.discreteLogGame (fun _ => PMF.pure d)
        (F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width) n =
      oneWayGame
        ((PMF.uniformOfFintype (ZMod (F.order d))).map fun α =>
          (α, F.encode d (α • F.generator d)))
        (fun α y => F.encode d (α • F.generator d) = y)
        (fun y =>
          (fiatShamirNIZKExtract (F.schnorrNIZKWordSigma d (width n))
            (fun _ _ c z c' z' => F.schnorrWordExtract d 0 [] c z c' z')
            (F.savedNIZKProver machine c e keyC keyD d (width n) n)
            (savedCoinBudget c e keyC keyD n) y).map
              (fun w => w.getD 0)) := by
  simp only [discreteLogGame, oneWayGame, PMF.pure_bind,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.bind_map]
  refine congrArg _ (funext fun α => ?_)
  dsimp only [Function.comp_def]
  have hlaw :
      (fiatShamirNIZKExtract (F.schnorrNIZKWordSigma d (width n))
        (fun _ _ c z c' z' => F.schnorrWordExtract d 0 [] c z c' z')
        (F.savedNIZKProver machine c e keyC keyD d (width n) n)
        (savedCoinBudget c e keyC keyD n)
        (F.encode d (α • F.generator d))).map (fun w => w.getD 0) =
      (ProbComp.eval (F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width n
        (d, F.encode d (α • F.generator d)))).map
        (fun guess => (ofBits guess : ZMod (F.order d))) := by
    rw [F.map_eval_schnorrNIZKPokForkingAdversary]
    simp only [fiatShamirNIZKExtract]
    congr 2
    funext res
    cases res <;> rfl
  rw [hlaw, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg _ (funext fun guess => congrArg PMF.pure ?_)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h], fun h =>
    F.smul_generator_injective d (F.encode_injective d h)⟩

/-! ### Security of `wordNIZKPokGame` under discrete log -/

private theorem lookup_map_parseHashWord {Digest : Type}
    (cache : List (List Bool × Digest)) (w : List Bool) :
    @List.lookup _ _ instBEqOfDecidableEq (parseHashWord w)
        (cache.map (Prod.map parseHashWord id)) =
      @List.lookup _ _ instBEqOfDecidableEq w cache := by
  induction cache with
  | nil => rfl
  | cons entry cache ih =>
    obtain ⟨w₀, d₀⟩ := entry
    by_cases hw : w₀ = w
    · subst hw
      simp
    · have hne : @BEq.beq _ instBEqOfDecidableEq (parseHashWord w) (parseHashWord w₀) = false := by
        simpa only [beq_eq_false_iff_ne] using fun h => hw (parseHashWord_injective h).symm
      have hne' : @BEq.beq _ instBEqOfDecidableEq w w₀ = false := by
        simpa only [beq_eq_false_iff_ne] using fun h => hw h.symm
      simp only [List.map_cons, Prod.map_apply, id_eq, List.lookup_cons, hne, hne', ih]

private theorem oracle_parseHashWord_map {m : ℕ} (w : List Bool)
    (cache : List (List Bool × BitString m)) :
    (ROMSignature.oracle (BitString m) (parseHashWord w)).run
        (cache.map (Prod.map parseHashWord id)) =
      ((ROMSignature.oracle (BitString m) w).run cache).map
        (Prod.map id (List.map (Prod.map parseHashWord id))) := by
  cases hl : @List.lookup _ _ instBEqOfDecidableEq w cache with
  | none =>
    have hl' : @List.lookup _ _ instBEqOfDecidableEq (parseHashWord w)
        (cache.map (Prod.map parseHashWord id)) = none := by
      rw [lookup_map_parseHashWord]; exact hl
    rw [run_oracle_of_lookup_eq_none (q := w) hl,
      run_oracle_of_lookup_eq_none (q := parseHashWord w) hl', PMF.map_bind]
    simp only [PMF.pure_map, Prod.map_apply, id_eq, List.map_cons]
  | some c =>
    have hl' : @List.lookup _ _ instBEqOfDecidableEq (parseHashWord w)
        (cache.map (Prod.map parseHashWord id)) = some c := by
      rw [lookup_map_parseHashWord]; exact hl
    rw [run_oracle_of_lookup_eq_some (q := w) hl,
      run_oracle_of_lookup_eq_some (q := parseHashWord w) hl']
    simp only [PMF.pure_map, Prod.map_apply, id_eq]

private theorem runWith_wordNIZKHashHandler_runCoins {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (m : ℕ) (coins input : List Bool) :
    (ProbOracleComp.runWith (wordNIZKHashHandler m)
        (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins input) []).map
        (Prod.map (Decoder.bits.pair Decoder.bits).decode id) =
      (interpret (ROMSignature.oracle (BitString m))
        ((Decoder.bits.pair Decoder.bits).decode <$>
          machine.runCoins (fun _ word =>
            List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word)
            coins input)).run [] := by
  let W := machine.runCoins
    (fun _ word => OracleComp.query (spec := fun _ : List Bool => List Bool) word) coins input
  have h₁ : machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins input =
      OracleComp.interpret
        (fun word => ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), word)) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  have h₂ : machine.runCoins (fun _ word =>
        List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word)
        coins input =
      OracleComp.interpret (fun word =>
        List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  have hfun : (fun word : List Bool => wordNIZKHashHandler m ((), word)) =
      (fun word => List.ofFn <$> ROMSignature.oracle (BitString m) word) := by
    funext word st
    simp only [wordNIZKHashHandler, Functor.map, StateT.map, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp, Function.comp_def]
    congr 1
  rw [h₁, h₂, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_map, OracleComp.interpret_interpret, OracleComp.interpret_interpret,
    StateT.run_map]
  simp only [ProbOracleComp.interpret_query, OracleComp.interpret_map, OracleComp.interpret_query,
    PMF.monad_map_eq_map]
  rw [hfun]
  exact congrArg (fun fn => PMF.map fn _) (funext fun _ => rfl)

private theorem interpret_parseHashWord_runCoins {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (m : ℕ) (coins inp : List Bool) :
    (interpret (fun w : List Bool => ROMSignature.oracle (BitString m) (parseHashWord w))
        ((Decoder.bits.pair Decoder.bits).decode <$>
          machine.runCoins (fun _ word =>
            List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word)
            coins inp)).run [] =
      (interpret (ROMSignature.oracle (BitString m))
        ((Decoder.bits.pair Decoder.bits).decode <$>
          machine.runCoins (fun _ word =>
            List.ofFn <$> OracleComp.query (spec := NIZKHashSpec (List Bool) (Bool × List Bool)
              (BitString m)) (parseHashWord word))
            coins inp)).run [] := by
  let W := machine.runCoins
    (fun _ word => OracleComp.query (spec := fun _ : List Bool => List Bool) word) coins inp
  have hlhs : machine.runCoins (fun _ word =>
        List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word)
        coins inp =
      OracleComp.interpret (fun word =>
        List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  have hrhs : machine.runCoins (fun _ word =>
        List.ofFn <$> OracleComp.query (spec := NIZKHashSpec (List Bool) (Bool × List Bool)
          (BitString m)) (parseHashWord word)) coins inp =
      OracleComp.interpret (fun word =>
        List.ofFn <$> OracleComp.query (spec := NIZKHashSpec (List Bool) (Bool × List Bool)
          (BitString m)) (parseHashWord word)) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  change (OracleComp.interpret (fun w : List Bool =>
      ROMSignature.oracle (BitString m) (parseHashWord w))
      ((Decoder.bits.pair Decoder.bits).decode <$> _)).run [] = _
  rw [hlhs, hrhs]
  simp only [OracleComp.interpret_map, OracleComp.interpret_interpret,
    OracleComp.interpret_query, StateT.run_map]

private theorem wordNIZKPokGame_on_coins_eq_fiatShamir {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e : ℕ)
    (n : ℕ) (d : F.Desc) (m : ℕ) (pk coins : List Bool) :
    ((ProbOracleComp.runWith (wordNIZKHashHandler m)
        (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
          (coins.take (c * ((F.encDiscreteLogInput (n, d, pk)).length + 1) ^ e))
          (F.encDiscreteLogInput (n, d, pk))) []).map
        (Prod.map (Decoder.bits.pair Decoder.bits).decode id)).bind (fun res =>
          (ROMSignature.oracle (BitString m) (encProd encBits encBits (pk, res.fst.fst))).run
            res.snd |>.map fun vc =>
              F.encodeSchnorrVerify d pk res.fst.fst (List.ofFn vc.fst) res.fst.snd) =
      ((interpret (ROMSignature.oracle (BitString m))
        ((Decoder.bits.pair Decoder.bits).decode <$>
          machine.runCoins (fun _ word =>
            List.ofFn <$> OracleComp.query (spec := NIZKHashSpec (List Bool) (Bool × List Bool)
              (BitString m)) (parseHashWord word))
            (coins.take (c * ((F.encDiscreteLogInput (n, d, pk)).length + 1) ^ e))
            (F.encDiscreteLogInput (n, d, pk)))).run []).bind fun (prf, cache) =>
        ((interpret (ROMSignature.oracle (BitString m))
          (fiatShamirNIZKVerify (F.schnorrNIZKWordSigma d m) pk
            ((true, prf.fst), prf.snd))).run cache).map Prod.fst := by
  rw [runWith_wordNIZKHashHandler_runCoins]
  have hsim := OracleComp.run_interpret_map_state
    (ROMSignature.oracle (BitString m))
    (fun w : List Bool => ROMSignature.oracle (BitString m) (parseHashWord w))
    (List.map (Prod.map parseHashWord id))
    (fun w cache => by
      change PMF.map _ ((ROMSignature.oracle (BitString m) w).run cache) =
        (ROMSignature.oracle (BitString m) (parseHashWord w)).run _
      rw [oracle_parseHashWord_map]
      exact congrArg (fun f => PMF.map f _) (funext fun ⟨_, _⟩ => rfl))
    ((Decoder.bits.pair Decoder.bits).decode <$>
      machine.runCoins (fun _ word =>
        List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word)
        (coins.take (c * ((F.encDiscreteLogInput (n, d, pk)).length + 1) ^ e))
        (F.encDiscreteLogInput (n, d, pk))) []
  rw [List.map_nil] at hsim
  rw [← interpret_parseHashWord_runCoins, ← hsim, PMF.bind_map]
  refine congrArg _ (funext fun ⟨prf, cache⟩ => ?_)
  have hvo := oracle_parseHashWord_map (encProd encBits encBits (pk, prf.fst)) cache
  rw [parseHashWord_encProd] at hvo
  simp only [fiatShamirNIZKVerify, schnorrNIZKWordSigma, OracleComp.interpret_map,
    OracleComp.interpret_query, StateT.run_map, PMF.monad_map_eq_map, hvo, PMF.map_comp,
    Function.comp_def, Bool.true_and]
  exact congrArg (fun f => PMF.map f _) (funext fun _ => rfl)

private theorem wordNIZKPokGameOn_eq_fiatShamir {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (n : ℕ) (d : F.Desc) (m : ℕ)
    (prover : F.Desc × List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    {pk : List Bool}
    (hinput : (encProd F.encDesc encBits (d, pk)).length ≤ keyC * (n + 1) ^ keyD)
    (hsaved : ∀ (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover (d, pk)) s =
        (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              (coins.take (c * ((F.encDiscreteLogInput (n, d, pk)).length + 1) ^ e))
              (F.encDiscreteLogInput (n, d, pk))) s) :
    F.wordNIZKPokGameOn d m pk prover =
      fiatShamirNIZKPokGame (F.schnorrNIZKWordSigma d m)
        (F.savedNIZKProver machine c e keyC keyD d m n) pk := by
  have hdo :
      F.wordNIZKPokGameOn d m pk prover =
        (ProbOracleComp.runWith (wordNIZKHashHandler m) (prover (d, pk)) []).bind fun res =>
          ((ROMSignature.oracle (BitString m)
            (encProd encBits encBits (pk, res.fst.fst))).run res.snd).bind fun vc =>
              PMF.pure (F.encodeSchnorrVerify d pk res.fst.fst (List.ofFn vc.fst) res.fst.snd) :=
    congrArg (PMF.bind _) (funext fun ⟨⟨_, _⟩, _⟩ =>
      congrArg (PMF.bind _) (funext fun ⟨_, _⟩ => rfl))
  have hdec : ProbOracleComp.runWith (wordNIZKHashHandler m) (prover (d, pk)) [] =
      (ProbOracleComp.runWith (wordNIZKHashHandler m)
        (encProd encBits encBits <$> prover (d, pk)) []).map
          (Prod.map (Decoder.bits.pair Decoder.bits).decode id) := by
    rw [ProbOracleComp.runWith_map, PMF.map_comp]
    simp only [Function.comp_def, Prod.map_map, Decoder.decode_enc]
    change ProbOracleComp.runWith (wordNIZKHashHandler m) (prover (d, pk)) [] =
      (ProbOracleComp.runWith (wordNIZKHashHandler m) (prover (d, pk)) []).map id
    exact (PMF.map_id _).symm
  rw [hdo, hdec, hsaved _ (wordNIZKHashHandler m) [], PMF.map_bind]
  simp only [fiatShamirNIZKPokGame, savedNIZKProver, OracleComp.interpret_map,
    StateT.run_map, pmf_norm]
  simp only [savedWordReplay, savedRawWordReplay, hinput, ite_true,
    _root_.Turing.MultiTapePTM.runCoins_singleOracle]
  refine congrArg _ (funext fun coins => ?_)
  have hcoins := wordNIZKPokGame_on_coins_eq_fiatShamir F machine c e n d m pk coins
  simp only [PMF.bind_map, Function.comp_def] at hcoins
  exact hcoins

private theorem exists_savedCoins_of_desc_pk_length_le
    {prover : ℕ → F.Desc × List Bool → FunctionOracleComp Unit (List Bool × List Bool)}
    (hprover : IsOraclePPTOn F.encDiscreteLogInput (encProd encBits encBits)
      (fun input => prover input.1 input.2)) (keyC keyD : ℕ) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e : ℕ),
      ∀ n d pk, (encProd F.encDesc encBits (d, pk)).length ≤ keyC * (n + 1) ^ keyD →
        ∀ (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
          ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover n (d, pk)) s =
            (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
              ProbOracleComp.runWith oracle
                (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                  (coins.take (c * ((F.encDiscreteLogInput (n, d, pk)).length + 1) ^ e))
                  (F.encDiscreteLogInput (n, d, pk))) s := by
  obtain ⟨k, Control, hfin, machine, c, e, -, hrun⟩ := hprover.exists_savedCoins
  refine ⟨k, Control, hfin, machine, c, e, fun n d pk hinput Store oracle s => ?_⟩
  have hclk : c * ((F.encDiscreteLogInput (n, d, pk)).length + 1) ^ e ≤
      savedCoinBudget c e keyC keyD n :=
    clock_le_savedCoinBudget c e keyC keyD n hinput
  rw [hrun (n, d, pk) Store oracle s, ← BitString.uniformList_take hclk, PMF.bind_map]
  rfl

/-! ### Unconditional per-statement ROM proof-of-knowledge extraction -/

/-- **Unconditional per-statement ROM extraction bound for `wordNIZKPokGameOn`**: at every group
description `d` with `2 ^ width n ≤ F.order d` and every canonical statement `u : F.Carrier d`
whose encoded pair `(d, F.encode d u)` has length at most `keyC * (n + 1) ^ keyD`, any saved-coin
realization `(machine, c, e, keyC, keyD)` matching `prover (d, F.encode d u)` satisfies
`ε ≤ (B + 1) / 2 ^ width n + √((B + 1) * ε')`, where `ε'` is the probability that
`schnorrNIZKPokExtractor` outputs `some w` with `(ofBits w : ZMod (F.order d)) • F.generator d = u`.
Holds unconditionally at every fixed statement without `DiscreteLog` or key averaging. -/
theorem succProbability_wordNIZKPokGameOn_bound {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ)
    (prover : F.Desc × List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    (n : ℕ) (d : F.Desc) (u : F.Carrier d)
    (hwq : 2 ^ width n ≤ F.order d)
    (hinput : (encProd F.encDesc encBits (d, F.encode d u)).length ≤ keyC * (n + 1) ^ keyD)
    (hsaved : ∀ (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover (d, F.encode d u)) s =
        (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              (coins.take (c * ((F.encDiscreteLogInput (n, d, F.encode d u)).length + 1) ^ e))
              (F.encDiscreteLogInput (n, d, F.encode d u))) s) :
    (Game.succProbability (F.wordNIZKPokGameOn d (width n) (F.encode d u) prover) : ℝ) ≤
      (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.wordNIZKExtractGame d u
            (F.schnorrNIZKPokExtractor machine c e keyC keyD width n (d, F.encode d u)))) := by
  rw [wordNIZKPokGameOn_eq_fiatShamir F machine c e keyC keyD n d (width n) prover hinput hsaved]
  let A := F.savedNIZKProver machine c e keyC keyD d (width n) n
  let Qro := savedCoinBudget c e keyC keyD n
  have hD :
      (Probability.Forking.fork A.coins
        (forkingAlgorithm (Classical.arbitrary (BitString (width n))) (Qro + 1)
          (plainForkingProg (F.schnorrNIZKWordSigma d (width n)) A (F.encode d u)))).map
          Option.isSome true ≤
        F.wordNIZKExtractGame d u
          (F.schnorrNIZKPokExtractor machine c e keyC keyD width n (d, F.encode d u)) true := by
    have hgame :
        F.wordNIZKExtractGame d u
          (F.schnorrNIZKPokExtractor machine c e keyC keyD width n (d, F.encode d u)) =
        ((ProbComp.eval
            (F.schnorrNIZKPokExtractor machine c e keyC keyD width n (d, F.encode d u))).map
          (Option.map fun guess => (ofBits guess : ZMod (F.order d)))).bind fun opt =>
          PMF.pure (match opt with
            | none => false
            | some x => decide (x • F.generator d = u)) := by
      simp only [wordNIZKExtractGame, PMF.bind_map, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure]
      refine congrArg (PMF.bind _) (funext fun opt => ?_)
      cases opt <;> rfl
    rw [hgame, F.map_eval_schnorrNIZKPokExtractor machine c e keyC keyD width n d (F.encode d u),
      PMF.bind_map, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun result hresult => ?_
    rcases result with _ | ⟨j, ⟨⟨_, o⟩, _⟩, ⟨⟨_, o'⟩, _⟩⟩
    · simp
    · obtain ⟨s, -, hpt, hne, hv, hv'⟩ := ForkingReduction.exists_of_mem_support_fork
        (first := A.coins) FiatShamirNIZK.plainSigner
        (fun _ => FiatShamirNIZK.check (F.schnorrNIZKWordSigma d (width n))
          fun y' => decide (y' = F.encode d u))
        (fun _ => FiatShamirNIZK.rejectsProgrammed _ _ _ _ _)
        (fun s => liftPlainProve (F.encode d u) (A.prove (F.encode d u) s)) (fun _ => []) hresult
      simp only [FiatShamirNIZK.check, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq]
        at hpt hv hv'
      obtain ⟨hy, ht⟩ := hpt
      have hsol := F.schnorrNIZKWordSigma_specialSound_encode d hwq u _ _ _ _ _ hne
        (by simpa only [SigmaProtocol.Accepts, hv.1] using hv.2)
        (by simpa only [SigmaProtocol.Accepts, hv'.1, ht] using hv'.2)
      simp [hsol]
  have hpok := succProbability_fiatShamirNIZKPokGame_le_of_fork A (F.encode d u)
    (isQueryBounded_savedNIZKProver F machine c e keyC keyD d (width n) n (F.encode d u)) hD
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hpok
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpok

/-- **Uniform strict-PPT per-statement Schnorr NIZK proof-of-knowledge extraction in the ROM**:
for every `d`-aware single-channel uniform oracle-PPT prover `prover`, computable challenge width
`width`, and polynomial description-length cap `(descC, descD)`, there exist a uniform strict-PPT
`Option (List Bool)` extractor `extractor` and a polynomially bounded query budget `Q` such that at
every security parameter `n`, every group description `d` with
`(F.encDesc d).length ≤ descC * (n + 1) ^ descD` and `2 ^ width n ≤ F.order d`, and every canonical
statement `u : F.Carrier d`, the prover's acceptance probability `ε` in `wordNIZKPokGameOn`
satisfies `ε ≤ (Q n + 1) / 2 ^ width n + √((Q n + 1) * ε')`, where `ε'` is the probability that
`extractor n (d, F.encode d u)` outputs `some w` with `(ofBits w : ZMod (F.order d)) • g = u`.
Holds unconditionally without `DiscreteLog` or key averaging. -/
theorem exists_schnorrNIZKPokExtractor {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (prover : ℕ → F.Desc × List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    (hprover : IsOraclePPTOn F.encDiscreteLogInput (encProd encBits encBits)
      (fun input => prover input.1 input.2))
    (descC descD : ℕ) :
    ∃ (extractor : ℕ → F.Desc × List Bool → ProbComp (Option (List Bool))) (Q : ℕ → ℕ),
      IsPPTOn F.encDiscreteLogInput (encOption encBits)
        (fun input => extractor input.1 input.2) ∧
      PolynomiallyBounded Q ∧
      ∀ n (d : F.Desc),
        (F.encDesc d).length ≤ descC * (n + 1) ^ descD →
        2 ^ width n ≤ F.order d →
        ∀ u : F.Carrier d,
          (Game.succProbability
            (F.wordNIZKPokGameOn d (width n) (F.encode d u) (prover n)) : ℝ) ≤
            (Q n + 1) / 2 ^ width n +
              √((Q n + 1) *
                Game.succProbability
                  (F.wordNIZKExtractGame d u (extractor n (d, F.encode d u)))) := by
  obtain ⟨cE, dE, henc⟩ := F.exists_length_encode_le
  obtain ⟨keyC, keyD, hkeyBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        2 * (descC * (n + 1) ^ descD) + 2 + cE * (descC * (n + 1) ^ descD + 1) ^ dE by fun_prop)
  obtain ⟨k, Control, _, machine, c, e, hsaved⟩ :=
    exists_savedCoins_of_desc_pk_length_le F hprover keyC keyD
  refine ⟨F.schnorrNIZKPokExtractor machine c e keyC keyD width, savedCoinBudget c e keyC keyD,
    F.isPPTOn_schnorrNIZKPokExtractor machine c e keyC keyD hwidth,
    polynomiallyBounded_savedCoinBudget c e keyC keyD, fun n d hd hwq u => ?_⟩
  have hinput : (encProd F.encDesc encBits (d, F.encode d u)).length ≤ keyC * (n + 1) ^ keyD := by
    have hu : (F.encode d u).length ≤ cE * (descC * (n + 1) ^ descD + 1) ^ dE :=
      (henc d u).trans (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (by omega) dE))
    have hlen : (encProd F.encDesc encBits (d, F.encode d u)).length ≤
        2 * (F.encDesc d).length + 2 + (F.encode d u).length := by enc_len
    exact (hlen.trans (by omega)).trans (hkeyBound n)
  exact F.succProbability_wordNIZKPokGameOn_bound machine c e keyC keyD width (prover n) n d u
    hwq hinput (hsaved n d (F.encode d u) hinput)

/-! ### Random-key direct-attack unforgeability under discrete log -/

/-- Quantitative single-parameter concrete random-key direct-attack unforgeability bound for
`wordNIZKPokGame` over any group-description setup `setup : ℕ → PMF F.Desc`: for any saved-coin
machine realization `(machine, c, e, keyC, keyD)` matching `prover` on `(d, pk)` pairs of encoded
length at most `keyC * (n + 1) ^ keyD` (covering all `d ∈ (setup n).support` and `pk` in the
support of `schnorrSigKeyGen n d`), the prover's winning probability in `wordNIZKPokGame` at
parameter `n` is bounded explicitly in terms of `savedCoinBudget c e keyC keyD n`, `width n`, `n`,
and the discrete-logarithm winning probability of `schnorrNIZKPokForkingAdversary`. -/
theorem succProbability_wordNIZKPokGame_bound {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (setup : ℕ → PMF F.Desc) (width : ℕ → ℕ)
    (prover : F.Desc × List Bool → FunctionOracleComp Unit (List Bool × List Bool)) (n : ℕ)
    (hwq : ∀ d ∈ (setup n).support, 2 ^ width n ≤ F.order d)
    (hinput : ∀ d ∈ (setup n).support,
      ∀ pksk ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
        (encProd F.encDesc encBits (d, pksk.fst)).length ≤ keyC * (n + 1) ^ keyD)
    (hsaved : ∀ d ∈ (setup n).support, ∀ pk,
      (encProd F.encDesc encBits (d, pk)).length ≤ keyC * (n + 1) ^ keyD →
        ∀ (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
          ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover (d, pk)) s =
            (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
              ProbOracleComp.runWith oracle
                (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                  (coins.take (c * ((F.encDiscreteLogInput (n, d, pk)).length + 1) ^ e))
                  (F.encDiscreteLogInput (n, d, pk))) s) :
    (Game.succProbability
      (F.wordNIZKPokGame n (setup n) (width n) prover) : ℝ) ≤
      (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame setup
            (F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width) n)) +
        1 / 2 ^ n := by
  let G_ideal (d : F.Desc) : Game :=
    ((PMF.uniformOfFintype (ZMod (F.order d))).map fun α =>
        (α, F.encode d (α • F.generator d))).bind fun key =>
      fiatShamirNIZKPokGame (F.schnorrNIZKWordSigma d (width n))
        (F.savedNIZKProver machine c e keyC keyD d (width n) n) key.snd
  let H_dl (d : F.Desc) : Game :=
    F.discreteLogGame (fun _ => PMF.pure d)
      (F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width) n
  have hkey_close : CloseTo
      (F.wordNIZKPokGame n (setup n) (width n) prover)
      ((setup n).bind G_ideal) (1 / 2 ^ n : ℝ≥0) := by
    refine CloseTo.bind_right (setup n) fun d hd => ?_
    have hgame_eq :
        (do
          let (pk, _) ← ProbComp.eval (F.schnorrSigKeyGen n d)
          F.wordNIZKPokGameOn d (width n) pk prover) =
        (ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun pksk =>
          fiatShamirNIZKPokGame (F.schnorrNIZKWordSigma d (width n))
            (F.savedNIZKProver machine c e keyC keyD d (width n) n) pksk.fst :=
      PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hmem =>
        wordNIZKPokGameOn_eq_fiatShamir F machine c e keyC keyD n d (width n) prover
          (hinput d hd (pk, sk) hmem) (hsaved d hd pk (hinput d hd (pk, sk) hmem))
    have hkey_rhs :
        (F.schnorrIdealKeyGen d).bind (fun pksk =>
          fiatShamirNIZKPokGame (F.schnorrNIZKWordSigma d (width n))
            (F.savedNIZKProver machine c e keyC keyD d (width n) n) pksk.fst) = G_ideal d := by
      simp only [schnorrIdealKeyGen, G_ideal, PMF.bind_map]
      rfl
    rw [hgame_eq, ← hkey_rhs]
    exact (F.closeTo_schnorrSigKeyGen n d).symm.bind_left _
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hkey_close))
  have hdl_eq : F.discreteLogGame setup
      (F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width) n = (setup n).bind H_dl := by
    simp only [discreteLogGame, H_dl, PMF.pure_bind, PMF.monad_bind_eq_bind]
  have havg : (Game.succProbability ((setup n).bind G_ideal) : ℝ) ≤
      (savedCoinBudget c e keyC keyD n + 1 : ℝ) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1 : ℝ) *
          Game.succProbability ((setup n).bind H_dl)) := by
    simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using
      Probability.PMF.bind_apply_toReal_le_add_sqrt (setup n) G_ideal H_dl true true
        (c := (savedCoinBudget c e keyC keyD n + 1 : ℝ) / 2 ^ width n)
        (k := (savedCoinBudget c e keyC keyD n + 1 : ℝ)) (by positivity) fun d hd => by
          have hpok := succProbability_fiatShamirNIZKPokKeyGen_le
            (F.schnorrNIZKWordSigma_specialSoundOn d (hwq d hd))
            0 (F.savedNIZKProver machine c e keyC keyD d (width n) n)
            (isQueryBounded_savedNIZKProver F machine c e keyC keyD d (width n) n)
          rw [← F.discreteLogGame_schnorrNIZKPokForkingAdversary machine c e keyC keyD width d n,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hpok
          simpa only [G_ideal, H_dl, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal,
            Nat.cast_pow, Nat.cast_ofNat] using hpok
  rw [hdl_eq]
  cast_linarith

variable {F} in
/-- **Random-key direct-attack unforgeability of Schnorr NIZK under discrete log**: for any group
setup `setup : ℕ → PMF F.Desc` whose supported descriptions have polynomially bounded encoded
length and computable challenge width `width n` with `2 ^ width n ≤ F.order d` on
`(setup n).support` and negligible `1 / 2 ^ width n`, if `F.DiscreteLog setup` holds, every uniform
oracle-PPT `d`-aware single-channel word prover (`IsOraclePPTOn F.encDiscreteLogInput (encProd
encBits encBits)`) succeeds in the random-key game `wordNIZKPokGame` with negligible probability.

This theorem governs random-key direct-attack unforgeability (fresh keys from `schnorrSigKeyGen`);
for unconditional per-statement proof-of-knowledge extraction on arbitrary fixed canonical
statements, see `exists_schnorrNIZKPokExtractor`. -/
theorem DiscreteLog.negligible_wordNIZKPokGame {setup : ℕ → PMF F.Desc}
    (hDL : F.DiscreteLog setup)
    (hsetup : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, ∀ d ∈ (setup n).support, 2 ^ width n ≤ F.order d)
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    (prover : ℕ → F.Desc × List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    (hprover : IsOraclePPTOn F.encDiscreteLogInput (encProd encBits encBits)
      (fun input => prover input.1 input.2)) :
    Negligible fun n =>
      Game.succProbability (F.wordNIZKPokGame n (setup n) (width n) (prover n)) := by
  obtain ⟨descC, descD, hdesc⟩ := hsetup
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_schnorrSigKeyGen.length_le
  obtain ⟨keyC, keyD, hinputBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        2 * (descC * (n + 1) ^ descD) + 2 +
          genC * (2 * (n + descC * (n + 1) ^ descD + 2)) ^ genD by fun_prop)
  obtain ⟨k, Control, _, machine, c, e, hsaved⟩ :=
    exists_savedCoins_of_desc_pk_length_le F hprover keyC keyD
  have hadversary := F.isPPTOn_schnorrNIZKPokForkingAdversary machine c e keyC keyD hwidth
  have hbreak := hDL _ hadversary
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hinput : ∀ n, ∀ d ∈ (setup n).support,
      ∀ pksk ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
        (encProd F.encDesc encBits (d, pksk.fst)).length ≤ keyC * (n + 1) ^ keyD :=
    fun n d hd pksk hmem => by
      have hdlen := hdesc n d hd
      have hpklen : pksk.fst.length ≤
          genC * (2 * (n + descC * (n + 1) ^ descD + 2)) ^ genD := by
        refine (length_le_encProd_left encBits encBits pksk).trans
          ((hgenLength (n, d) pksk hmem).trans ?_)
        have hlen : (encProd encUnary F.encDesc (n, d)).length + 1 ≤
            2 * (n + descC * (n + 1) ^ descD + 2) := by
          have : (encProd encUnary F.encDesc (n, d)).length + 1 ≤
              2 * (n + (F.encDesc d).length + 2) := by enc_len
          omega
        exact Nat.mul_le_mul_left genC (Nat.pow_le_pow_left hlen genD)
      have hpair : (encProd F.encDesc encBits (d, pksk.fst)).length ≤
          2 * (F.encDesc d).length + 2 + pksk.fst.length := by enc_len
      exact (hpair.trans (by omega)).trans (hinputBound n)
  have hbound : ∀ n, (Game.succProbability
      (F.wordNIZKPokGame n (setup n) (width n) (prover n)) : ℝ) ≤
      (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame setup
            (F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width) n)) +
        1 / 2 ^ n := fun n =>
    F.succProbability_wordNIZKPokGame_bound machine c e keyC keyD setup width (prover n) n
      (hwq n) (hinput n) (fun d _ pk hlen => hsaved n d pk hlen)
  negligible using hbound

end Law

end Cslib.Crypto.PrimeOrderGroupFamily
