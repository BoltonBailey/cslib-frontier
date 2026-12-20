/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Protocols.ProxySignature
import CslibFrontier.Crypto.Protocols.ProxySignature.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PPT

/-!
# Certified Word-Level Supplied-Fork Reductions for Proxy Signatures

Original word-level supplied-fork discrete-log soundness layer over any `PrimeOrderGroupFamily`,
certifying the two fixed-group supplied-fork extractors `delegationForkToDlog` and `sigForkToDlog`
in `CslibFrontier/Crypto/Protocols/ProxySignature/Concrete.lean` (`#5293`) under the standard
`PrimeOrderGroupFamily.DiscreteLog` assumption ([BonehShoup2023], Attack Game 10.4 and Definition
10.6, p. 409, read asymptotically as in Section 10.5.2, pp. 413–414).

## Scope and honesty

* **Supplied-fork model (no ROM rewinding):** `wordDelegationForkGame` and `wordProxySigForkGame`
  lift the supplied-fork experiments `delegationForkGame` and `proxySigForkGame` to encoded group
  elements and binary natural-number scalars over `PrimeOrderGroupFamily`. As in `Concrete.lean`,
  the adversary supplies an accepting transcript fork directly, and `wordProxySigForkGame` draws
  delegations from a supplied delegation generator `delGen`.
* **Exact bridge to typed extractors:** at each group `d : F.Desc` and public key `pk : F.Carrier
  d`, `wordDelegationForkToDlog` and `wordSigForkToDlog` compute the canonical `ZMod (F.order d)`
  extraction output of `delegationForkToDlog` and `sigForkToDlog` using Fermat modular inversion
  (`PrimeOrderGroupFamily.extractNatOrZero`, returning `0` on congruent challenges so that prime
  `q = 2` also yields `0`). Both word-level reductions have uniform strict-PPT certificates
  (`isPPTOn_wordDelegationForkToDlog`, `isPPTOn_wordSigForkToDlog`) proved solely from the
  adversary (and `delGen`) PPT certificates, yielding asymptotic negligibility under
  `PrimeOrderGroupFamily.DiscreteLog` (`negligible_wordDelegationForkGame`,
  `negligible_wordProxySigForkGame`).
* **Full adaptive proxy unforgeability remains open (`#640`, `#4088`, `#5293`, `#5770`):** these
  theorems establish supplied-fork discrete-log soundness only; adaptive ROM rewinding, oracle
  queries, and modified Triple-Schnorr unforgeability (Boldyreva–Palacio–Warinschi, IACR ePrint
  2003/096 / *Journal of Cryptology* 25 (2012), Definition 3.2, Construction 6.1, Theorem 6.2) are
  not claimed here.

## Main definitions

* `Cslib.Crypto.Protocols.ProxySignature.WordDelegation`,
  `Cslib.Crypto.Protocols.ProxySignature.WordProxySig`,
  `Cslib.Crypto.Protocols.ProxySignature.WordDelegationForkTranscript`,
  `Cslib.Crypto.Protocols.ProxySignature.GroupSuppliedDelegation`,
  `Cslib.Crypto.Protocols.ProxySignature.WordProxySigForkInput`,
  `Cslib.Crypto.Protocols.ProxySignature.WordProxySigForkTranscript`: domain records with
  `enc_structure` encodings `encWordDelegation`, `encWordProxySig`,
  `encWordDelegationForkTranscript`, `encGroupDelegation`, `encGroupSuppliedDelegation`,
  `encWordProxySigForkInput`, and `encWordProxySigForkTranscript`.
* `Cslib.Crypto.Protocols.ProxySignature.encodeWordDelegation`: canonical word encoding of a typed
  delegation over `PrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.ProxySignature.wordDelegationForkGame`,
  `Cslib.Crypto.Protocols.ProxySignature.wordDelegationForkToDlog`: word-level supplied-delegation-
  fork game and explicit discrete-log extractor.
* `Cslib.Crypto.Protocols.ProxySignature.wordProxySigForkGame`,
  `Cslib.Crypto.Protocols.ProxySignature.wordSigForkToDlog`: word-level supplied-proxy-signature-
  fork game and explicit discrete-log extractor.

## Main results

* `Cslib.Crypto.Protocols.ProxySignature.isPPTOn_wordDelegationForkToDlog`,
  `Cslib.Crypto.Protocols.ProxySignature.isPPTOn_wordSigForkToDlog`: uniform strict-PPT
  certificates for both word-level reductions.
* `Cslib.Crypto.Protocols.ProxySignature.succProbability_wordDelegationForkGame_le_discreteLogGame`,
  `Cslib.Crypto.Protocols.ProxySignature.succProbability_wordProxySigForkGame_le_discreteLogGame`:
  exact zero-loss discrete-log reduction bounds derived through
  `succProbability_delegationForkGame_le` and `succProbability_proxySigForkGame_le`.
* `Cslib.Crypto.Protocols.ProxySignature.negligible_wordDelegationForkGame`,
  `Cslib.Crypto.Protocols.ProxySignature.negligible_wordProxySigForkGame`: asymptotic
  supplied-fork discrete-log soundness under `PrimeOrderGroupFamily.DiscreteLog`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.4 and Definition 10.6, p. 409;
  Section 10.5.2, pp. 413–414).
-/

public section

namespace Cslib.Crypto.Protocols.ProxySignature

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Domain records and `enc_structure` layouts -/

/-- Word-level delegation `(warrant, commitK, respSigma)` with binary natural-number scalar
`respSigma` (read modulo `F.order d`). -/
@[ext] structure WordDelegation where
  /-- Authorization warrant bit string. -/
  warrant : List Bool
  /-- Encoded ephemeral delegation commitment `commitK`. -/
  commitK : List Bool
  /-- Binary natural-number delegation scalar `respSigma` (read modulo `F.order d`). -/
  respSigma : ℕ
deriving DecidableEq

/-- Canonical encoding of `WordDelegation`: `warrant` and `commitK` framed as `encBits`, followed
by unframed binary `respSigma` (`encNat`). -/
enc_structure encWordDelegation : WordDelegation where
  warrant : encBits,
  commitK : encBits,
  respSigma : encNat

/-- Word-level proxy signature `(warrant, commitK, sigR, sigS)` with binary natural-number scalar
`sigS` (read modulo `F.order d`). -/
@[ext] structure WordProxySig where
  /-- Authorization warrant bit string. -/
  warrant : List Bool
  /-- Encoded delegation commitment `commitK`. -/
  commitK : List Bool
  /-- Encoded ephemeral signing commitment `sigR`. -/
  sigR : List Bool
  /-- Binary natural-number signing response `sigS` (read modulo `F.order d`). -/
  sigS : ℕ
deriving DecidableEq

/-- Canonical encoding of `WordProxySig`: `warrant`, `commitK`, and `sigR` framed as `encBits`,
followed by unframed binary `sigS` (`encNat`). -/
enc_structure encWordProxySig : WordProxySig where
  warrant : encBits,
  commitK : encBits,
  sigR : encBits,
  sigS : encNat

/-- Two word-level delegation transcripts `(c₁, del₁)` and `(c₂, del₂)` supplied together by a
word-level delegation-fork adversary (binary natural-number challenges `c₁, c₂`). -/
@[ext] structure WordDelegationForkTranscript where
  /-- First binary natural-number delegation challenge (read modulo `F.order d`). -/
  c₁ : ℕ
  /-- First word-level delegation transcript. -/
  del₁ : WordDelegation
  /-- Second binary natural-number delegation challenge (read modulo `F.order d`). -/
  c₂ : ℕ
  /-- Second word-level delegation transcript. -/
  del₂ : WordDelegation
deriving DecidableEq

/-- Canonical encoding of `WordDelegationForkTranscript`: binary `c₁`, `del₁`, binary `c₂` framed
in order, followed by unframed `del₂`. -/
enc_structure encWordDelegationForkTranscript : WordDelegationForkTranscript where
  c₁ : encNat,
  del₁ : encWordDelegation,
  c₂ : encNat,
  del₂ : encWordDelegation

/-- Typed supplied delegation `(pkO, del)` in group `F.Carrier d` of a `PrimeOrderGroupFamily`,
with bit-string warrants and canonical `ZMod (F.order d)` delegation scalar. -/
@[ext] structure GroupSuppliedDelegation (F : PrimeOrderGroupFamily) (d : F.Desc) where
  /-- Original signer public key `pkO : F.Carrier d`. -/
  pkO : F.Carrier d
  /-- Typed delegation transcript in `F.Carrier d`. -/
  del : Delegation (F.Carrier d) (List Bool) (F.order d)

/-- Canonical encoding of a typed `Delegation` over `F.Carrier d`: framed `warrant` (`encBits`)
and `commitK` (`F.encode d`), followed by unframed canonical binary `respSigma.val` (`encNat`). -/
enc_structure encGroupDelegation (F : PrimeOrderGroupFamily) (d : F.Desc) :
    Delegation (F.Carrier d) (List Bool) (F.order d) where
  warrant : encBits,
  commitK : (F.encode d) using (F.encode_injective d),
  respSigma : (fun s : ZMod (F.order d) => encNat s.val)
    using (encNat.injective.comp (ZMod.val_injective (F.order d)))

/-- Canonical encoding of `GroupSuppliedDelegation F d`: framed `pkO` (`F.encode d`) followed by
unframed `del` (`encGroupDelegation F d`). -/
enc_structure encGroupSuppliedDelegation (F : PrimeOrderGroupFamily) (d : F.Desc) :
    GroupSuppliedDelegation F d where
  pkO : (F.encode d) using (F.encode_injective d),
  del : (encGroupDelegation F d)

/-- Input `(desc, pkO, pkP, del)` to a word-level proxy-signature fork adversary. -/
@[ext] structure WordProxySigForkInput (F : PrimeOrderGroupFamily) where
  /-- Public group parameters `desc`. -/
  desc : F.Desc
  /-- Encoded original signer public key `pkO`. -/
  pkO : List Bool
  /-- Encoded proxy signer public key `pkP`. -/
  pkP : List Bool
  /-- Word-level supplied delegation `del`. -/
  del : WordDelegation

/-- Canonical encoding of `WordProxySigForkInput`: framed `desc` (`F.encDesc`), `pkO`, and `pkP`
(`encBits`), followed by unframed `del` (`encWordDelegation`). -/
enc_structure encWordProxySigForkInput (F : PrimeOrderGroupFamily) : WordProxySigForkInput F where
  desc : (F.encDesc),
  pkO : encBits,
  pkP : encBits,
  del : encWordDelegation

/-- Two word-level proxy-signature transcripts `(e₁, sig₁)` and `(e₂, sig₂)` supplied together by a
word-level proxy-signature fork adversary (binary natural-number challenges `e₁, e₂`). -/
@[ext] structure WordProxySigForkTranscript where
  /-- First binary natural-number signing challenge (read modulo `F.order d`). -/
  e₁ : ℕ
  /-- First word-level proxy signature. -/
  sig₁ : WordProxySig
  /-- Second binary natural-number signing challenge (read modulo `F.order d`). -/
  e₂ : ℕ
  /-- Second word-level proxy signature. -/
  sig₂ : WordProxySig
deriving DecidableEq

/-- Canonical encoding of `WordProxySigForkTranscript`: binary `e₁`, `sig₁`, binary `e₂` framed in
order, followed by unframed `sig₂`. -/
enc_structure encWordProxySigForkTranscript : WordProxySigForkTranscript where
  e₁ : encNat,
  sig₁ : encWordProxySig,
  e₂ : encNat,
  sig₂ : encWordProxySig

/-! ### Canonical word delegation encoding and modular extraction arithmetic -/

/-- Canonical word encoding of a typed delegation over `F.Carrier d`: encodes `commitK` with
`F.encode d` and `respSigma` by its least representative `respSigma.val < F.order d`. -/
@[expose] def encodeWordDelegation (F : PrimeOrderGroupFamily) (d : F.Desc)
    (del : Delegation (F.Carrier d) (List Bool) (F.order d)) : WordDelegation :=
  ⟨del.warrant, F.encode d del.commitK, del.respSigma.val⟩

private abbrev wordSetup (F : PrimeOrderGroupFamily)
    (Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d))
    (d : F.Desc) : Setup (F.order d) where
  G := F.Carrier d
  W := List Bool
  M := List Bool
  g := F.generator d
  Hw := Hw d
  Hm _ _ _ _ := 0

private structure WordSuppliedDelegation where
  pkO : List Bool
  del : WordDelegation

private enc_structure encWordSuppliedDelegation : WordSuppliedDelegation where
  pkO : encBits,
  del : encWordDelegation

private def encodeSuppliedDelegation (F : PrimeOrderGroupFamily) (d : F.Desc)
    (sup : GroupSuppliedDelegation F d) : WordSuppliedDelegation :=
  ⟨F.encode d sup.pkO, encodeWordDelegation F d sup.del⟩

private theorem encWordSuppliedDelegation_encodeSuppliedDelegation (F : PrimeOrderGroupFamily)
    (d : F.Desc) (sup : GroupSuppliedDelegation F d) :
    encWordSuppliedDelegation (encodeSuppliedDelegation F d sup) =
      encGroupSuppliedDelegation F d sup := by
  simp only [encWordSuppliedDelegation_apply, encGroupSuppliedDelegation_apply,
    encWordDelegation_apply, encGroupDelegation_apply, encodeSuppliedDelegation,
    encodeWordDelegation, encProd_apply, encBits_apply]

private theorem extractSubNat_eq_val {q : ℕ} [Fact q.Prime] (resp : ZMod q) (e₁ s₁ e₂ s₂ : ℕ) :
    (PrimeOrderGroupFamily.extractNatOrZero q e₁ s₁ e₂ s₂ + q - resp.val % q) % q =
      (((e₁ : ZMod q) - e₂)⁻¹ * ((s₁ : ZMod q) - s₂) - resp).val := by
  have hpos : 0 < q := (Fact.out : q.Prime).pos
  have hcast :
      (((PrimeOrderGroupFamily.extractNatOrZero q e₁ s₁ e₂ s₂ + q - resp.val % q) % q : ℕ) :
          ZMod q) =
        ((e₁ : ZMod q) - e₂)⁻¹ * ((s₁ : ZMod q) - s₂) - resp := by
    rw [ZMod.natCast_add_sub_mod_eq_sub, PrimeOrderGroupFamily.extractNatOrZero_cast,
      ZMod.natCast_zmod_val]
  exact (ZMod.val_cast_of_lt (Nat.mod_lt _ hpos)).symm.trans (congrArg ZMod.val hcast)

/-! ### Word-level supplied-delegation-fork game and certified reduction -/

/-- Word-level supplied-delegation-fork adversary receiving `(n, d, F.encode d pkO)` and outputting
a `WordDelegationForkTranscript`. -/
abbrev WordDelegationForkAdversary (F : PrimeOrderGroupFamily) : Type :=
  ℕ → F.Desc × List Bool → ProbComp WordDelegationForkTranscript

/-- Word-level supplied-delegation-fork soundness game over `F : PrimeOrderGroupFamily`: draws
`d ← setup n` and uniform `skO : ZMod (F.order d)`, runs `A n (d, F.encode d (skO • g))`, and
accepts when `A` outputs two accepting word-level delegations sharing `commitK` under distinct
challenges modulo `F.order d`. -/
@[expose] noncomputable def wordDelegationForkGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (A : WordDelegationForkAdversary F) (n : ℕ) : Game := do
  let d ← setup n
  let skO ← PMF.uniformOfFintype (ZMod (F.order d))
  let g := F.generator d
  let pkO := skO • g
  let tr ← ProbComp.eval (A n (d, F.encode d pkO))
  return decide
    ((tr.c₁ : ZMod (F.order d)) ≠ tr.c₂ ∧
      tr.del₁.commitK = tr.del₂.commitK ∧
      F.encode d ((tr.del₁.respSigma : ZMod (F.order d)) • g - (tr.c₁ : ZMod (F.order d)) • pkO) =
        tr.del₁.commitK ∧
      F.encode d ((tr.del₂.respSigma : ZMod (F.order d)) • g - (tr.c₂ : ZMod (F.order d)) • pkO) =
        tr.del₂.commitK)

/-- Explicit word-level discrete-log extractor from a supplied-delegation-fork adversary: runs
`delegationForkToDlog` on the word adversary's transcript projected into `wordSetup` and outputs
the extracted `ZMod (F.order input.1)` scalar in canonical binary. -/
def wordDelegationForkToDlog (F : PrimeOrderGroupFamily)
    (A : WordDelegationForkAdversary F) (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp (List Bool) :=
  (fun x : ZMod (F.order input.1) => x.val.bits) <$>
    delegationForkToDlog (fun _ => wordSetup F (fun _ _ _ _ => 0) input.1)
      (fun m _ =>
        (fun tr =>
          ⟨tr.c₁, ⟨tr.del₁.warrant, 0, tr.del₁.respSigma⟩,
            tr.c₂, ⟨tr.del₂.warrant, 0, tr.del₂.respSigma⟩⟩) <$>
          A m input)
      n 0

/-- `wordDelegationForkToDlog` is uniform strict PPT whenever `A` is uniform strict PPT on
`F.encDiscreteLogInput`. -/
theorem isPPTOn_wordDelegationForkToDlog (F : PrimeOrderGroupFamily)
    {A : WordDelegationForkAdversary F}
    (hA : IsPPTOn F.encDiscreteLogInput encWordDelegationForkTranscript (fun x => A x.1 x.2)) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun x => wordDelegationForkToDlog F A x.1 x.2) := by
  have hExt := ComputableInPolyTime.natBits.comp
    (PrimeOrderGroupFamily.computableInPolyTime_extractNatOrZero
      (input := encProd F.encDiscreteLogInput encWordDelegationForkTranscript)
      (d := fun ((_, d, _), _) => d) (c := fun (_, tr) => tr.c₁)
      (z := fun (_, tr) => tr.del₁.respSigma) (c' := fun (_, tr) => tr.c₂)
      (z' := fun (_, tr) => tr.del₂.respSigma)
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime))
  refine (hA.map_pair hExt).congr fun ⟨n, d, pk⟩ => ?_
  simp only [wordDelegationForkToDlog, delegationForkToDlog, Function.comp_apply, map_bind,
    bind_map_left, map_pure, extractOriginalSk, SigmaProtocol.linearExtract,
    Function.Embedding.refl_apply, smul_eq_mul, PrimeOrderGroupFamily.extractNatOrZero_eq_val]

private def readWordDelegationFor (F : PrimeOrderGroupFamily) (d : F.Desc) (pkO : F.Carrier d)
    (c : ℕ) (del : WordDelegation) : Delegation (F.Carrier d) (List Bool) (F.order d) :=
  let g := F.generator d
  let k₀ := (del.respSigma : ZMod (F.order d)) • g - (c : ZMod (F.order d)) • pkO
  ⟨del.warrant, if F.encode d k₀ = del.commitK then k₀ else k₀ + g, del.respSigma⟩

private def readDelegationForkTranscript (F : PrimeOrderGroupFamily)
    (Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d))
    (d : F.Desc) (pkO : F.Carrier d) (tr : WordDelegationForkTranscript) :
    DelegationForkTranscript (wordSetup F Hw d) :=
  ⟨tr.c₁, readWordDelegationFor F d pkO tr.c₁ tr.del₁,
    tr.c₂, readWordDelegationFor F d pkO tr.c₂ tr.del₂⟩

private theorem verifyDelegationWith_readWordDelegationFor (F : PrimeOrderGroupFamily)
    (d : F.Desc) (pkO : F.Carrier d) (c : ℕ) (del : WordDelegation) :
    verifyDelegationWith (F.generator d) pkO (c : ZMod (F.order d))
        (readWordDelegationFor F d pkO c del) = true ↔
      F.encode d ((del.respSigma : ZMod (F.order d)) • F.generator d -
        (c : ZMod (F.order d)) • pkO) = del.commitK := by
  let g := F.generator d
  let k₀ := (del.respSigma : ZMod (F.order d)) • g - (c : ZMod (F.order d)) • pkO
  have hacc : ∀ K : F.Carrier d,
      verifyDelegationWith g pkO (c : ZMod (F.order d)) ⟨del.warrant, K, del.respSigma⟩ = true ↔
        K = k₀ := by
    intro K
    change (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod (F.order d))) g).Accepts
      pkO K (c : ZMod (F.order d)) (del.respSigma : ZMod (F.order d)) ↔ K = k₀
    rw [SigmaProtocol.schnorr_accepts_iff]
    simp only [Function.Embedding.refl_apply, k₀]
    exact ⟨fun h => eq_sub_of_add_eq h.symm, fun h => by rw [h, sub_add_cancel]⟩
  dsimp only [readWordDelegationFor]
  rw [hacc]
  split_ifs with h
  · simp [h, k₀, g]
  · simp [h, k₀, g, F.generator_ne_zero d]

private theorem wordDelegationForkWins_iff (F : PrimeOrderGroupFamily)
    (Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d))
    (d : F.Desc) (pkO : F.Carrier d) (tr : WordDelegationForkTranscript) :
    let g := F.generator d
    let trT := readDelegationForkTranscript F Hw d pkO tr
    decide
      ((tr.c₁ : ZMod (F.order d)) ≠ tr.c₂ ∧
        tr.del₁.commitK = tr.del₂.commitK ∧
        F.encode d ((tr.del₁.respSigma : ZMod (F.order d)) • g - (tr.c₁ : ZMod (F.order d)) • pkO) =
          tr.del₁.commitK ∧
        F.encode d ((tr.del₂.respSigma : ZMod (F.order d)) • g - (tr.c₂ : ZMod (F.order d)) • pkO) =
          tr.del₂.commitK) =
      decide
        ((wordSetup F Hw d).g ≠ 0 ∧ trT.c₁ ≠ trT.c₂ ∧ trT.del₁.commitK = trT.del₂.commitK ∧
          verifyDelegationWith (wordSetup F Hw d).g pkO trT.c₁ trT.del₁ = true ∧
          verifyDelegationWith (wordSetup F Hw d).g pkO trT.c₂ trT.del₂ = true) := by
  dsimp only
  apply decide_eq_decide.mpr
  simp only [readDelegationForkTranscript, verifyDelegationWith_readWordDelegationFor]
  constructor
  · rintro ⟨hc, hk, h₁, h₂⟩
    refine ⟨F.generator_ne_zero d, hc, ?_, h₁, h₂⟩
    simp only [readWordDelegationFor, h₁, h₂, ↓reduceIte]
    exact F.encode_injective d (h₁.trans (hk.trans h₂.symm))
  · rintro ⟨_, hc, hk, h₁, h₂⟩
    refine ⟨hc, ?_, h₁, h₂⟩
    simp only [readWordDelegationFor, h₁, h₂, ↓reduceIte] at hk
    rw [← h₁, ← h₂, hk]

private theorem wordDelegationForkToDlog_encode (F : PrimeOrderGroupFamily)
    (Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d))
    (A : WordDelegationForkAdversary F) (d : F.Desc) (n : ℕ) (pkO : F.Carrier d) :
    wordDelegationForkToDlog F A n (d, F.encode d pkO) =
      (fun x : ZMod (F.order d) => x.val.bits) <$>
        delegationForkToDlog (fun _ => wordSetup F Hw d)
          (fun m pk => readDelegationForkTranscript F Hw d pk <$> A m (d, F.encode d pk))
          n pkO := by
  simp only [wordDelegationForkToDlog, delegationForkToDlog, map_bind, bind_map_left, map_pure,
    extractOriginalSk, SigmaProtocol.linearExtract, readDelegationForkTranscript,
    readWordDelegationFor]

/-- Exact zero-loss reduction from `wordDelegationForkGame` to `F.discreteLogGame`: at each group
`d` drawn from `setup n`, this reduces through `wordDelegationForkToDlog_encode` and the typed
pointwise bound `succProbability_delegationForkGame_le`. -/
theorem succProbability_wordDelegationForkGame_le_discreteLogGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (A : WordDelegationForkAdversary F) (n : ℕ) :
    Game.succProbability (wordDelegationForkGame F setup A n) ≤
      Game.succProbability (F.discreteLogGame setup (wordDelegationForkToDlog F A) n) := by
  let Hw₀ : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d) := fun _ _ _ _ => 0
  let S (d : F.Desc) : ∀ _ : ℕ, Setup (F.order d) := fun _ => wordSetup F Hw₀ d
  let keyDist (d : F.Desc) : ∀ _ : ℕ, PMF (ZMod (F.order d)) :=
    fun _ => PMF.uniformOfFintype (ZMod (F.order d))
  let typedA (d : F.Desc) : DelegationForkAdversary (S d) :=
    fun m pk => readDelegationForkTranscript F Hw₀ d pk <$> A m (d, F.encode d pk)
  have hFork : wordDelegationForkGame F setup A n =
      (setup n).bind fun d => delegationForkGame (S d) (keyDist d) (typedA d) n := by
    simp only [wordDelegationForkGame, delegationForkGame_eq, Game.withSetup, typedA, keyDist, S,
      bind_map_left, ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, wordDelegationForkWins_iff F Hw₀]
  have hDL : F.discreteLogGame setup (wordDelegationForkToDlog F A) n =
      (setup n).bind fun d =>
        dlogRecoveryGame (S d) (keyDist d) (delegationForkToDlog (S d) (typedA d)) n := by
    simp only [PrimeOrderGroupFamily.discreteLogGame, dlogRecoveryGame, dlChallenge,
      Game.withSetup, wordDelegationForkToDlog_encode F Hw₀ A, S, keyDist, typedA,
      ofBits_bits, ZMod.natCast_zmod_val, pmf_norm, decide_eq_true (F.generator_ne_zero _),
      Bool.true_and]
  rw [hFork, hDL]
  exact Game.succProbability_bind_mono_on_support (setup n) fun d _ =>
    succProbability_delegationForkGame_le (S d) (keyDist d) (typedA d) n

/-- **Asymptotic supplied-delegation-fork discrete-log soundness**: under
`PrimeOrderGroupFamily.DiscreteLog`, every uniform strict-PPT adversary outputting a
`WordDelegationForkTranscript` wins `wordDelegationForkGame` with negligible probability.
(Supplied-fork soundness only; adaptive ROM rewinding remains open: `#640`, `#4088`, `#5293`,
`#5770`.) -/
theorem negligible_wordDelegationForkGame {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDL : F.DiscreteLog setup) {A : WordDelegationForkAdversary F}
    (hA : IsPPTOn F.encDiscreteLogInput encWordDelegationForkTranscript (fun x => A x.1 x.2)) :
    Negligible fun n => Game.succProbability (wordDelegationForkGame F setup A n) :=
  negligible_of_le (hDL (wordDelegationForkToDlog F A) (isPPTOn_wordDelegationForkToDlog F hA))
    (succProbability_wordDelegationForkGame_le_discreteLogGame F setup A)

/-! ### Word-level supplied-proxy-signature-fork game and certified reduction -/

/-- Word-level supplied-proxy-signature-fork adversary receiving `(n, ⟨d, pkO, pkP, del⟩)` and
outputting a `WordProxySigForkTranscript`. -/
abbrev WordProxySigForkAdversary (F : PrimeOrderGroupFamily) : Type :=
  ℕ → WordProxySigForkInput F → ProbComp WordProxySigForkTranscript

/-- Word-level supplied-proxy-signature-fork soundness game over `F : PrimeOrderGroupFamily`: draws
`d ← setup n` and uniform `skP : ZMod (F.order d)`, samples `sup ← delGen n d (F.encode d pkP)` for
`pkP = skP • g`, runs `A n ⟨d, F.encode d sup.pkO, F.encode d pkP, encodeWordDelegation F d
sup.del⟩`, and accepts when `sup.del` verifies and `A` outputs an accepting proxy-signature fork
sharing `(warrant, commitK, sigR)` under distinct challenges modulo `F.order d`. -/
@[expose] noncomputable def wordProxySigForkGame (F : PrimeOrderGroupFamily)
    (Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d))
    (setup : ℕ → PMF F.Desc)
    (delGen : ∀ (_n : ℕ) (d : F.Desc), List Bool → ProbComp (GroupSuppliedDelegation F d))
    (A : WordProxySigForkAdversary F) (n : ℕ) : Game := do
  let d ← setup n
  let skP ← PMF.uniformOfFintype (ZMod (F.order d))
  let g := F.generator d
  let pkP := skP • g
  let pkPWord := F.encode d pkP
  let sup ← ProbComp.eval (delGen n d pkPWord)
  let tr ← ProbComp.eval
    (A n ⟨d, F.encode d sup.pkO, pkPWord, encodeWordDelegation F d sup.del⟩)
  let pkProxy := proxyPubKey (Hw d) sup.pkO pkP sup.del.warrant sup.del.commitK
  return decide
    (verifyDelegation g (Hw d) sup.pkO pkP sup.del = true ∧
      (tr.e₁ : ZMod (F.order d)) ≠ tr.e₂ ∧
      tr.sig₁.warrant = sup.del.warrant ∧
      tr.sig₁.commitK = F.encode d sup.del.commitK ∧
      tr.sig₂.warrant = sup.del.warrant ∧
      tr.sig₂.commitK = F.encode d sup.del.commitK ∧
      tr.sig₁.sigR = tr.sig₂.sigR ∧
      F.encode d ((tr.sig₁.sigS : ZMod (F.order d)) • g - (tr.e₁ : ZMod (F.order d)) • pkProxy) =
        tr.sig₁.sigR ∧
      F.encode d ((tr.sig₂.sigS : ZMod (F.order d)) • g - (tr.e₂ : ZMod (F.order d)) • pkProxy) =
        tr.sig₂.sigR)

/-- Explicit word-level discrete-log extractor from a supplied-proxy-signature-fork adversary and
delegation generator: runs `sigForkToDlog` on the supplied delegation and word adversary transcript
projected into `wordSetup`, and outputs the extracted `ZMod (F.order input.1)` scalar in canonical
binary. -/
def wordSigForkToDlog (F : PrimeOrderGroupFamily)
    (delGen : ∀ (_n : ℕ) (d : F.Desc), List Bool → ProbComp (GroupSuppliedDelegation F d))
    (A : WordProxySigForkAdversary F) (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp (List Bool) :=
  (fun x : ZMod (F.order input.1) => x.val.bits) <$>
    sigForkToDlog (fun _ => wordSetup F (fun _ _ _ _ => 0) input.1)
      (fun m _ =>
        (fun sup : GroupSuppliedDelegation F input.1 =>
          (⟨sup.pkO, sup.del⟩ : SuppliedDelegation (wordSetup F (fun _ _ _ _ => 0) input.1))) <$>
          delGen m input.1 input.2)
      (fun m pkO _ del =>
        (fun tr =>
          ⟨tr.e₁, ⟨tr.sig₁.warrant, 0, 0, tr.sig₁.sigS⟩,
            tr.e₂, ⟨tr.sig₂.warrant, 0, 0, tr.sig₂.sigS⟩⟩) <$>
          A m ⟨input.1, F.encode input.1 pkO, input.2, encodeWordDelegation F input.1 del⟩)
      n 0

private theorem computableInPolyTime_wordSigExtract (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun (((_, d, _), wsup), tr) =>
        let q := F.order d
        let y := PrimeOrderGroupFamily.extractNatOrZero q tr.e₁ tr.sig₁.sigS tr.e₂ tr.sig₂.sigS
        ((y + q - wsup.del.respSigma % q) % q).bits :
        ((ℕ × F.Desc × List Bool) × WordSuppliedDelegation) × WordProxySigForkTranscript →
          List Bool)
      (encProd (encProd F.encDiscreteLogInput encWordSuppliedDelegation)
        encWordProxySigForkTranscript)
      encBits := by
  have hd : ComputableInPolyTime
      (fun (((_, d, _), _), _) => d :
        ((ℕ × F.Desc × List Bool) × WordSuppliedDelegation) × WordProxySigForkTranscript → F.Desc)
      (encProd (encProd F.encDiscreteLogInput encWordSuppliedDelegation)
        encWordProxySigForkTranscript) F.encDesc := by polytime
  have hq := F.computableInPolyTime_order.comp hd
  have hy := PrimeOrderGroupFamily.computableInPolyTime_extractNatOrZero hd
    (c := fun (_, tr) => tr.e₁) (z := fun (_, tr) => tr.sig₁.sigS)
    (c' := fun (_, tr) => tr.e₂) (z' := fun (_, tr) => tr.sig₂.sigS)
    (by polytime) (by polytime) (by polytime) (by polytime)
  have hresp : ComputableInPolyTime
      (fun ((_, wsup), _) => wsup.del.respSigma :
        ((ℕ × F.Desc × List Bool) × WordSuppliedDelegation) × WordProxySigForkTranscript → ℕ)
      (encProd (encProd F.encDiscreteLogInput encWordSuppliedDelegation)
        encWordProxySigForkTranscript) encNat := by polytime
  exact (ComputableInPolyTime.natBits.comp
    (((hy.binary_add' hq).binary_sub' (hresp.binary_mod' hq)).binary_mod' hq)).of_enc_eq
    fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ => rfl

/-- `wordSigForkToDlog` is uniform strict PPT whenever the encoded delegation generator and the
proxy-signature fork adversary are uniform strict PPT. -/
theorem isPPTOn_wordSigForkToDlog (F : PrimeOrderGroupFamily)
    {delGen : ∀ (_n : ℕ) (d : F.Desc), List Bool → ProbComp (GroupSuppliedDelegation F d)}
    {A : WordProxySigForkAdversary F}
    (hDelGen : IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pkP) => encGroupSuppliedDelegation F d <$> delGen n d pkP))
    (hA : IsPPTOn (encProd encUnary (encWordProxySigForkInput F)) encWordProxySigForkTranscript
      (fun x => A x.1 x.2)) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun x => wordSigForkToDlog F delGen A x.1 x.2) := by
  have hDelGenWord : IsPPTOn F.encDiscreteLogInput encWordSuppliedDelegation
      (fun (n, d, pkP) => encodeSuppliedDelegation F d <$> delGen n d pkP) :=
    hDelGen.congr_enc id (fun _ => rfl) fun ⟨n, d, pkP⟩ => by
      simp only [id_eq, ProbComp.eval_map, PMF.map_comp, Function.comp_def, encBits_apply,
        encWordSuppliedDelegation_encodeSuppliedDelegation]
  have hArg : ComputableInPolyTime
      (fun ((n, d, pkP), wsup) =>
        (n, (⟨d, wsup.pkO, pkP, wsup.del⟩ : WordProxySigForkInput F)) :
        (ℕ × F.Desc × List Bool) × WordSuppliedDelegation → ℕ × WordProxySigForkInput F)
      (encProd F.encDiscreteLogInput encWordSuppliedDelegation)
      (encProd encUnary (encWordProxySigForkInput F)) := by
    polytime
  have hStep := (hA.preprocess hArg).map_pair (computableInPolyTime_wordSigExtract F)
  refine (hDelGenWord.bind_pair hStep).congr fun ⟨n, d, pkP⟩ => ?_
  simp only [wordSigForkToDlog, sigForkToDlog, encodeSuppliedDelegation, encodeWordDelegation,
    map_bind, bind_map_left, map_pure, extractProxySignerSk, extractProxySk,
    SigmaProtocol.linearExtract, Function.Embedding.refl_apply, smul_eq_mul, extractSubNat_eq_val]

private def readWordProxySigFor (F : PrimeOrderGroupFamily)
    (Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d))
    (d : F.Desc) (sup : GroupSuppliedDelegation F d) (pkP : F.Carrier d)
    (e : ℕ) (sig : WordProxySig) : ProxySig (F.Carrier d) (List Bool) (F.order d) :=
  let g := F.generator d
  let pkProxy := proxyPubKey (Hw d) sup.pkO pkP sup.del.warrant sup.del.commitK
  let r₀ := (sig.sigS : ZMod (F.order d)) • g - (e : ZMod (F.order d)) • pkProxy
  ⟨sig.warrant,
    if sig.commitK = F.encode d sup.del.commitK then sup.del.commitK else sup.del.commitK + g,
    if F.encode d r₀ = sig.sigR then r₀ else r₀ + g,
    sig.sigS⟩

private def readProxySigForkTranscript (F : PrimeOrderGroupFamily)
    (Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d))
    (d : F.Desc) (sup : GroupSuppliedDelegation F d) (pkP : F.Carrier d)
    (tr : WordProxySigForkTranscript) : ProxySigForkTranscript (wordSetup F Hw d) :=
  ⟨tr.e₁, readWordProxySigFor F Hw d sup pkP tr.e₁ tr.sig₁,
    tr.e₂, readWordProxySigFor F Hw d sup pkP tr.e₂ tr.sig₂⟩

private theorem verifyProxySigWith_readWordProxySigFor (F : PrimeOrderGroupFamily)
    (Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d))
    (d : F.Desc) (sup : GroupSuppliedDelegation F d) (pkP : F.Carrier d)
    (e : ℕ) (sig : WordProxySig)
    (hw : sig.warrant = sup.del.warrant) (hk : sig.commitK = F.encode d sup.del.commitK) :
    verifyProxySigWith (F.generator d) (Hw d) sup.pkO pkP (e : ZMod (F.order d))
        (readWordProxySigFor F Hw d sup pkP e sig) = true ↔
      F.encode d ((sig.sigS : ZMod (F.order d)) • F.generator d -
        (e : ZMod (F.order d)) •
          proxyPubKey (Hw d) sup.pkO pkP sup.del.warrant sup.del.commitK) = sig.sigR := by
  let g := F.generator d
  let pkProxy := proxyPubKey (Hw d) sup.pkO pkP sup.del.warrant sup.del.commitK
  let r₀ := (sig.sigS : ZMod (F.order d)) • g - (e : ZMod (F.order d)) • pkProxy
  have hacc : ∀ R : F.Carrier d,
      verifyProxySigWith g (Hw d) sup.pkO pkP (e : ZMod (F.order d))
          ⟨sup.del.warrant, sup.del.commitK, R, sig.sigS⟩ = true ↔ R = r₀ := by
    intro R
    change (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod (F.order d))) g).Accepts
      pkProxy R (e : ZMod (F.order d)) (sig.sigS : ZMod (F.order d)) ↔ R = r₀
    rw [SigmaProtocol.schnorr_accepts_iff]
    simp only [Function.Embedding.refl_apply, r₀]
    exact ⟨fun h => eq_sub_of_add_eq h.symm, fun h => by rw [h, sub_add_cancel]⟩
  dsimp only [readWordProxySigFor]
  simp only [hw, hk, ↓reduceIte]
  rw [hacc]
  split_ifs with h
  · simp [h, r₀, pkProxy, g]
  · simp [h, r₀, pkProxy, g, F.generator_ne_zero d]

private theorem commitK_readWordProxySigFor_eq_iff (F : PrimeOrderGroupFamily)
    (Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d))
    (d : F.Desc) (sup : GroupSuppliedDelegation F d) (pkP : F.Carrier d)
    (e : ℕ) (sig : WordProxySig) :
    (readWordProxySigFor F Hw d sup pkP e sig).commitK = sup.del.commitK ↔
      sig.commitK = F.encode d sup.del.commitK := by
  dsimp only [readWordProxySigFor]
  split_ifs with h
  · simp [h]
  · simp [h, F.generator_ne_zero d]

private theorem wordProxySigForkWins_iff (F : PrimeOrderGroupFamily)
    (Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d))
    (d : F.Desc) (sup : GroupSuppliedDelegation F d) (pkP : F.Carrier d)
    (tr : WordProxySigForkTranscript) :
    let g := F.generator d
    let pkProxy := proxyPubKey (Hw d) sup.pkO pkP sup.del.warrant sup.del.commitK
    let trT := readProxySigForkTranscript F Hw d sup pkP tr
    decide
      (verifyDelegation g (Hw d) sup.pkO pkP sup.del = true ∧
        (tr.e₁ : ZMod (F.order d)) ≠ tr.e₂ ∧
        tr.sig₁.warrant = sup.del.warrant ∧
        tr.sig₁.commitK = F.encode d sup.del.commitK ∧
        tr.sig₂.warrant = sup.del.warrant ∧
        tr.sig₂.commitK = F.encode d sup.del.commitK ∧
        tr.sig₁.sigR = tr.sig₂.sigR ∧
        F.encode d ((tr.sig₁.sigS : ZMod (F.order d)) • g - (tr.e₁ : ZMod (F.order d)) • pkProxy) =
          tr.sig₁.sigR ∧
        F.encode d ((tr.sig₂.sigS : ZMod (F.order d)) • g - (tr.e₂ : ZMod (F.order d)) • pkProxy) =
          tr.sig₂.sigR) =
      decide
        ((wordSetup F Hw d).g ≠ 0 ∧
          verifyDelegation (wordSetup F Hw d).g (wordSetup F Hw d).Hw sup.pkO pkP sup.del = true ∧
          trT.e₁ ≠ trT.e₂ ∧ trT.sig₁.warrant = sup.del.warrant ∧
          trT.sig₁.commitK = sup.del.commitK ∧ trT.sig₁.warrant = trT.sig₂.warrant ∧
          trT.sig₁.commitK = trT.sig₂.commitK ∧ trT.sig₁.sigR = trT.sig₂.sigR ∧
          verifyProxySigWith (wordSetup F Hw d).g (wordSetup F Hw d).Hw sup.pkO pkP trT.e₁
            trT.sig₁ = true ∧
          verifyProxySigWith (wordSetup F Hw d).g (wordSetup F Hw d).Hw sup.pkO pkP trT.e₂
            trT.sig₂ = true) := by
  dsimp only
  apply decide_eq_decide.mpr
  simp only [readProxySigForkTranscript]
  constructor
  · rintro ⟨hdel, he, hw₁, hk₁, hw₂, hk₂, hr, h₁, h₂⟩
    have hk₁' := (commitK_readWordProxySigFor_eq_iff F Hw d sup pkP tr.e₁ tr.sig₁).mpr hk₁
    have hk₂' := (commitK_readWordProxySigFor_eq_iff F Hw d sup pkP tr.e₂ tr.sig₂).mpr hk₂
    refine ⟨F.generator_ne_zero d, hdel, he, hw₁, hk₁', hw₁.trans hw₂.symm, hk₁'.trans hk₂'.symm,
      ?_, (verifyProxySigWith_readWordProxySigFor F Hw d sup pkP tr.e₁ tr.sig₁ hw₁ hk₁).mpr h₁,
      (verifyProxySigWith_readWordProxySigFor F Hw d sup pkP tr.e₂ tr.sig₂ hw₂ hk₂).mpr h₂⟩
    simp only [readWordProxySigFor, h₁, h₂, ↓reduceIte]
    exact F.encode_injective d (h₁.trans (hr.trans h₂.symm))
  · rintro ⟨_, hdel, he, hw₁, hk₁', hweq, hkeq, hr, hv₁, hv₂⟩
    have hw₂ := hweq.symm.trans hw₁
    have hk₁ := (commitK_readWordProxySigFor_eq_iff ..).mp hk₁'
    have hk₂ := (commitK_readWordProxySigFor_eq_iff ..).mp (hkeq.symm.trans hk₁')
    have h₁ := (verifyProxySigWith_readWordProxySigFor F Hw d sup pkP tr.e₁ tr.sig₁ hw₁ hk₁).mp hv₁
    have h₂ := (verifyProxySigWith_readWordProxySigFor F Hw d sup pkP tr.e₂ tr.sig₂ hw₂ hk₂).mp hv₂
    refine ⟨hdel, he, hw₁, hk₁, hw₂, hk₂, ?_, h₁, h₂⟩
    simp only [readWordProxySigFor, h₁, h₂, ↓reduceIte] at hr
    rw [← h₁, ← h₂, hr]

private theorem wordSigForkToDlog_encode (F : PrimeOrderGroupFamily)
    (Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d))
    (delGen : ∀ (_n : ℕ) (d : F.Desc), List Bool → ProbComp (GroupSuppliedDelegation F d))
    (A : WordProxySigForkAdversary F) (d : F.Desc) (n : ℕ) (pkP : F.Carrier d) :
    wordSigForkToDlog F delGen A n (d, F.encode d pkP) =
      (fun x : ZMod (F.order d) => x.val.bits) <$>
        sigForkToDlog (fun _ => wordSetup F Hw d)
          (fun m pk =>
            (fun sup : GroupSuppliedDelegation F d =>
              (⟨sup.pkO, sup.del⟩ : SuppliedDelegation (wordSetup F Hw d))) <$>
              delGen m d (F.encode d pk))
          (fun m pkO pk del =>
            readProxySigForkTranscript F Hw d ⟨pkO, del⟩ pk <$>
              A m ⟨d, F.encode d pkO, F.encode d pk, encodeWordDelegation F d del⟩)
          n pkP := by
  simp only [wordSigForkToDlog, sigForkToDlog, map_bind, bind_map_left, map_pure,
    extractProxySignerSk, extractProxySk, SigmaProtocol.linearExtract, readProxySigForkTranscript,
    readWordProxySigFor]

/-- Exact zero-loss reduction from `wordProxySigForkGame` to `F.discreteLogGame`: at each group `d`
drawn from `setup n`, this reduces through `wordSigForkToDlog_encode` and the typed pointwise bound
`succProbability_proxySigForkGame_le`. -/
theorem succProbability_wordProxySigForkGame_le_discreteLogGame (F : PrimeOrderGroupFamily)
    (Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d))
    (setup : ℕ → PMF F.Desc)
    (delGen : ∀ (_n : ℕ) (d : F.Desc), List Bool → ProbComp (GroupSuppliedDelegation F d))
    (A : WordProxySigForkAdversary F) (n : ℕ) :
    Game.succProbability (wordProxySigForkGame F Hw setup delGen A n) ≤
      Game.succProbability (F.discreteLogGame setup (wordSigForkToDlog F delGen A) n) := by
  let S (d : F.Desc) : ∀ _ : ℕ, Setup (F.order d) := fun _ => wordSetup F Hw d
  let keyDist (d : F.Desc) : ∀ _ : ℕ, PMF (ZMod (F.order d)) :=
    fun _ => PMF.uniformOfFintype (ZMod (F.order d))
  let typedDelGen (d : F.Desc) : ∀ _ : ℕ, (S d 0).G → ProbComp (SuppliedDelegation (S d 0)) :=
    fun m pk =>
      (fun sup : GroupSuppliedDelegation F d =>
        (⟨sup.pkO, sup.del⟩ : SuppliedDelegation (S d 0))) <$> delGen m d (F.encode d pk)
  let typedA (d : F.Desc) : ProxySigForkAdversary (S d) :=
    fun m pkO pk del =>
      readProxySigForkTranscript F Hw d ⟨pkO, del⟩ pk <$>
        A m ⟨d, F.encode d pkO, F.encode d pk, encodeWordDelegation F d del⟩
  have hFork : wordProxySigForkGame F Hw setup delGen A n =
      (setup n).bind fun d =>
        proxySigForkGame (S d) (typedDelGen d) (keyDist d) (typedA d) n := by
    simp only [wordProxySigForkGame, proxySigForkGame_eq, Game.withSetup, typedDelGen, typedA,
      keyDist, S, bind_map_left, ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, wordProxySigForkWins_iff F Hw]
  have hDL : F.discreteLogGame setup (wordSigForkToDlog F delGen A) n =
      (setup n).bind fun d =>
        dlogRecoveryGame (S d) (keyDist d) (sigForkToDlog (S d) (typedDelGen d) (typedA d)) n := by
    simp only [PrimeOrderGroupFamily.discreteLogGame, dlogRecoveryGame, dlChallenge,
      Game.withSetup, wordSigForkToDlog_encode F Hw delGen A, S, keyDist, typedDelGen, typedA,
      ofBits_bits, ZMod.natCast_zmod_val, pmf_norm, decide_eq_true (F.generator_ne_zero _),
      Bool.true_and]
  rw [hFork, hDL]
  exact Game.succProbability_bind_mono_on_support (setup n) fun d _ =>
    succProbability_proxySigForkGame_le (S d) (typedDelGen d) (keyDist d) (typedA d) n

/-- **Asymptotic supplied-proxy-signature-fork discrete-log soundness**: under
`PrimeOrderGroupFamily.DiscreteLog`, for any uniform strict-PPT delegation generator `delGen`,
every uniform strict-PPT adversary outputting a `WordProxySigForkTranscript` wins
`wordProxySigForkGame` with negligible probability. (Supplied-fork soundness only; adaptive ROM
rewinding remains open: `#640`, `#4088`, `#5293`, `#5770`.) -/
theorem negligible_wordProxySigForkGame {F : PrimeOrderGroupFamily}
    {Hw : ∀ d, List Bool → F.Carrier d → F.Carrier d → ZMod (F.order d)}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {delGen : ∀ (_n : ℕ) (d : F.Desc), List Bool → ProbComp (GroupSuppliedDelegation F d)}
    {A : WordProxySigForkAdversary F}
    (hDelGen : IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pkP) => encGroupSuppliedDelegation F d <$> delGen n d pkP))
    (hA : IsPPTOn (encProd encUnary (encWordProxySigForkInput F)) encWordProxySigForkTranscript
      (fun x => A x.1 x.2)) :
    Negligible fun n => Game.succProbability (wordProxySigForkGame F Hw setup delGen A n) :=
  negligible_of_le
    (hDL (wordSigForkToDlog F delGen A) (isPPTOn_wordSigForkToDlog F hDelGen hA))
    (succProbability_wordProxySigForkGame_le_discreteLogGame F Hw setup delGen A)

end Cslib.Crypto.Protocols.ProxySignature
