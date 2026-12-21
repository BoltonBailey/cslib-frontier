/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds

/-!
# Non-Interactive Plookup over KZG: Algebraic ROM Queries, Cache Handlers, and Conflict Detection

Original formalization (Part 2 of the word-level / bit-string Fiat–Shamir compilation toward
`#13158` Item 3) defining algebraic random-oracle queries and proofs (`PlookupFSAlgQuery`,
`PlookupFSAlgProof`), the algebraic ROM prover interface (`PlookupFSAlgebraicProver` and its
separate PPT predicate `PlookupFSAlgebraicProver.IsPPT`), the ideal/word-level random-oracle
cache handlers (`fsSoundStep`, `fsCacheStep`, `fsSampleExpStep`), and commitment-conflict
detection (`evalModWord`, `pairConflictPoint`).

## Scope

Key model boundaries of this module:

* **Relation to `CslibFrontier.Crypto.Protocols.Plookup.FiatShamir`**: `Plookup.FiatShamir` treats
  the algebraic / known-polynomial `Q`-query lazy-ROM model over group elements and `DegBoundPoly`;
  this module and `Plookup.FiatShamir.BadCache` stage the bit-string word-level algebraic-query
  types, cache-projection handlers, and bad-cache analysis for the computational PPT
  AGM-to-`QSDHHard` Fiat–Shamir reduction under `#13158` (with `plookupFSSoundGame`,
  `IsPlookupFSCheat`, and the PPT transcript-binding reduction `plookupFSToTranscriptBind` plus
  correctness and soundness proofs staged for Part 3 in `GoodCache.lean` and `FiatShamir.lean`).
* **Algebraic prover separation**: `PlookupFSAlgebraicProver` carries only the oracle computation
  `run`; the uniform strict-PPT requirement is stated separately by
  `PlookupFSAlgebraicProver.IsPPT`.
* **No primary-source locator claims**: `[GabizonWilliamson2020]` and `[FiatShamir1986]` are
  background references motivating an original formalization under `#13158`; no primary-source
  section/page locators or `register_result` entry are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.PlookupFSAlgQuery`, `PlookupFSAlgQuery.toFSQuery`,
  `decodePlookupFSAlgQuery`: algebraic query words, RO-key projection, and strict decoder.
* `Cslib.Crypto.Protocols.Plookup.PlookupFSAlgProof`: non-interactive proof with AGM coefficients.
* `Cslib.Crypto.Protocols.Plookup.PlookupFSAlgebraicProver`,
  `PlookupFSAlgebraicProver.IsPPT`: algebraic ROM prover interface and uniform strict-PPT predicate.
* `Cslib.Crypto.Protocols.Plookup.isValidKZGAlgRepWord`, `isValidAlgQueryWord`, `fsSoundStep`:
  word-level algebraic representation checks and lazy-ROM soundness oracle handler.
* `Cslib.Crypto.Protocols.Plookup.FSCacheWord`, `fsCacheStep`, `fsSampleExpStep`:
  word-level random-oracle cache and `sampleExp`-backed step handler.
* `Cslib.Crypto.Protocols.Plookup.evalModWord`, `pairConflictPoint`:
  word-level synthetic evaluation and commitment-representation conflict detector.

## Main results

* `Cslib.Crypto.Protocols.Plookup.decodePlookupFSAlgQuery_eq_some_iff`: canonical decoding iff.
* `Cslib.Crypto.Protocols.Plookup.fsCacheStep_eq_sound`: agreement of `fsCacheStep` with canonical
  decoding and `isValidAlgQueryWord`.
* `Cslib.Crypto.Protocols.Plookup.fsSampleExpStep_eval_eq`: evaluation semantics of
  `fsSampleExpStep` as `PMF.map` over `P.G₀.sampleExp`.

## References

Background references motivating Fiat–Shamir KZG-Plookup (primary-source text was not inspected for
theorem or section locators; this formalization is original):

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [A. Fiat and A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986], CRYPTO 1986.
-/

namespace Cslib.Crypto.Protocols.Plookup

open Probability RandomOracle Turing.MultiTapeTM
open Cslib.Crypto Protocols.KZG

/-- Algebraic-annotated Fiat–Shamir oracle query submitted by an AGM prover. The random oracle
evaluates strictly on `toFSQuery`, ignoring coefficient lists. -/
public inductive PlookupFSAlgQuery where
  /-- Round-1 `β` query carrying coefficients for `(commF, commH₁, commH₂)`. -/
  | beta (pubBytes commF commH₁ commH₂ : List Bool) (coeffsF coeffsH₁ coeffsH₂ : List ℕ)
  /-- Round-1 `γ` query carrying coefficients for `(commF, commH₁, commH₂)`. -/
  | gamma (pubBytes commF commH₁ commH₂ : List Bool) (coeffsF coeffsH₁ coeffsH₂ : List ℕ)
  /-- Round-2 `v` query carrying coefficients additionally for `commZ`. -/
  | v (pubBytes commF commH₁ commH₂ commZ : List Bool)
      (coeffsF coeffsH₁ coeffsH₂ coeffsZ : List ℕ)
  /-- Round-3 `ζ` query carrying coefficients additionally for `commQ`. -/
  | zeta (pubBytes commF commH₁ commH₂ commZ commQ : List Bool)
      (coeffsF coeffsH₁ coeffsH₂ coeffsZ coeffsQ : List ℕ)
  deriving DecidableEq

/-- Bit-string encoding, total decoder, and sum equivalence for `PlookupFSAlgQuery`. -/
dec_inductive encPlookupFSAlgQuery plookupFSAlgQueryDecoder plookupFSAlgQueryEquiv :
    PlookupFSAlgQuery where
  | beta : Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits,
      (Decoder.list Decoder.nat), (Decoder.list Decoder.nat), (Decoder.list Decoder.nat)
  | gamma : Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits,
      (Decoder.list Decoder.nat), (Decoder.list Decoder.nat), (Decoder.list Decoder.nat)
  | v : Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits,
      (Decoder.list Decoder.nat), (Decoder.list Decoder.nat), (Decoder.list Decoder.nat),
      (Decoder.list Decoder.nat)
  | zeta : Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits,
      (Decoder.list Decoder.nat), (Decoder.list Decoder.nat), (Decoder.list Decoder.nat),
      (Decoder.list Decoder.nat), (Decoder.list Decoder.nat)

public section

/-- Non-interactive Plookup proof paired with algebraic SRS representations for all five prover
commitments. -/
@[ext] structure PlookupFSAlgProof where
  /-- Underlying public proof. -/
  proof : PlookupFSProof
  /-- Coefficient representation of `proof.commF`. -/
  coeffsF : List ℕ
  /-- Coefficient representation of `proof.commH₁`. -/
  coeffsH₁ : List ℕ
  /-- Coefficient representation of `proof.commH₂`. -/
  coeffsH₂ : List ℕ
  /-- Coefficient representation of `proof.commZ`. -/
  coeffsZ : List ℕ
  /-- Coefficient representation of `proof.commQ`. -/
  coeffsQ : List ℕ

/-- Framed bit-string encoding of `PlookupFSAlgProof`. -/
enc_structure encPlookupFSAlgProof : PlookupFSAlgProof where
  proof : encPlookupFSProof,
  coeffsF : (encList encNat),
  coeffsH₁ : (encList encNat),
  coeffsH₂ : (encList encNat),
  coeffsZ : (encList encNat),
  coeffsQ : (encList encNat)

/-- Project the round-1 algebraic commitments onto `Plookup.AGM.PlookupAlgCommit₁`. -/
@[expose] def PlookupFSAlgProof.toCommit₁ (a : PlookupFSAlgProof) : PlookupAlgCommit₁ where
  commF := a.proof.commF
  coeffsF := a.coeffsF
  commH₁ := a.proof.commH₁
  coeffsH₁ := a.coeffsH₁
  commH₂ := a.proof.commH₂
  coeffsH₂ := a.coeffsH₂
  state := []

/-- Project the round-2 algebraic commitment onto `Plookup.AGM.PlookupAlgCommit₂`. -/
@[expose] def PlookupFSAlgProof.toCommit₂ (a : PlookupFSAlgProof) : PlookupAlgCommit₂ where
  commZ := a.proof.commZ
  coeffsZ := a.coeffsZ
  state := []

/-- Project the round-3 algebraic commitment onto `Plookup.AGM.PlookupAlgCommit₃`. -/
@[expose] def PlookupFSAlgProof.toCommit₃ (a : PlookupFSAlgProof) : PlookupAlgCommit₃ where
  commQ := a.proof.commQ
  coeffsQ := a.coeffsQ
  state := []

/-- Strip all algebraic coefficient representations, leaving only the pure commitment query key
hashed by the random oracle. -/
@[expose] def PlookupFSAlgQuery.toFSQuery : PlookupFSAlgQuery → PlookupFSQuery
  | .beta p f h1 h2 _ _ _ => .beta p f h1 h2
  | .gamma p f h1 h2 _ _ _ => .gamma p f h1 h2
  | .v p f h1 h2 z _ _ _ _ => .v p f h1 h2 z
  | .zeta p f h1 h2 z q _ _ _ _ _ => .zeta p f h1 h2 z q

/-- Strict canonical word decoder for `PlookupFSAlgQuery` returning `none` on malformed input. -/
def decodePlookupFSAlgQuery (w : List Bool) : Option PlookupFSAlgQuery :=
  (PartialDecoder.ofDecoder plookupFSAlgQueryDecoder).decode w

/-- Canonical decoding succeeds with `some q` iff `w` is the canonical encoding of `q`. -/
theorem decodePlookupFSAlgQuery_eq_some_iff (w : List Bool) (q : PlookupFSAlgQuery) :
    decodePlookupFSAlgQuery w = some q ↔ encPlookupFSAlgQuery q = w :=
  (PartialDecoder.ofDecoder plookupFSAlgQueryDecoder).decode_eq_some_iff w q

end

section SoundnessModelAndReduction

open Cslib.Crypto Cslib.Probability Cslib.ProbOracleComp
open Turing.MultiTapeTM Cslib.Encoding

public section

/-- Algebraic + ROM prover interface for Fiat–Shamir Plookup, issuing `PlookupFSAlgQuery`-encoded
oracle calls and outputting a proof together with explicit KZG commitment coefficient lists
(see `PlookupFSAlgebraicProver.IsPPT` for the separate uniform strict-PPT predicate). -/
structure PlookupFSAlgebraicProver (P : PairingGroupFamily) where
  /-- Prover algorithm parameterized by security parameter `n` and public instance `pub`. -/
  run : ℕ → PlookupKZGPublicInput P → FunctionOracleComp Unit PlookupFSAlgProof

/-- A Fiat–Shamir algebraic prover is PPT if `run` is oracle-PPT in `(n, pub)`. -/
@[expose] def PlookupFSAlgebraicProver.IsPPT {P : PairingGroupFamily}
    (prover : PlookupFSAlgebraicProver P) : Prop :=
  IsOraclePPTOn (encProd encUnary (encPlookupKZGPublicInput P)) encPlookupFSAlgProof
    fun x => prover.run x.1 x.2

/-- Commitment/coefficient pairs declared in an algebraic Fiat–Shamir proof. -/
@[expose] def PlookupFSAlgProof.commitPairs (alg : PlookupFSAlgProof) :
    List (List Bool × List ℕ) :=
  [(alg.proof.commF, alg.coeffsF), (alg.proof.commH₁, alg.coeffsH₁),
   (alg.proof.commH₂, alg.coeffsH₂), (alg.proof.commZ, alg.coeffsZ),
   (alg.proof.commQ, alg.coeffsQ)]

/-- Commitment/coefficient pairs carried in an algebraic Fiat–Shamir oracle query. -/
@[expose] def PlookupFSAlgQuery.commitPairs : PlookupFSAlgQuery → List (List Bool × List ℕ)
  | .beta _ f h1 h2 cF cH1 cH2 => [(f, cF), (h1, cH1), (h2, cH2)]
  | .gamma _ f h1 h2 cF cH1 cH2 => [(f, cF), (h1, cH1), (h2, cH2)]
  | .v _ f h1 h2 z cF cH1 cH2 cZ => [(f, cF), (h1, cH1), (h2, cH2), (z, cZ)]
  | .zeta _ f h1 h2 z q cF cH1 cH2 cZ cQ =>
      [(f, cF), (h1, cH1), (h2, cH2), (z, cZ), (q, cQ)]

/-- Challenge algebraic queries corresponding to the commitments in `alg.proof`. -/
@[expose] def PlookupFSAlgProof.toChallengeAlgQueries (pubBytes : List Bool)
    (alg : PlookupFSAlgProof) :
    PlookupFSAlgQuery × PlookupFSAlgQuery × PlookupFSAlgQuery × PlookupFSAlgQuery :=
  ( .beta pubBytes alg.proof.commF alg.proof.commH₁ alg.proof.commH₂
      alg.coeffsF alg.coeffsH₁ alg.coeffsH₂,
    .gamma pubBytes alg.proof.commF alg.proof.commH₁ alg.proof.commH₂
      alg.coeffsF alg.coeffsH₁ alg.coeffsH₂,
    .v pubBytes alg.proof.commF alg.proof.commH₁ alg.proof.commH₂ alg.proof.commZ
      alg.coeffsF alg.coeffsH₁ alg.coeffsH₂ alg.coeffsZ,
    .zeta pubBytes alg.proof.commF alg.proof.commH₁ alg.proof.commH₂ alg.proof.commZ
      alg.proof.commQ alg.coeffsF alg.coeffsH₁ alg.coeffsH₂ alg.coeffsZ alg.coeffsQ )

/-- Boolean check that `(comm, coeffs)` is a valid degree-`≤ tSrs` KZG algebraic
representation relative to `powers`. -/
@[expose] def isValidKZGAlgRepWord (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ)
    (powers : List (List Bool)) (comm : List Bool) (coeffs : List ℕ) : Bool :=
  decide (coeffs.length ≤ tSrs + 1) && (comm == P.G₀.groupMsmWord desc coeffs powers)

/-- Boolean check that every commitment pair inside an algebraic query is a valid KZG
algebraic representation. -/
@[expose] def isValidAlgQueryWord (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ)
    (powers : List (List Bool)) (q : PlookupFSAlgQuery) : Bool :=
  q.commitPairs.all fun p => isValidKZGAlgRepWord P desc tSrs powers p.1 p.2

/-- Ideal ROM oracle handler for Fiat–Shamir Plookup soundness, validating algebraic query
representations before querying `Cslib.memoize` on `aq.toFSQuery`. -/
@[expose] noncomputable def fsSoundStep (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ)
    (powers : List (List Bool)) (_op : Unit) (argBits : List Bool)
    (cache : List (PlookupFSQuery × ZMod (P.G₀.order desc))) :
    PMF (List Bool × List (PlookupFSQuery × ZMod (P.G₀.order desc))) :=
  haveI : NeZero (P.G₀.order desc) := ⟨Nat.Prime.ne_zero (P.G₀.prime_order desc)⟩
  let dist : PlookupFSQuery → PMF (ZMod (P.G₀.order desc)) :=
    fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  match decodePlookupFSAlgQuery argBits with
  | some aq =>
      if isValidAlgQueryWord P desc tSrs powers aq then
        (memoize dist aq.toFSQuery cache).map fun p => (encNat p.1.val, p.2)
      else PMF.pure (encNat 0, cache)
  | none => PMF.pure (encNat 0, cache)

private theorem evalPowers_foldl_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (l : List (ℕ × List Bool)) (hl : ∀ p ∈ l, p.2 ∈ Set.range (F.encode d))
    (init : F.Carrier d) :
    F.cappedAddFold (F.elemLenBound d) d (F.encode d init)
        (l.map fun p => F.smul (d, p.1, p.2)) =
      List.foldl (fun acc p => F.add (d, acc, F.smul (d, p.1, p.2))) (F.encode d init) l := by
  induction l generalizing init with
  | nil => simp [PrimeOrderGroupFamily.cappedAddFold_nil]
  | cons p ps ih =>
      rcases hl p (by simp) with ⟨x, hx⟩
      have hsm : F.smul (d, p.1, p.2) = F.encode d ((p.1 : ZMod (F.order d)) • x) := by
        simpa [hx] using F.smul_encode d p.1 x
      have hadd :
          F.add (d, F.encode d init, F.smul (d, p.1, p.2)) =
            F.encode d (init + (p.1 : ZMod (F.order d)) • x) := by
        rw [hsm, F.add_encode]
      have hlen : (F.add (d, F.encode d init, F.smul (d, p.1, p.2))).length ≤ F.elemLenBound d := by
        rw [hadd]
        exact F.length_encode_le_elemLenBound d _
      simp only [List.map_cons, PrimeOrderGroupFamily.cappedAddFold_cons, hlen, ↓reduceIte]
      simpa [List.foldl_cons, hadd] using ih (fun q hq => hl q (by simp [hq])) _

private theorem evalPowers_eq_groupMsmWord (F : PrimeOrderGroupFamily) (d : F.Desc)
    (scalars : List ℕ) (elems : List (List Bool))
    (he : ∀ e ∈ elems, e ∈ Set.range (F.encode d)) :
    F.evalPowers (F.elemLenBound d) d scalars elems = F.groupMsmWord d scalars elems := by
  refine evalPowers_foldl_eq F d (scalars.zip elems) (fun p hp => ?_) 0
  exact he p.2 (List.of_mem_zip hp).2

private noncomputable def isValidKZGAlgRepBounded (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (powers : List (List Bool)) (comm : List Bool) (coeffs : List ℕ) : Bool :=
  decide (coeffs.length ≤ powers.length) &&
    (comm == P.G₀.evalPowers (P.G₀.elemLenBound desc) desc coeffs powers)

private noncomputable def isValidAlgQueryBounded (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (powers : List (List Bool)) (q : PlookupFSAlgQuery) : Bool :=
  q.commitPairs.all fun (c, cs) => isValidKZGAlgRepBounded P desc powers c cs

private theorem isValidAlgQueryBounded_eq (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc)) (q : PlookupFSAlgQuery) :
    isValidAlgQueryBounded P desc powers q = isValidAlgQueryWord P desc tSrs powers q := by
  simp only [isValidAlgQueryBounded, isValidAlgQueryWord, isValidKZGAlgRepBounded,
    isValidKZGAlgRepWord, hlen, evalPowers_eq_groupMsmWord _ _ _ _ hp]

/-- Cache recording Fiat–Shamir oracle queries alongside the validated algebraic query words and
sampled challenges. -/
abbrev FSCacheWord := List (PlookupFSQuery × (PlookupFSAlgQuery × ℕ))

/-- Deterministic single step of the algebraic Fiat–Shamir random-oracle cache handler given a
freshly sampled candidate `sampleR`. -/
noncomputable def fsCacheStep (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (powers : List (List Bool)) (argBits : List Bool) (sampleR : ℕ)
    (cache : FSCacheWord) : List Bool × FSCacheWord :=
  let aq := plookupFSAlgQueryDecoder.decode argBits
  if (encPlookupFSAlgQuery aq == argBits) && isValidAlgQueryBounded P desc powers aq then
    let key := aq.toFSQuery
    match cache.lookup key with
    | some (_, r) => (encNat r, cache)
    | none => (encNat sampleR, (key, (aq, sampleR)) :: cache)
  else (encNat 0, cache)

/-- Sampler-backed single step of the algebraic Fiat–Shamir cache handler drawing from
`P.G₀.sampleExp`. -/
noncomputable def fsSampleExpStep (P : PairingGroupFamily) (n : ℕ) (desc : P.G₀.Desc)
    (powers : List (List Bool)) (argBits : List Bool) (cache : FSCacheWord) :
    ProbComp (List Bool × FSCacheWord) :=
  (fun r => fsCacheStep P desc powers argBits r cache) <$> P.G₀.sampleExp n desc

/-- Word-level polynomial evaluation modulo `q` via synthetic division at `x`. -/
@[expose] def evalModWord (q : ℕ) (cs : List ℕ) (x : ℕ) : ℕ :=
  (BonehBoyenSig.polyDivLinear q (PrimeOrderGroupFamily.negModNat q x) cs).2

/-- First evaluation index in `[0, powersLen)` where two algebraic representations of the same
commitment word disagree modulo `q`. -/
@[expose] def pairConflictPoint (q powersLen : ℕ) (p₁ p₂ : List Bool × List ℕ) : Option ℕ :=
  if p₁.1 == p₂.1 then
    (List.range powersLen).find? fun x => decide (evalModWord q p₁.2 x ≠ evalModWord q p₂.2 x)
  else none

/-- On valid length-`tSrs + 1` encoded power tables, `fsCacheStep` agrees with canonical decoding
and `isValidAlgQueryWord`. -/
theorem fsCacheStep_eq_sound (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ)
    (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc))
    (argBits : List Bool) (sampleR : ℕ) (cache : FSCacheWord) :
    fsCacheStep P desc powers argBits sampleR cache =
      match decodePlookupFSAlgQuery argBits with
      | some aq =>
          if isValidAlgQueryWord P desc tSrs powers aq then
            let key := aq.toFSQuery
            match cache.lookup key with
            | some (_, r) => (encNat r, cache)
            | none => (encNat sampleR, (key, (aq, sampleR)) :: cache)
          else (encNat 0, cache)
      | none => (encNat 0, cache) := by
  dsimp only [fsCacheStep]
  have hdec : (encPlookupFSAlgQuery (plookupFSAlgQueryDecoder.decode argBits) == argBits) = true ↔
      ∃ aq, decodePlookupFSAlgQuery argBits = some aq ∧
        aq = plookupFSAlgQueryDecoder.decode argBits := by
    constructor
    · intro h
      exact ⟨_, (decodePlookupFSAlgQuery_eq_some_iff argBits _).mpr (beq_iff_eq.mp h), rfl⟩
    · rintro ⟨aq, haq, rfl⟩
      exact beq_iff_eq.mpr ((decodePlookupFSAlgQuery_eq_some_iff argBits _).mp haq)
  cases h : decodePlookupFSAlgQuery argBits with
  | none =>
      have hf : (encPlookupFSAlgQuery (plookupFSAlgQueryDecoder.decode argBits) == argBits) =
          false := by
        rw [Bool.eq_false_iff]
        intro ht
        obtain ⟨aq, haq, _⟩ := hdec.mp ht
        simp [h] at haq
      rw [hf, Bool.false_and]
      rfl
  | some aq =>
      have haq := (decodePlookupFSAlgQuery_eq_some_iff argBits aq).mp h
      have heq : plookupFSAlgQueryDecoder.decode argBits = aq := by
        rw [← haq, plookupFSAlgQueryDecoder.decode_enc]
      have ht : (encPlookupFSAlgQuery (plookupFSAlgQueryDecoder.decode argBits) == argBits) =
          true := by
        simp [heq, haq]
      rw [ht, Bool.true_and, heq, isValidAlgQueryBounded_eq P desc tSrs powers hlen hp aq]
      rfl

/-- Evaluation semantics of `fsSampleExpStep` as `PMF.map` over `P.G₀.sampleExp`. -/
theorem fsSampleExpStep_eval_eq (P : PairingGroupFamily) (n : ℕ)
    (desc : P.G₀.Desc) (powers : List (List Bool)) (argBits : List Bool) (cache : FSCacheWord) :
    ProbComp.eval (fsSampleExpStep P n desc powers argBits cache) =
      (ProbComp.eval (P.G₀.sampleExp n desc)).map fun r =>
        fsCacheStep P desc powers argBits r cache := by
  simp [fsSampleExpStep]

end

end SoundnessModelAndReduction

end Cslib.Crypto.Protocols.Plookup
