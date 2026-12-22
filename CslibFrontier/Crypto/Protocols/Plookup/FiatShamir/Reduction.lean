/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Non-Interactive Plookup over KZG: Algebraic ROM Provers and Reduction

Original formalization of the word-level / bit-string algebraic random-oracle prover interface
(`PlookupFSAlgQuery`, `PlookupFSAlgProof`, `PlookupFSAlgebraicProver` and its separate PPT
predicate `PlookupFSAlgebraicProver.IsPPT`), the lazy-ROM soundness game (`plookupFSSoundGame`,
`IsPlookupFSCheat`), the ideal/word-level cache handlers (`fsSoundStep`, `fsCacheStep`,
`fsSampleExpStep`), commitment-conflict detection (`evalModWord`, `pairConflictPoint`,
`findDisagreeingRep`), and the uniform strict-PPT reduction (`plookupFSToTranscriptBind`,
`isPPT_plookupFSToTranscriptBind`) to `PlookupKZGTranscriptBindAdversary`.

## Scope

Key model boundaries of this module:

* **Relation to `CslibFrontier.Crypto.Protocols.Plookup.FiatShamir`**: `Plookup.FiatShamir` treats
  the algebraic / known-polynomial `Q`-query lazy-ROM model over group elements and `DegBoundPoly`;
  the `Plookup.FiatShamir.*` modules formalize the bit-string word-level algebraic-prover soundness
  game and uniform strict-PPT AGM-to-`QSDHHard` Fiat–Shamir reduction (reusing
  `buildAGMTranscriptBreak`, `boundedKZGOpenSlot`, and `Cslib.memoize`).
* **Algebraic prover separation**: `PlookupFSAlgebraicProver` carries only the oracle computation
  `run`; the uniform strict-PPT requirement is stated separately by
  `PlookupFSAlgebraicProver.IsPPT`.
* **Public-input binding and transcript-break output**: `plookupFSSoundGame` binds every random-
  oracle query to `pubBytes := encPlookupKZGPublicInput P pub` (covering the group description,
  SRS powers, `g1Gen`, `g1Tau`, `d`, `ω`, and lookup table). `plookupFSToTranscriptBind` either
  extracts two disagreeing algebraic representations for the same commitment word
  (`buildConflictBreak`) or pairs the prover's openings with honest openings computed from its
  algebraic representations (`buildHonestBreak`).
* **No primary-source locator claims**: `[GabizonWilliamson2020]` and `[FiatShamir1986]` are
  background references motivating an original formalization; no primary-source section/page
  locators or `register_result` entry are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.PlookupFSAlgQuery`, `PlookupFSAlgQuery.toFSQuery`,
  `decodePlookupFSAlgQuery`: algebraic query words, RO-key projection, and strict decoder.
* `Cslib.Crypto.Protocols.Plookup.PlookupFSAlgProof`: non-interactive proof with AGM coefficients.
* `Cslib.Crypto.Protocols.Plookup.PlookupFSAlgebraicProver`,
  `PlookupFSAlgebraicProver.IsPPT`: algebraic ROM prover interface and uniform strict-PPT predicate.
* `Cslib.Crypto.Protocols.Plookup.IsPlookupFSCheat`,
  `Cslib.Crypto.Protocols.Plookup.plookupFSSoundGame`: lazy-ROM + AGM soundness game via
  `Cslib.memoize`.
* `Cslib.Crypto.Protocols.Plookup.isValidKZGAlgRepWord`, `isValidAlgQueryWord`, `fsSoundStep`:
  word-level algebraic representation checks and lazy-ROM soundness oracle handler.
* `Cslib.Crypto.Protocols.Plookup.FSCacheWord`, `fsCacheStep`, `fsSampleExpStep`:
  word-level random-oracle cache and `sampleExp`-backed step handler.
* `Cslib.Crypto.Protocols.Plookup.evalModWord`, `pairConflictPoint`, `findDisagreeingRep`,
  `buildConflictBreak`, `buildHonestBreak`: commitment-conflict detection and break builders.
* `Cslib.Crypto.Protocols.Plookup.plookupFSToTranscriptBind`: uniform strict-PPT transcript-binding
  reduction.

## Main results

* `Cslib.Crypto.Protocols.Plookup.decodePlookupFSAlgQuery_eq_some_iff`: canonical decoding iff.
* `Cslib.Crypto.Protocols.Plookup.fsCacheStep_eq_sound`: agreement of `fsCacheStep` with canonical
  decoding and `isValidAlgQueryWord`.
* `Cslib.Crypto.Protocols.Plookup.fsSampleExpStep_eval_eq`,
  `Cslib.Crypto.Protocols.Plookup.fsRunProver_eval_eq`: evaluation semantics of the prover and
  cache-step samplers.
* `Cslib.Crypto.Protocols.Plookup.isPPT_plookupFSToTranscriptBind`: uniform strict-PPT preservation
  for `plookupFSToTranscriptBind`.

## References

Background references motivating Fiat–Shamir KZG-Plookup (primary-source text was not inspected for
theorem or section locators; this formalization is original):

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [A. Fiat and A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986], CRYPTO 1986.
-/

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Probability RandomOracle Turing.MultiTapeTM
open Cslib.Crypto Protocols.KZG
open scoped BigOperators ENNReal NNReal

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

/-- Winning cheat event for an algebraic prover in the Fiat–Shamir ROM soundness game. -/
@[expose] def IsPlookupFSCheat (P : PairingGroupFamily) (spec : PlookupKZGSpec P) (n : ℕ)
    (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) (pubBytes : List Bool)
    (algPrf : PlookupFSAlgProof) (ro : PlookupFSQuery → ZMod (P.G₀.order desc)) : Prop :=
  let q := P.G₀.order desc
  let tSrs := spec.tSrs n
  let d := spec.d n
  let ω : ZMod q := spec.ω n desc
  let t := plookupTableVec spec n desc
  let fPoly := Polynomial.ofNatCoeffList q algPrf.coeffsF
  IsValidPlookupAlgCommits P desc tSrs (P.G₀.powerTable desc tSrs τ)
      algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃ ∧
    plookupFSVerify P (tSrs := tSrs) τ d (spec.ω n desc) t pubBytes algPrf.proof ro ∧
      ∃ i : Fin (d + 1), fPoly.eval (ω ^ (i : ℕ)) ∉ Set.range t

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

/-- Assemble the public Plookup KZG instance from `spec` and a `q`-SDH challenge `inp`. -/
@[expose] def fsPubInput (P : PairingGroupFamily) (spec : PlookupKZGSpec P) (n : ℕ)
    (inp : BonehBoyenSig.QSDHInput P) : PlookupKZGPublicInput P :=
  { desc := inp.desc, g0Powers := inp.powers,
    g1Gen := P.G₁.encode inp.desc (P.G₁.generator inp.desc),
    g1Tau := inp.uWord, d := spec.d n, ω := spec.ω n inp.desc,
    table := spec.table n inp.desc }

/-- Fiat–Shamir ROM + AGM soundness game for Plookup. -/
@[expose] noncomputable def plookupFSSoundGame (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupFSAlgebraicProver P) (n : ℕ) : Game := do
  let desc ← spec.setup n
  let q := P.G₀.order desc
  let _ : NeZero q := ⟨Nat.Prime.ne_zero (P.G₀.prime_order desc)⟩
  let τ ← PMF.uniformOfFintype (ZMod q)
  let tSrs := spec.tSrs n
  let pub := fsPubInput P spec n
    ⟨desc, P.G₀.powerTable desc tSrs τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
  let pubBytes := (encPlookupKZGPublicInput P) pub
  let res ←
    ProbOracleComp.runWith (fun arg => fsSoundStep P desc tSrs pub.g0Powers arg.1 arg.2)
      (prover.run n pub) []
  let algPrf := res.1
  let cache₀ := res.2
  let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes algPrf.proof
  let dist : PlookupFSQuery → PMF (ZMod q) := fun _ => PMF.uniformOfFintype (ZMod q)
  let p₁ ← memoize dist kβ cache₀
  let p₂ ← memoize dist kγ p₁.2
  let p₃ ← memoize dist kv p₂.2
  let p₄ ← memoize dist kζ p₃.2
  let ro : PlookupFSQuery → ZMod q := fun k => (p₄.2.lookup k).getD 0
  let _ := Classical.propDecidable (IsPlookupFSCheat P spec n desc τ pubBytes algPrf ro)
  PMF.pure (decide (IsPlookupFSCheat P spec n desc τ pubBytes algPrf ro))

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

@[local fun_prop]
private theorem computableInPolyTime_algQueryToFSQuery :
    ComputableInPolyTime PlookupFSAlgQuery.toFSQuery encPlookupFSAlgQuery encPlookupFSQuery := by
  have h1 : ComputableInPolyTime plookupFSAlgQueryEquiv
      encPlookupFSAlgQuery encPlookupFSAlgQueryPayload :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h3 : ComputableInPolyTime plookupFSQueryEquiv.symm
      encPlookupFSQueryPayload encPlookupFSQuery :=
    ComputableInPolyTime.of_eq fun s => by
      change encPlookupFSQueryPayload (encPlookupFSQuery_toSum (plookupFSQueryEquiv.symm s)) = _
      have hs : encPlookupFSQuery_toSum = plookupFSQueryEquiv := rfl
      rw [hs, Equiv.apply_symm_apply]
  have hf : ComputableInPolyTime
      (Sum.elim (fun (p, f, h1, h2, _, _, _) => Sum.inl (p, f, h1, h2))
        (Sum.elim (fun (p, f, h1, h2, _, _, _) => Sum.inr (Sum.inl (p, f, h1, h2)))
          (Sum.elim (fun (p, f, h1, h2, z, _, _, _, _) =>
              Sum.inr (Sum.inr (Sum.inl (p, f, h1, h2, z))))
            (fun (p, f, h1, h2, z, q, _, _, _, _, _) =>
              Sum.inr (Sum.inr (Sum.inr (p, f, h1, h2, z, q)))))))
      encPlookupFSAlgQueryPayload encPlookupFSQueryPayload := by
    dsimp only [encPlookupFSAlgQueryPayload, encPlookupFSQueryPayload]
    realize_ppt
  have heq : PlookupFSAlgQuery.toFSQuery =
      plookupFSQueryEquiv.symm ∘
        (Sum.elim (fun (p, f, h1, h2, _, _, _) => Sum.inl (p, f, h1, h2))
          (Sum.elim (fun (p, f, h1, h2, _, _, _) => Sum.inr (Sum.inl (p, f, h1, h2)))
            (Sum.elim (fun (p, f, h1, h2, z, _, _, _, _) =>
                Sum.inr (Sum.inr (Sum.inl (p, f, h1, h2, z))))
              (fun (p, f, h1, h2, z, q, _, _, _, _, _) =>
                Sum.inr (Sum.inr (Sum.inr (p, f, h1, h2, z, q))))))) ∘
        plookupFSAlgQueryEquiv :=
    funext fun q => by cases q <;> rfl
  rw [heq]
  exact h3.comp (hf.comp h1)

@[local fun_prop]
private theorem computableInPolyTime_algQueryCommitPairs :
    ComputableInPolyTime PlookupFSAlgQuery.commitPairs
      encPlookupFSAlgQuery (encList (encProd encBits (encList encNat))) := by
  have h1 : ComputableInPolyTime plookupFSAlgQueryEquiv
      encPlookupFSAlgQuery encPlookupFSAlgQueryPayload :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hf : ComputableInPolyTime
      (Sum.elim (fun (_, f, h1, h2, cF, cH1, cH2) => [(f, cF), (h1, cH1), (h2, cH2)])
        (Sum.elim (fun (_, f, h1, h2, cF, cH1, cH2) => [(f, cF), (h1, cH1), (h2, cH2)])
          (Sum.elim (fun (_, f, h1, h2, z, cF, cH1, cH2, cZ) =>
              [(f, cF), (h1, cH1), (h2, cH2), (z, cZ)])
            (fun (_, f, h1, h2, z, q, cF, cH1, cH2, cZ, cQ) =>
              [(f, cF), (h1, cH1), (h2, cH2), (z, cZ), (q, cQ)]))))
      encPlookupFSAlgQueryPayload (encList (encProd encBits (encList encNat))) := by
    dsimp only [encPlookupFSAlgQueryPayload]
    realize_ppt
  have heq : PlookupFSAlgQuery.commitPairs =
      (Sum.elim (fun (_, f, h1, h2, cF, cH1, cH2) => [(f, cF), (h1, cH1), (h2, cH2)])
        (Sum.elim (fun (_, f, h1, h2, cF, cH1, cH2) => [(f, cF), (h1, cH1), (h2, cH2)])
          (Sum.elim (fun (_, f, h1, h2, z, cF, cH1, cH2, cZ) =>
              [(f, cF), (h1, cH1), (h2, cH2), (z, cZ)])
            (fun (_, f, h1, h2, z, q, cF, cH1, cH2, cZ, cQ) =>
              [(f, cF), (h1, cH1), (h2, cH2), (z, cZ), (q, cQ)])))) ∘
        plookupFSAlgQueryEquiv :=
    funext fun q => by cases q <;> rfl
  rw [heq]
  exact hf.comp h1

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

@[local fun_prop]
private theorem computableInPolyTime_isValidKZGAlgRepBounded (P : PairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → P.G₀.Desc} {powers : γ → List (List Bool)}
    {comm : γ → List Bool} {cs : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hp : ComputableInPolyTime powers encIn (encList encBits))
    (hc : ComputableInPolyTime comm encIn encBits)
    (hcs : ComputableInPolyTime cs encIn (encList encNat)) :
    ComputableInPolyTime
      (fun x => isValidKZGAlgRepBounded P (d x) (powers x) (comm x) (cs x)) encIn encBool := by
  have hcap := PrimeOrderGroupFamily.computableInPolyTime_elemLenBound P.G₀ hd
  have heval := P.G₀.computableInPolyTime_evalPowers hcap hd hcs hp
  unfold isValidKZGAlgRepBounded
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_isValidAlgQueryBounded (P : PairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → P.G₀.Desc} {powers : γ → List (List Bool)}
    {q : γ → PlookupFSAlgQuery}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hp : ComputableInPolyTime powers encIn (encList encBits))
    (hq : ComputableInPolyTime q encIn encPlookupFSAlgQuery) :
    ComputableInPolyTime (fun x => isValidAlgQueryBounded P (d x) (powers x) (q x))
      encIn encBool := by
  unfold isValidAlgQueryBounded
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_algQueryCommitPairs_with {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → PlookupFSAlgQuery} (hq : ComputableInPolyTime q encIn encPlookupFSAlgQuery) :
    ComputableInPolyTime (fun x => (q x).commitPairs) encIn
      (encList (encProd encBits (encList encNat))) :=
  computableInPolyTime_algQueryCommitPairs.comp hq

@[local fun_prop]
private theorem computableInPolyTime_encPub (P : PairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {f : γ → PlookupKZGPublicInput P}
    (hf : ComputableInPolyTime f encIn (encPlookupKZGPublicInput P)) :
    ComputableInPolyTime (fun x => (encPlookupKZGPublicInput P) (f x)) encIn encBits :=
  (ComputableInPolyTime.of_eq (fun _ => rfl) :
    ComputableInPolyTime (encPlookupKZGPublicInput P)
      (encPlookupKZGPublicInput P) encBits).comp hf

@[local fun_prop]
private theorem computableInPolyTime_encFSAlgQuery {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → PlookupFSAlgQuery} (hf : ComputableInPolyTime f encIn encPlookupFSAlgQuery) :
    ComputableInPolyTime (fun x => encPlookupFSAlgQuery (f x)) encIn encBits :=
  (ComputableInPolyTime.of_eq (fun _ => rfl) :
    ComputableInPolyTime encPlookupFSAlgQuery encPlookupFSAlgQuery encBits).comp hf

/-- Cache recording Fiat–Shamir oracle queries alongside the validated algebraic query words and
sampled challenges. -/
abbrev FSCacheWord := List (PlookupFSQuery × (PlookupFSAlgQuery × ℕ))

private def encFSCacheWord : FSCacheWord ↪ List Bool :=
  encList (encProd encPlookupFSQuery (encProd encPlookupFSAlgQuery encNat))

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

/-- All `(commitmentWord, coeffs)` representation pairs appearing in `alg` or cached queries. -/
@[expose] def allFSCommitPairs (alg : PlookupFSAlgProof) (cache : FSCacheWord) :
    List (List Bool × List ℕ) :=
  alg.commitPairs ++ cache.flatMap fun (_, aq, _) => aq.commitPairs

/-- Find a pair of algebraic representations for the same commitment word that disagree on some
evaluation point in `[0, powersLen)`. -/
@[expose] def findDisagreeingRep (q powersLen : ℕ) (alg : PlookupFSAlgProof)
    (cache : FSCacheWord) : Option ((List Bool × List ℕ) × (List Bool × List ℕ)) :=
  let pairs := allFSCommitPairs alg cache
  let allPairs := pairs.flatMap fun p₁ => pairs.map fun p₂ => (p₁, p₂)
  allPairs.find? fun (p₁, p₂) => (pairConflictPoint q powersLen p₁ p₂).isSome

/-- Construct a Plookup KZG transcript-binding break witness from two conflicting algebraic
representations `(cs₁, cs₂)` of `comm` at point `x`. -/
@[expose] noncomputable def buildConflictBreak (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (powers : List (List Bool)) (comm : List Bool) (cs₁ cs₂ : List ℕ) (x : ℕ) :
    PlookupTranscriptBreak :=
  let s₁ := boundedKZGOpenSlot P desc powers cs₁ x
  let s₁0 := boundedKZGOpenSlot P desc powers cs₁ 0
  let s₂ := boundedKZGOpenSlot P desc powers cs₂ x
  let s₂0 := boundedKZGOpenSlot P desc powers cs₂ 0
  { comms := ⟨comm, comm, comm, comm, comm, comm⟩
    omega := 0
    zeta := x
    open₁ := ⟨s₁, s₁, s₁0, s₁, s₁0, s₁, s₁0, s₁, s₁0, s₁⟩
    open₂ := ⟨s₂, s₂, s₂0, s₂, s₂0, s₂, s₂0, s₂, s₂0, s₂⟩ }

/-- Construct a Plookup KZG transcript-binding break comparing the prover's claimed openings against
honest openings computed from its algebraic polynomial representations via
`buildAGMTranscriptBreak`. -/
@[expose] noncomputable def buildHonestBreak (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (inp : BonehBoyenSig.QSDHInput P) (algPrf : PlookupFSAlgProof)
    (cache : FSCacheWord) : PlookupTranscriptBreak :=
  let pubBytes := (encPlookupKZGPublicInput P) (fsPubInput P spec n inp)
  let (_, _, _, k4) := plookupFSChallengeQueries pubBytes algPrf.proof
  let ζ := match cache.lookup k4 with | some (_, r) => r | none => 0
  buildAGMTranscriptBreak P spec n inp algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃
    ζ algPrf.proof.opens

/-- Run the Fiat–Shamir algebraic prover against `fsSampleExpStep` on `spec` and `inp`, returning
the final proof and query cache. -/
noncomputable def fsRunProver (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupFSAlgebraicProver P) (n : ℕ) (inp : BonehBoyenSig.QSDHInput P) :
    ProbComp (PlookupFSAlgProof × FSCacheWord) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (fun (_, argBits) s => fsSampleExpStep P n inp.desc inp.powers argBits s))
    (prover.run n (fsPubInput P spec n inp))).run []

/-- Reduction from a Fiat–Shamir algebraic prover to a KZG transcript-binding adversary. -/
@[expose] noncomputable def plookupFSToTranscriptBind (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupFSAlgebraicProver P) :
    PlookupKZGTranscriptBindAdversary P :=
  fun n inp => do
    let desc := inp.desc
    let q := P.G₀.order desc
    let pubBytes := (encPlookupKZGPublicInput P) (fsPubInput P spec n inp)
    let (algPrf, cache₀) ← fsRunProver P spec prover n inp
    let (qs1, qs2, qs3, qs4) := algPrf.toChallengeAlgQueries pubBytes
    let (_, c₁) ← fsSampleExpStep P n desc inp.powers (encPlookupFSAlgQuery qs1) cache₀
    let (_, c₂) ← fsSampleExpStep P n desc inp.powers (encPlookupFSAlgQuery qs2) c₁
    let (_, c₃) ← fsSampleExpStep P n desc inp.powers (encPlookupFSAlgQuery qs3) c₂
    let (_, c₄) ← fsSampleExpStep P n desc inp.powers (encPlookupFSAlgQuery qs4) c₃
    pure (match findDisagreeingRep q inp.powers.length algPrf c₄ with
      | none => buildHonestBreak P spec n inp algPrf c₄
      | some (p₁, p₂) =>
          let x := (pairConflictPoint q inp.powers.length p₁ p₂).getD 0
          buildConflictBreak P desc inp.powers p₁.1 p₁.2 p₂.2 x)

private theorem length_toFSQuery_le (aq : PlookupFSAlgQuery) :
    (encPlookupFSQuery aq.toFSQuery).length ≤ (encPlookupFSAlgQuery aq).length := by
  cases aq <;> dsimp only [PlookupFSAlgQuery.toFSQuery, encPlookupFSQuery_apply,
    encPlookupFSAlgQuery_apply, encPlookupFSQueryPayload, encPlookupFSAlgQueryPayload,
    encPlookupFSQuery_toSum, encPlookupFSAlgQuery_toSum] <;> enc_len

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

@[local fun_prop]
private theorem computableInPolyTime_fsCacheStep_with (P : PairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → P.G₀.Desc} {powers : γ → List (List Bool)}
    {argBits : γ → List Bool} {sampleR : γ → ℕ} {cache : γ → FSCacheWord}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hp : ComputableInPolyTime powers encIn (encList encBits))
    (ha : ComputableInPolyTime argBits encIn encBits)
    (hr : ComputableInPolyTime sampleR encIn encNat)
    (hc : ComputableInPolyTime cache encIn encFSCacheWord) :
    ComputableInPolyTime
      (fun x => fsCacheStep P (d x) (powers x) (argBits x) (sampleR x) (cache x))
      encIn (encProd encBits encFSCacheWord) := by
  have hdec : ComputableInPolyTime (fun x => plookupFSAlgQueryDecoder.decode (argBits x))
      encIn encPlookupFSAlgQuery :=
    plookupFSAlgQueryDecoder.computableInPolyTime.comp ha
  unfold fsCacheStep
  realize_ppt

@[local fun_prop]
private theorem isPPTOn_fsSampleExpStep_with (P : PairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {n : γ → ℕ} {desc : γ → P.G₀.Desc}
    {powers : γ → List (List Bool)} {argBits : γ → List Bool} {cache : γ → FSCacheWord}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime desc encIn P.G₀.encDesc)
    (hp : ComputableInPolyTime powers encIn (encList encBits))
    (ha : ComputableInPolyTime argBits encIn encBits)
    (hc : ComputableInPolyTime cache encIn encFSCacheWord) :
    IsPPTOn encIn (encProd encBits encFSCacheWord)
      (fun x => fsSampleExpStep P (n x) (desc x) (powers x) (argBits x) (cache x)) := by
  have hsamp : IsPPTOn encIn encNat fun x => P.G₀.sampleExp (n x) (desc x) :=
    P.G₀.isPPTOn_sampleExp hn hd
  have hcomb : ComputableInPolyTime
      (fun (x, r) => fsCacheStep P (desc x) (powers x) (argBits x) r (cache x))
      (encProd encIn encNat) (encProd encBits encFSCacheWord) := by
    have hf : ComputableInPolyTime Prod.fst (encProd encIn encNat) encIn := by realize_ppt
    exact computableInPolyTime_fsCacheStep_with P (hd.comp hf) (hp.comp hf) (ha.comp hf)
      (by realize_ppt : ComputableInPolyTime Prod.snd (encProd encIn encNat) encNat) (hc.comp hf)
  exact hsamp.map_with hcomb

private theorem fsCacheStep_inv_and_length (P : PairingGroupFamily)
    (inp : BonehBoyenSig.QSDHInput P) (argBits : List Bool) (r : ℕ)
    (hr : r < P.G₀.order inp.desc) (cache : FSCacheWord)
    (hinv : ∀ e ∈ cache, (fun (_, _, s) => s < P.G₀.order inp.desc) e) :
    let res := fsCacheStep P inp.desc inp.powers argBits r cache
    (∀ e ∈ res.2, (fun (_, _, s) => s < P.G₀.order inp.desc) e) ∧
      res.1.length ≤ 8 * argBits.length + 2 * (encNat (P.G₀.order inp.desc)).length + 6 ∧
      (encFSCacheWord res.2).length ≤ (encFSCacheWord cache).length +
        8 * argBits.length + 2 * (encNat (P.G₀.order inp.desc)).length + 6 := by
  have h0len := length_encNat_mono (Nat.zero_le (P.G₀.order inp.desc))
  have hrlen := length_encNat_mono (le_of_lt hr)
  dsimp only [fsCacheStep]
  split_ifs with hcond
  · cases hlu : cache.lookup (plookupFSAlgQueryDecoder.decode argBits).toFSQuery with
    | some p =>
        rcases p with ⟨aq', r'⟩
        have hv : r' < P.G₀.order inp.desc := hinv _ (List.mem_of_lookup_eq_some hlu)
        have hlen := length_encNat_mono (le_of_lt hv)
        dsimp only
        exact ⟨hinv, by omega, by omega⟩
    | none =>
        have haqLen : (encPlookupFSAlgQuery (plookupFSAlgQueryDecoder.decode argBits)).length =
            argBits.length := congrArg List.length (beq_iff_eq.mp (Bool.and_elim_left hcond))
        have hkeyLen := (length_toFSQuery_le (plookupFSAlgQueryDecoder.decode argBits)).trans
          haqLen.le
        dsimp only
        refine ⟨fun e he => ?_, by omega, ?_⟩
        · rcases List.mem_cons.mp he with rfl | he'
          · exact hr
          · exact hinv e he'
        · enc_len [encFSCacheWord]
  · dsimp only
    exact ⟨hinv, by omega, by omega⟩

attribute [local fun_prop]
  BonehBoyenSig.encQSDHInput_desc_polyTime
  BonehBoyenSig.encQSDHInput_powers_polyTime
  BonehBoyenSig.encQSDHInput_uWord_polyTime

@[local fun_prop]
private theorem computableInPolyTime_algProofCommitPairs {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → PlookupFSAlgProof} (hf : ComputableInPolyTime f encIn encPlookupFSAlgProof) :
    ComputableInPolyTime (fun x => (f x).commitPairs) encIn
      (encList (encProd encBits (encList encNat))) := by
  have h0 : ComputableInPolyTime PlookupFSAlgProof.commitPairs encPlookupFSAlgProof
      (encList (encProd encBits (encList encNat))) := by
    realize_ppt [PlookupFSAlgProof.commitPairs]
  exact h0.comp hf

/-- `fsPubInput` is uniformly computable in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_fsPubInput (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {inp : γ → BonehBoyenSig.QSDHInput P}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hinp : ComputableInPolyTime inp encIn (BonehBoyenSig.encQSDHInput P)) :
    ComputableInPolyTime (fun x => fsPubInput P spec (n x) (inp x))
      encIn (encPlookupKZGPublicInput P) := by
  have hd := spec.d_ppt
  have hω := spec.ω_ppt
  have htab := spec.table_ppt
  realize_ppt [fsPubInput]

@[local fun_prop]
private theorem computableInPolyTime_evalModWord {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {cs : γ → List ℕ} {z : γ → ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hcs : ComputableInPolyTime cs encIn (encList encNat))
    (hz : ComputableInPolyTime z encIn encNat) :
    ComputableInPolyTime (fun x => evalModWord (q x) (cs x) (z x)) encIn encNat := by
  have hneg := PrimeOrderGroupFamily.computableInPolyTime_negModNat hq hz
  have hdiv := BonehBoyenSig.computableInPolyTime_polyDivLinear hq hneg hcs
  exact (by realize_ppt : ComputableInPolyTime Prod.snd
    (encProd (encList encNat) encNat) encNat).comp hdiv

@[local fun_prop]
private theorem computableInPolyTime_pairConflictPoint {γ : Type} {encIn : γ ↪ List Bool}
    {q pl : γ → ℕ} {p₁ p₂ : γ → List Bool × List ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hpl : ComputableInPolyTime pl encIn encUnary)
    (hp₁ : ComputableInPolyTime p₁ encIn (encProd encBits (encList encNat)))
    (hp₂ : ComputableInPolyTime p₂ encIn (encProd encBits (encList encNat))) :
    ComputableInPolyTime (fun x => pairConflictPoint (q x) (pl x) (p₁ x) (p₂ x))
      encIn (encSilentOption encUnary) := by
  unfold pairConflictPoint
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_allFSCommitPairs {γ : Type} {encIn : γ ↪ List Bool}
    {alg : γ → PlookupFSAlgProof} {cache : γ → FSCacheWord}
    (halg : ComputableInPolyTime alg encIn encPlookupFSAlgProof)
    (hcache : ComputableInPolyTime cache encIn encFSCacheWord) :
    ComputableInPolyTime (fun x => allFSCommitPairs (alg x) (cache x))
      encIn (encList (encProd encBits (encList encNat))) := by
  unfold allFSCommitPairs
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_findDisagreeingRep {γ : Type} {encIn : γ ↪ List Bool}
    {q pl : γ → ℕ} {alg : γ → PlookupFSAlgProof} {cache : γ → FSCacheWord}
    (hq : ComputableInPolyTime q encIn encNat)
    (hpl : ComputableInPolyTime pl encIn encUnary)
    (halg : ComputableInPolyTime alg encIn encPlookupFSAlgProof)
    (hcache : ComputableInPolyTime cache encIn encFSCacheWord) :
    ComputableInPolyTime (fun x => findDisagreeingRep (q x) (pl x) (alg x) (cache x))
      encIn (encSilentOption (encProd (encProd encBits (encList encNat))
        (encProd encBits (encList encNat)))) := by
  unfold findDisagreeingRep
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_buildConflictBreak (P : PairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {desc : γ → P.G₀.Desc} {powers : γ → List (List Bool)}
    {comm : γ → List Bool} {cs₁ cs₂ : γ → List ℕ} {pt : γ → ℕ}
    (hd : ComputableInPolyTime desc encIn P.G₀.encDesc)
    (hp : ComputableInPolyTime powers encIn (encList encBits))
    (hc : ComputableInPolyTime comm encIn encBits)
    (hc₁ : ComputableInPolyTime cs₁ encIn (encList encNat))
    (hc₂ : ComputableInPolyTime cs₂ encIn (encList encNat))
    (hpt : ComputableInPolyTime pt encIn encNat) :
    ComputableInPolyTime (fun x =>
        buildConflictBreak P (desc x) (powers x) (comm x) (cs₁ x) (cs₂ x) (pt x))
      encIn encPlookupTranscriptBreak := by
  unfold buildConflictBreak
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_buildHonestBreak (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {inp : γ → BonehBoyenSig.QSDHInput P}
    {alg : γ → PlookupFSAlgProof} {cache : γ → FSCacheWord}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hinp : ComputableInPolyTime inp encIn (BonehBoyenSig.encQSDHInput P))
    (halg : ComputableInPolyTime alg encIn encPlookupFSAlgProof)
    (hcache : ComputableInPolyTime cache encIn encFSCacheWord) :
    ComputableInPolyTime (fun x => buildHonestBreak P spec (n x) (inp x) (alg x) (cache x))
      encIn encPlookupTranscriptBreak := by
  have hk4 : ComputableInPolyTime (fun x =>
      (plookupFSChallengeQueries ((encPlookupKZGPublicInput P) (fsPubInput P spec (n x) (inp x)))
        (alg x).proof).2.2.2) encIn encPlookupFSQuery := by
    realize_ppt [plookupFSChallengeQueries]
  have hζ : ComputableInPolyTime (fun x =>
      match (cache x).lookup (plookupFSChallengeQueries ((encPlookupKZGPublicInput P)
        (fsPubInput P spec (n x) (inp x))) (alg x).proof).2.2.2 with
      | some (_, r) => r | none => 0) encIn encNat :=
    (by realize_ppt : ComputableInPolyTime
      (fun o : Option (PlookupFSAlgQuery × ℕ) => match o with | some (_, r) => r | none => 0)
      (encSilentOption (encProd encPlookupFSAlgQuery encNat)) encNat).comp
      (ComputableInPolyTime.listLookup_with hcache hk4)
  exact computableInPolyTime_buildAGMTranscriptBreak P spec hn hinp
    (by realize_ppt [PlookupFSAlgProof.toCommit₁])
    (by realize_ppt [PlookupFSAlgProof.toCommit₂])
    (by realize_ppt [PlookupFSAlgProof.toCommit₃])
    hζ (by realize_ppt)

@[local fun_prop]
private theorem isPPTOn_fsRunProver (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupFSAlgebraicProver P)
    (hprover : prover.IsPPT) :
    IsPPTOn (encProd encUnary (BonehBoyenSig.encQSDHInput P))
      (encProd encPlookupFSAlgProof encFSCacheWord)
      (fun (n, inp) => fsRunProver P spec prover n inp) := by
  let encCaller := encProd encUnary (BonehBoyenSig.encQSDHInput P)
  let resources : ℕ × BonehBoyenSig.QSDHInput P → List Bool → ℕ :=
    fun (_, inp) argBits => 8 * argBits.length + 2 * (encNat (P.G₀.order inp.desc)).length + 6
  have hprep : ComputableInPolyTime
      (fun (n, inp) => (n, fsPubInput P spec n inp))
      encCaller (encProd encUnary (encPlookupKZGPublicInput P)) := by realize_ppt
  have hinit : ComputableInPolyTime (fun _ : ℕ × BonehBoyenSig.QSDHInput P => ([] : FSCacheWord))
      encCaller encFSCacheWord := by realize_ppt
  have hresB : ComputableInPolyTime (fun ((n, inp), argBits) => resources (n, inp) argBits)
      (encProd encCaller encBits) encUnary := by
    have hq : ComputableInPolyTime (fun ((_, inp), _) => P.G₀.order inp.desc)
        (encProd encCaller encBits) encNat :=
      P.G₀.computableInPolyTime_order.comp (by realize_ppt)
    realize_ppt [resources]
  have hstep : IsPPTOn
      (encProd encCaller (encProd (encProd encUnit encBits) encFSCacheWord))
      (encProd encBits encFSCacheWord)
      (fun ((n, inp), (_, argBits), state) =>
        fsSampleExpStep P n inp.desc inp.powers argBits state) := by
    realize_ppt
  exact IsOraclePPTOn.run_interpret_preprocess (stateEncoding := encFSCacheWord)
    (operationEncoding := encUnit)
    (handler := fun (n, inp) (_, argBits) state =>
      fsSampleExpStep P n inp.desc inp.powers argBits state)
    (prepare := fun (n, inp) => (n, fsPubInput P spec n inp))
    (initial := fun _ => []) (resources := resources)
    hprover hprep hstep hinit
    (invariant := fun (_, inp) cache => ∀ e ∈ cache, (fun (_, _, s) => s < P.G₀.order inp.desc) e)
    (fun _ _ h => by cases h) hresB
    (fun (_, inp) (_, argBits) cache hinv res hres => by
      simp only [fsSampleExpStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hres
      obtain ⟨r, hr, rfl⟩ := hres
      simpa only [resources, add_assoc] using fsCacheStep_inv_and_length P inp argBits r
        (P.G₀.lt_order_of_mem_support_sampleExp hr) cache hinv)

/-- Evaluation semantics of `fsSampleExpStep` as `PMF.map` over `P.G₀.sampleExp`. -/
theorem fsSampleExpStep_eval_eq (P : PairingGroupFamily) (n : ℕ)
    (desc : P.G₀.Desc) (powers : List (List Bool)) (argBits : List Bool) (cache : FSCacheWord) :
    ProbComp.eval (fsSampleExpStep P n desc powers argBits cache) =
      (ProbComp.eval (P.G₀.sampleExp n desc)).map fun r =>
        fsCacheStep P desc powers argBits r cache := by
  simp [fsSampleExpStep]

/-- Evaluation semantics of `fsRunProver` via `ProbOracleComp.runWith`. -/
theorem fsRunProver_eval_eq (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupFSAlgebraicProver P) (n : ℕ)
    (inp : BonehBoyenSig.QSDHInput P) :
    ProbComp.eval (fsRunProver P spec prover n inp) =
      runWith (fun (_, b) s => ProbComp.eval (fsSampleExpStep P n inp.desc inp.powers b s))
        (prover.run n (fsPubInput P spec n inp)) [] := by
  simpa only [fsRunProver] using
    ProbOracleComp.eval_run_interpret_eq_runWith
      (fun (_, argBits) s => fsSampleExpStep P n inp.desc inp.powers argBits s)
      (prover.run n (fsPubInput P spec n inp)) []

/-- **Uniform strict-PPT preservation** for `plookupFSToTranscriptBind`. -/
theorem isPPT_plookupFSToTranscriptBind (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupFSAlgebraicProver P) (hprover : prover.IsPPT) :
    (plookupFSToTranscriptBind P spec prover).IsPPT := by
  rw [PlookupKZGTranscriptBindAdversary.IsPPT]
  have hrun := isPPTOn_fsRunProver P spec prover hprover
  realize_ppt [plookupFSToTranscriptBind, PlookupFSAlgProof.toChallengeAlgQueries]

end

end SoundnessModelAndReduction

end Cslib.Crypto.Protocols.Plookup
