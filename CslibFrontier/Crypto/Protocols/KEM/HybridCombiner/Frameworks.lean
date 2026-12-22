/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.SharedSeed
public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Tactic.SuppCases

/-!
# CFRG Hybrid KEM Frameworks: UG, CG, and CK Syntax, Correctness, and Explicit Rejection

This module formalizes the `UG` (Universal Combiner with a Nominal Group), `CG` (C2PRI Combiner
with a Nominal Group), and `CK` (C2PRI Combiner with a Traditional KEM) hybrid KEM frameworks of
[ConnollyBarnesGrubbs2026], Sections 5.1, 5.3, 5.5, and 5.6, together with the explicit-rejection
and non-evaluation error-handling rules of PR `#130`, Sections 3 and 5.7 (`#error-handling`).

Each framework is modeled in:
* **Expanded-key format** (`HybridSecretKey`, [ConnollyBarnesGrubbs2026], Section 5.2),
* **Shared-seed format** (`SeedH` expanded via `expandDecapsKeyG` / `expandDecapsKeyK`,
  Section 5.2),
* **Fixed-length byte wire format** (`encodeHybridPublicKeyBytes` / `decodeHybridPublicKeyBytes`
  and `encodeHybridCiphertextBytes` / `decodeHybridCiphertextBytes` with `encodeUniversalBytes` /
  `encodeC2PRIBytes` and hybrid seed-length check `nSeedH`, Sections 5.1.3 and 6.5.2), and
* **KDF-oracle decapsulation** (`OracleComp (fun _ : Dom => K) (Option K)`), separating component
  execution from the `KDF` call so that we prove both exact recovery under `OracleComp.evalPure kdf`
  and genuine **zero KDF evaluation on every failing path**: whenever `splitBytes`, seed expansion,
  component `Decaps`, `Group_T.DeserializeElement`/`Exp`, or `Group_T.ElementToSharedSecret` fails,
  hybrid `Decaps` equals `pure none`, satisfies `OracleComp.IsQueryBounded 0` (exact biconditional
  with failure), and evaluates to `none` under every `kdf` (implying unchanged oracle state and an
  empty transcript against every stateful KDF oracle via `OracleComp.run_interpret_pure` and
  `OracleComp.IsQueryBounded.length_transcript_le`).

For ephemeral encapsulation in `prepareEncapsG` ([ConnollyBarnesGrubbs2026], Section 5.1.1), a
fresh seed is sampled from `groupT.sampleSeed` and mapped through `groupT.randomScalar`, returning
`none` on rejection exhaustion per PR `#130` Section 5.7. Correctness theorems are stated in the
conditional-on-`some` `ComponentKEM.Correct` sense (`δ = 0` decryption error whenever key
generation and encapsulation return `some`), complemented by `prepareEncapsG_exists_some` showing
that honest Diffie–Hellman shared-secret extraction never fails on non-rejected seeds.

For independent expanded-key `CK` over total `Cslib.Crypto.KEM` components, `ckExpandedKEM` reuses
`qsfHybridKEM` from `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Core` directly with zero
parallel definition, and `CG` factors directly through `UG` via `QSFInput.toC2PRIInput`.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.PreparedEncaps`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.PreparedDecaps`: named records for component
  preparation subroutine outputs.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.prepareEncapsG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.prepareDecapsG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.prepareEncapsK`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.prepareDecapsK`: component preparation subroutines
  ([ConnollyBarnesGrubbs2026], Sections 5.1.1 and 5.1.2).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ugEncaps`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ugDecapsExpandedOracle`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ugDecapsSharedSeedOracle`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ugComponentKEM`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ugByteKEM`: the `UG` framework.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgEncaps`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgDecapsExpandedOracle`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgDecapsSharedSeedOracle`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgComponentKEM`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgByteKEM`: the `CG` framework (factored through `UG`).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckEncaps`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckDecapsExpandedOracle`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckDecapsSharedSeedOracle`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckExpandedKEM`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckComponentKEM`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckByteKEM`: the `CK` framework.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.prepareEncapsG_exists_some`: on any non-failing PQ
  encapsulation and non-rejected ephemeral seed, `prepareEncapsG` succeeds with `some`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ugComponentKEM_correct`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgComponentKEM_correct`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckComponentKEM_correct`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckExpandedKEM_correct`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ugByteKEM_correct`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgByteKEM_correct`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckByteKEM_correct`: conditional exact correctness
  (`δ = 0` conditioned on `some`) for `UG`, `CG`, and `CK` across expanded, shared-seed, and
  fixed-length byte wire formats.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ugByteKEM_byteWellFormed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgByteKEM_byteWellFormed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckByteKEM_byteWellFormed`: fixed-width
  `ComponentKEM.ByteWellFormed` wire-length invariants for wire-byte `UG`, `CG`, and `CK`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ugDecapsExpandedOracle_isQueryBounded_zero_iff`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgDecapsExpandedOracle_isQueryBounded_zero_iff`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckDecapsExpandedOracle_isQueryBounded_zero_iff`:
  exact biconditional characterization showing `Decaps` makes `0` KDF queries if and only if some
  component step fails.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.evalPure_decapsByteOracle_ug`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.evalPure_decapsByteOracle_cg`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.evalPure_decapsByteOracle_ck`: exact equivalence
  linking `decapsByteOracle` to `ugByteKEM.decaps`, `cgByteKEM.decaps`, and `ckByteKEM.decaps`.
* `HybridCombiner.ugDecapsExpandedOracle_reject_of_pq_none`,
  `HybridCombiner.ugDecapsExpandedOracle_reject_of_deserialize_none`,
  `HybridCombiner.ugDecapsExpandedOracle_reject_of_elementToSharedSecret_none`,
  `HybridCombiner.cgDecapsExpandedOracle_reject_of_pq_none`,
  `HybridCombiner.cgDecapsExpandedOracle_reject_of_deserialize_none`,
  `HybridCombiner.cgDecapsExpandedOracle_reject_of_elementToSharedSecret_none`,
  `HybridCombiner.ckDecapsExpandedOracle_reject_of_pq_none`,
  `HybridCombiner.ckDecapsExpandedOracle_reject_of_trad_none`,
  `HybridCombiner.decapsByteOracle_reject_of_length_ne`: explicit rejection (`= pure none`), zero
  KDF queries (`IsQueryBounded 0`), and `∀ kdf, evalPure kdf ... = none` on every failing path for
  UG, CG, CK, and wire-byte `decapsByteOracle` (yielding empty stateful KDF transcripts via
  `OracleComp.run_interpret_pure` and `OracleComp.IsQueryBounded.length_transcript_le`).

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 3, 5.1–5.6, 6.5.2, and PR `#130` Section 5.7
  (`#error-handling`).
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Probability

/-! ### Subroutine Output Records and KDF-Oracle Helper -/

/-- Output of `prepareEncapsG` / `prepareEncapsK` ([ConnollyBarnesGrubbs2026], Section 5.1). -/
@[ext] structure PreparedEncaps (SS₁ SS₂ CT₁ CT₂ : Type) where
  /-- Post-quantum component shared secret `ss_PQ`. -/
  ssPQ : SS₁
  /-- Traditional component shared secret `ss_T`. -/
  ssTrad : SS₂
  /-- Post-quantum component ciphertext `ct_PQ`. -/
  ctPQ : CT₁
  /-- Traditional component ciphertext or ephemeral element `ct_T`. -/
  ctTrad : CT₂
  deriving DecidableEq, Repr

/-- Output of `prepareDecapsG` / `prepareDecapsK` ([ConnollyBarnesGrubbs2026], Section 5.1). -/
@[ext] structure PreparedDecaps (SS₁ SS₂ : Type) where
  /-- Decapsulated post-quantum shared secret `ss_PQ`. -/
  ssPQ : SS₁
  /-- Decapsulated traditional shared secret `ss_T`. -/
  ssTrad : SS₂
  deriving DecidableEq, Repr

/-- Evaluate a KDF oracle on `some input`, or short-circuit to `pure none` without querying the
KDF oracle when `input? = none`. -/
@[expose] def queryKDFOption {Dom K : Type} (input? : Option Dom) :
    OracleComp (fun _ : Dom => K) (Option K) :=
  match input? with
  | none => pure none
  | some d => some <$> OracleComp.query d

/-- `queryKDFOption none` returns `pure none`. -/
@[simp, scoped grind =] theorem queryKDFOption_none {Dom K : Type} :
    queryKDFOption (Dom := Dom) (K := K) none = pure none := rfl

/-- Pure evaluation of `queryKDFOption` against `kdf` maps `kdf` over `input?`. -/
@[simp, scoped grind =] theorem evalPure_queryKDFOption {Dom K : Type} (kdf : Dom → K)
    (input? : Option Dom) :
    OracleComp.evalPure kdf (queryKDFOption input?) = input?.map kdf := by
  cases input? with
  | none => rfl
  | some d =>
    simp only [queryKDFOption, OracleComp.evalPure_map, OracleComp.evalPure_query, Option.map_some]

/-- `queryKDFOption input?` makes `0` KDF queries if and only if `input? = none`. -/
theorem isQueryBounded_zero_queryKDFOption_iff {Dom K : Type} (input? : Option Dom) :
    (queryKDFOption (K := K) input?).IsQueryBounded 0 ↔ input? = none := by
  cases input? with
  | none =>
    simp only [queryKDFOption, iff_true]
    exact OracleComp.IsCostBounded.pure none 0
  | some d =>
    simp only [queryKDFOption, OracleComp.isCostBounded_map_iff, reduceCtorEq, iff_false]
    intro h
    have hq := (OracleComp.IsCostBounded.liftBind_iff (cost := fun _ => 1)
      (q := d) (cont := PFunctor.FreeM.pure) (n := 0)).mp h
    omega

/-- `queryKDFOption` makes at most `1` KDF query on every input. -/
theorem isQueryBounded_one_queryKDFOption {Dom K : Type} (input? : Option Dom) :
    (queryKDFOption (K := K) input?).IsQueryBounded 1 := by
  cases input? with
  | none => exact OracleComp.IsCostBounded.pure none 1
  | some d =>
    simp only [queryKDFOption, OracleComp.isCostBounded_map_iff]
    exact OracleComp.IsCostBounded.query d

/-! ### Component Preparation Subroutines (Section 5.1) -/

/-- `prepareEncapsG` ([ConnollyBarnesGrubbs2026], Section 5.1.1 and PR `#130` Section 5.7):
encapsulate under `kemPQ`, sample an ephemeral seed from `groupT.sampleSeed`, derive
`sk_E = Group_T.RandomScalar(seed)` (propagating rejection exhaustion as `none`), and compute
`ct_T = Exp(g, sk_E)` and `ss_T = ElementToSharedSecret(Exp(ek_T, sk_E))`. Returns `none` if any
step fails. -/
@[expose] def prepareEncapsG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (ek : HybridPublicKey PK₁ WireElem) :
    ProbComp (Option (PreparedEncaps SS₁ SS₂ CT₁ WireElem)) := do
  let pq? ← kemPQ.encaps ek.pq
  match pq? with
  | none => return none
  | some (ctPQ, ssPQ) =>
    let seed ← groupT.sampleSeed
    match groupT.randomScalar seed with
    | none => return none
    | some skE =>
      let ctT := groupT.publicKey skE
      match groupT.dhSharedSecret ek.trad skE with
      | none => return none
      | some ssT => return some ⟨ssPQ, ssT, ctPQ, ctT⟩

/-- `prepareDecapsG` ([ConnollyBarnesGrubbs2026], Section 5.1.1 and PR `#130` Section 5.7):
decapsulate `ct_PQ` and compute `ElementToSharedSecret(Exp(ct_T, dk_T))`. Returns `none` if any
component step fails. -/
@[expose] def prepareDecapsG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem)
    (ct : HybridCiphertext CT₁ WireElem) : Option (PreparedDecaps SS₁ SS₂) :=
  (kemPQ.decaps sk.skPQ ct.pq).bind fun ssPQ =>
    (groupT.dhSharedSecret ct.trad sk.skTrad).map fun ssT => ⟨ssPQ, ssT⟩

/-- `prepareEncapsK` ([ConnollyBarnesGrubbs2026], Section 5.1.2 and PR `#130` Section 5.7):
encapsulate under `kemPQ` and `kemTrad`, returning `none` if either component rejects. -/
@[expose] def prepareEncapsK {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (ek : HybridPublicKey PK₁ PK₂) :
    ProbComp (Option (PreparedEncaps SS₁ SS₂ CT₁ CT₂)) := do
  let pq? ← kemPQ.encaps ek.pq
  match pq? with
  | none => return none
  | some (ctPQ, ssPQ) =>
    let trad? ← kemTrad.encaps ek.trad
    match trad? with
    | none => return none
    | some (ctT, ssT) => return some ⟨ssPQ, ssT, ctPQ, ctT⟩

/-- `prepareDecapsK` ([ConnollyBarnesGrubbs2026], Section 5.1.2 and PR `#130` Section 5.7):
decapsulate both components, returning `none` if either component rejects. -/
@[expose] def prepareDecapsK {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂)
    (ct : HybridCiphertext CT₁ CT₂) : Option (PreparedDecaps SS₁ SS₂) :=
  (kemPQ.decaps sk.skPQ ct.pq).bind fun ssPQ =>
    (kemTrad.decaps sk.skTrad ct.trad).map fun ssT => ⟨ssPQ, ssT⟩

/-- Honest Diffie–Hellman extraction in `prepareEncapsG` never fails on a valid recipient public key
whenever `kemPQ.encaps` succeeds and `groupT.randomScalar` accepts the ephemeral seed. -/
theorem prepareEncapsG_exists_some
    {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ : Type}
    {kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁}
    {groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂}
    (hL : groupT.Lawful) {ekPQ : PK₁} {dkT : Scalar} (hdkT : groupT.validScalar dkT)
    {ctPQ : CT₁} {ssPQ : SS₁}
    (hpq : some (ctPQ, ssPQ) ∈ (ProbComp.eval (kemPQ.encaps ekPQ)).support)
    {seed : Seed₂} {skE : Scalar}
    (hseed : seed ∈ (ProbComp.eval groupT.sampleSeed).support)
    (hrand : groupT.randomScalar seed = some skE) :
    ∃ ssT, some ⟨ssPQ, ssT, ctPQ, groupT.publicKey skE⟩ ∈
      (ProbComp.eval (prepareEncapsG kemPQ groupT ⟨ekPQ, groupT.publicKey dkT⟩)).support := by
  have hEValid := hL.randomScalar_valid seed skE hrand
  obtain ⟨ssT, hssT⟩ := Option.isSome_iff_exists.mp
    (hL.dhSharedSecret_publicKey_isSome hdkT hEValid)
  refine ⟨ssT, ?_⟩
  simp only [prepareEncapsG, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  refine ⟨some (ctPQ, ssPQ), hpq, ?_⟩
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff]
  refine ⟨seed, hseed, ?_⟩
  simp only [hrand, hssT, ProbComp.eval_pure, PMF.mem_support_pure_iff]

private theorem prepareEncapsG_correct {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ : Type}
    {kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁}
    {groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂}
    (hL : groupT.Lawful) {sk : HybridSecretKey SK₁ Scalar PK₁ WireElem}
    (hPQEnc : ∀ ctPQ ssPQ, some (ctPQ, ssPQ) ∈ (ProbComp.eval (kemPQ.encaps sk.pkPQ)).support →
      kemPQ.decaps sk.skPQ ctPQ = some ssPQ)
    (hSkValid : groupT.validScalar sk.skTrad) (hPkT : sk.pkTrad = groupT.publicKey sk.skTrad)
    {prep : PreparedEncaps SS₁ SS₂ CT₁ WireElem}
    (hout : some prep ∈ (ProbComp.eval (prepareEncapsG kemPQ groupT sk.publicKey)).support) :
    prepareDecapsG kemPQ groupT sk ⟨prep.ctPQ, prep.ctTrad⟩ = some ⟨prep.ssPQ, prep.ssTrad⟩ := by
  supp_cases hout [prepareEncapsG, HybridSecretKey.publicKey] with ⟨pqOut, hpqOut, hrest⟩
  cases pqOut with
  | none => simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hrest
  | some pq =>
    supp_cases hrest with ⟨seed, _, hrest₂⟩
    cases hrand : groupT.randomScalar seed with
    | none =>
      rw [hrand] at hrest₂
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hrest₂
    | some skE =>
      simp only [hrand] at hrest₂
      cases hdh : groupT.dhSharedSecret sk.pkTrad skE with
      | none =>
        simp only [hdh, ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hrest₂
      | some ssT =>
        simp only [hdh, ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hrest₂
        subst hrest₂
        have hEValid := hL.randomScalar_valid seed skE hrand
        have hdecPQ := hPQEnc pq.1 pq.2 hpqOut
        have hcomm := hL.dhSharedSecret_publicKey_comm hSkValid hEValid
        rw [hPkT] at hdh
        simp only [prepareDecapsG, hdecPQ, ← hcomm, hdh, Option.bind_some, Option.map_some]

private theorem prepareEncapsK_correct {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ : Type}
    {kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁}
    {kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂}
    {sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂}
    (hPQEnc : ∀ ctPQ ssPQ, some (ctPQ, ssPQ) ∈ (ProbComp.eval (kemPQ.encaps sk.pkPQ)).support →
      kemPQ.decaps sk.skPQ ctPQ = some ssPQ)
    (hTradEnc : ∀ ctT ssT, some (ctT, ssT) ∈ (ProbComp.eval (kemTrad.encaps sk.pkTrad)).support →
      kemTrad.decaps sk.skTrad ctT = some ssT)
    {prep : PreparedEncaps SS₁ SS₂ CT₁ CT₂}
    (hout : some prep ∈ (ProbComp.eval (prepareEncapsK kemPQ kemTrad sk.publicKey)).support) :
    prepareDecapsK kemPQ kemTrad sk ⟨prep.ctPQ, prep.ctTrad⟩ = some ⟨prep.ssPQ, prep.ssTrad⟩ := by
  supp_cases hout [prepareEncapsK, HybridSecretKey.publicKey] with ⟨pqOut, hpqOut, hrest⟩
  cases pqOut with
  | none => simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hrest
  | some pq =>
    supp_cases hrest with ⟨tradOut, htradOut, hrest₂⟩
    cases tradOut with
    | none => simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hrest₂
    | some trad =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hrest₂
      subst hrest₂
      simp only [prepareDecapsK, hPQEnc pq.1 pq.2 hpqOut, hTradEnc trad.1 trad.2 htradOut,
        Option.bind_some, Option.map_some]

private theorem queryKDFOption_reject_of_map_none {α Dom K : Type} {x : Option α}
    (f : α → Dom) (hx : x = none) :
    queryKDFOption (K := K) (x.map f) = pure none ∧
    (queryKDFOption (K := K) (x.map f)).IsQueryBounded 0 ∧
    (∀ kdf : Dom → K, OracleComp.evalPure kdf (queryKDFOption (x.map f)) = none) := by
  refine ⟨by grind, ?_, fun kdf => by grind⟩
  simp only [hx, Option.map_none, isQueryBounded_zero_queryKDFOption_iff]

/-! ### UG Framework: Universal Combiner with a Nominal Group (Section 5.3) -/

section UGFramework

variable {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH L Dom K : Type}
variable (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
variable (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
variable (fmt : QSFInput SS₁ SS₂ CT₁ WireElem PK₁ WireElem L → Dom) (label : L)

/-- KDF input assembled by `UG` decapsulation, or `none` when any component step fails. -/
@[expose] def ugDecapsKDFInput (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem)
    (ct : HybridCiphertext CT₁ WireElem) : Option Dom :=
  (prepareDecapsG kemPQ groupT sk ct).map fun prep =>
    fmt ⟨prep.ssPQ, prep.ssTrad, ct.pq, ct.trad, sk.pkPQ, sk.pkTrad, label⟩

/-- `UG` encapsulation ([ConnollyBarnesGrubbs2026], Section 5.3 and PR `#130` Section 5.7). -/
@[expose] def ugEncaps (kdf : Dom → K) (ek : HybridPublicKey PK₁ WireElem) :
    ProbComp (Option (HybridCiphertext CT₁ WireElem × K)) :=
  (fun prep? => prep?.map fun prep =>
    (⟨prep.ctPQ, prep.ctTrad⟩,
      kdf (fmt ⟨prep.ssPQ, prep.ssTrad, prep.ctPQ, prep.ctTrad, ek.pq, ek.trad, label⟩))) <$>
    prepareEncapsG kemPQ groupT ek

/-- KDF-oracle `UG` decapsulation in the expanded-key format ([ConnollyBarnesGrubbs2026],
Sections 5.2, 5.3, and PR `#130` Section 5.7). -/
@[expose] def ugDecapsExpandedOracle (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem)
    (ct : HybridCiphertext CT₁ WireElem) : OracleComp (fun _ : Dom => K) (Option K) :=
  queryKDFOption (ugDecapsKDFInput kemPQ groupT fmt label sk ct)

/-- KDF-oracle `UG` decapsulation in the shared-seed format ([ConnollyBarnesGrubbs2026],
Section 5.3 and PR `#130` Section 5.7). -/
@[expose] def ugDecapsSharedSeedOracle (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (dk : SeedH)
    (ct : HybridCiphertext CT₁ WireElem) : OracleComp (fun _ : Dom => K) (Option K) :=
  queryKDFOption
    ((expandDecapsKeyG kemPQ groupT expandSeed dk).bind fun sk =>
      ugDecapsKDFInput kemPQ groupT fmt label sk ct)

/-- Pure `UG` decapsulation in the expanded-key format under a concrete `kdf : Dom → K`. -/
@[expose] def ugDecapsExpanded (kdf : Dom → K) (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem)
    (ct : HybridCiphertext CT₁ WireElem) : Option K :=
  OracleComp.evalPure kdf (ugDecapsExpandedOracle kemPQ groupT fmt label sk ct)

/-- Pure `UG` decapsulation in the shared-seed format under a concrete `kdf : Dom → K`. -/
@[expose] def ugDecapsSharedSeed (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (kdf : Dom → K)
    (dk : SeedH) (ct : HybridCiphertext CT₁ WireElem) : Option K :=
  OracleComp.evalPure kdf (ugDecapsSharedSeedOracle kemPQ groupT fmt label expandSeed dk ct)

/-- Exact biconditional: `UG` expanded-key decapsulation makes `0` KDF queries if and only if
`prepareDecapsG` fails. -/
theorem ugDecapsExpandedOracle_isQueryBounded_zero_iff
    (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem) (ct : HybridCiphertext CT₁ WireElem) :
    (ugDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct).IsQueryBounded 0 ↔
      prepareDecapsG kemPQ groupT sk ct = none := by
  simp only [ugDecapsExpandedOracle, ugDecapsKDFInput, isQueryBounded_zero_queryKDFOption_iff,
    Option.map_eq_none_iff]

/-- Exact biconditional: `UG` shared-seed decapsulation makes `0` KDF queries if and only if either
seed expansion or `prepareDecapsG` fails. -/
theorem ugDecapsSharedSeedOracle_isQueryBounded_zero_iff
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (dk : SeedH)
    (ct : HybridCiphertext CT₁ WireElem) :
    (ugDecapsSharedSeedOracle kemPQ groupT fmt label (K := K) expandSeed dk ct).IsQueryBounded 0 ↔
      expandDecapsKeyG kemPQ groupT expandSeed dk = none ∨
        ∃ sk, expandDecapsKeyG kemPQ groupT expandSeed dk = some sk ∧
          prepareDecapsG kemPQ groupT sk ct = none := by
  simp only [ugDecapsSharedSeedOracle, ugDecapsKDFInput, isQueryBounded_zero_queryKDFOption_iff]
  cases hExp : expandDecapsKeyG kemPQ groupT expandSeed dk with
  | none => simp only [Option.bind_none, true_or]
  | some sk =>
    simp only [Option.bind_some, Option.map_eq_none_iff, reduceCtorEq, false_or, Option.some.injEq,
      exists_eq_left']

/-- Explicit rejection & zero KDF evaluation for `UG` when `KEM_PQ.Decaps` fails. -/
theorem ugDecapsExpandedOracle_reject_of_pq_none (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem)
    (ct : HybridCiphertext CT₁ WireElem) (h : kemPQ.decaps sk.skPQ ct.pq = none) :
    ugDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct = pure none ∧
    (ugDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct).IsQueryBounded 0 ∧
    (∀ kdf : Dom → K, ugDecapsExpanded kemPQ groupT fmt label kdf sk ct = none) :=
  queryKDFOption_reject_of_map_none _ (by simp only [prepareDecapsG, h, Option.bind_none])

/-- Explicit rejection & zero KDF evaluation for `UG` when `Group_T.DeserializeElement` (hence
`Group_T.Exp`) fails on an invalid group element. -/
theorem ugDecapsExpandedOracle_reject_of_deserialize_none
    (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem) (ct : HybridCiphertext CT₁ WireElem)
    (h : groupT.deserializeElement ct.trad = none) :
    ugDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct = pure none ∧
    (ugDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct).IsQueryBounded 0 ∧
    (∀ kdf : Dom → K, ugDecapsExpanded kemPQ groupT fmt label kdf sk ct = none) :=
  queryKDFOption_reject_of_map_none _ (by
    simp only [prepareDecapsG, NominalGroup.dhSharedSecret_of_deserialize_none groupT h]
    cases kemPQ.decaps sk.skPQ ct.pq <;> rfl)

/-- Explicit rejection & zero KDF evaluation for `UG` when `Group_T.ElementToSharedSecret` rejects
the exponentiated element (e.g., X25519 all-zero output). -/
theorem ugDecapsExpandedOracle_reject_of_elementToSharedSecret_none
    (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem) (ct : HybridCiphertext CT₁ WireElem) {e : Elem}
    (hd : groupT.deserializeElement ct.trad = some e)
    (hs : groupT.elementToSharedSecret (groupT.expElem e sk.skTrad) = none) :
    ugDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct = pure none ∧
    (ugDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct).IsQueryBounded 0 ∧
    (∀ kdf : Dom → K, ugDecapsExpanded kemPQ groupT fmt label kdf sk ct = none) :=
  queryKDFOption_reject_of_map_none _ (by
    simp only [prepareDecapsG,
      NominalGroup.dhSharedSecret_of_elementToSharedSecret_none groupT hd hs]
    cases kemPQ.decaps sk.skPQ ct.pq <;> rfl)

/-- Packaged `UG` `ComponentKEM` in the expanded-key (`generateKeyPair`) and shared-seed
(`deriveKeyPair` via `expandSeed`) interface. -/
@[expose] def ugComponentKEM (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (kdf : Dom → K) :
    ComponentKEM (HybridPublicKey PK₁ WireElem) (HybridSecretKey SK₁ Scalar PK₁ WireElem)
      (HybridCiphertext CT₁ WireElem) K SeedH where
  generateKeyPair := generateExpandedKeyPairG kemPQ groupT
  deriveKeyPair seed :=
    (expandDecapsKeyG kemPQ groupT expandSeed seed).map fun sk => (sk.publicKey, sk)
  encaps := ugEncaps kemPQ groupT fmt label kdf
  decaps := ugDecapsExpanded kemPQ groupT fmt label kdf

/-- **Conditional exact correctness of `ugComponentKEM`** (`δ = 0` conditioned on `some`, covering
both independent expanded keys and shared-seed derived keys). -/
theorem ugComponentKEM_correct (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (kdf : Dom → K)
    (hPQ : kemPQ.Correct) (hL : groupT.Lawful) :
    (ugComponentKEM kemPQ groupT fmt label expandSeed kdf).Correct where
  generate_correct keys hkeys ct ss hout := by
    supp_cases hkeys [ugComponentKEM, generateExpandedKeyPairG] with ⟨pq?, hpq?, grp, hgrp, hEq⟩
    cases pq? with
    | none => simp only [Option.map_none, reduceCtorEq] at hEq
    | some pq =>
      simp only [Option.map_some, Option.some.injEq] at hEq
      subst hEq
      obtain ⟨hgrpValid, hgrpEK⟩ := hL.mem_support_generateKeyPair hgrp
      supp_cases hout [ugComponentKEM, ugEncaps] with ⟨prep?, hprep?, hEq⟩
      cases prep? with
      | none => simp only [Option.map_none, reduceCtorEq] at hEq
      | some prep =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        have hdec := prepareEncapsG_correct (sk := ⟨pq.2, grp.dk, pq.1, grp.ek⟩)
          hL (hPQ.generate_correct pq hpq?) hgrpValid hgrpEK hprep?
        simp only [ugComponentKEM, ugDecapsExpanded, ugDecapsExpandedOracle, ugDecapsKDFInput,
          evalPure_queryKDFOption, hdec, Option.map_some]
  derive_correct seed keys hseed ct ss hout := by
    simp only [ugComponentKEM, Option.map_eq_some_iff] at hseed
    obtain ⟨sk, hExp, rfl⟩ := hseed
    obtain ⟨s₁, s₂, ekPQ, dkPQ, dkT, _, hpq, hdkT, rfl⟩ := expandDecapsKeyG_eq_some_iff.mp hExp
    supp_cases hout [ugComponentKEM, ugEncaps] with ⟨prep?, hprep?, hEq⟩
    cases prep? with
    | none => simp only [Option.map_none, reduceCtorEq] at hEq
    | some prep =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hdec := prepareEncapsG_correct (sk := ⟨dkPQ, dkT, ekPQ, groupT.publicKey dkT⟩)
        hL (hPQ.derive_correct s₁ (ekPQ, dkPQ) hpq) (hL.randomScalar_valid s₂ dkT hdkT) rfl hprep?
      simp only [ugComponentKEM, ugDecapsExpanded, ugDecapsExpandedOracle, ugDecapsKDFInput,
        HybridSecretKey.publicKey, evalPure_queryKDFOption, hdec, Option.map_some]

/-- **Conditional exact shared-seed correctness of `UG`**: for every derived key pair `kp`, every
non-failing honest encapsulation `some (ct, ss)` under `kp.ek` decapsulates via
`ugDecapsSharedSeed` to `some ss`. -/
theorem ugSharedSeed_correct (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (kdf : Dom → K)
    (hPQ : kemPQ.Correct) (hL : groupT.Lawful) {seed : SeedH}
    {kp : SharedSeedKeyPair (HybridPublicKey PK₁ WireElem) SeedH}
    (hkp : deriveKeyPairG kemPQ groupT expandSeed seed = some kp)
    {ct : HybridCiphertext CT₁ WireElem} {ss : K}
    (hout : some (ct, ss) ∈ (ProbComp.eval (ugEncaps kemPQ groupT fmt label kdf kp.ek)).support) :
    ugDecapsSharedSeed kemPQ groupT fmt label expandSeed kdf kp.dk ct = some ss := by
  simp only [deriveKeyPairG, Option.map_eq_some_iff] at hkp
  obtain ⟨sk, hExp, rfl⟩ := hkp
  have hdec := (ugComponentKEM_correct kemPQ groupT fmt label expandSeed kdf hPQ hL).derive_correct
    seed (sk.publicKey, sk) (by simp only [ugComponentKEM, hExp, Option.map_some]) ct ss hout
  simp only [ugDecapsSharedSeed, ugDecapsSharedSeedOracle, evalPure_queryKDFOption, hExp,
    Option.bind_some]
  simpa only [ugComponentKEM, ugDecapsExpanded, ugDecapsExpandedOracle, evalPure_queryKDFOption]
    using hdec

end UGFramework

/-! ### CG Framework: C2PRI Combiner with a Nominal Group (Section 5.5) -/

section CGFramework

variable {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH L Dom K : Type}
variable (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
variable (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
variable (fmt : C2PRIInput SS₁ SS₂ WireElem WireElem L → Dom) (label : L)

/-- KDF input assembled by `CG` decapsulation, or `none` when any component step fails. -/
@[expose] def cgDecapsKDFInput (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem)
    (ct : HybridCiphertext CT₁ WireElem) : Option Dom :=
  ugDecapsKDFInput kemPQ groupT (fun inp => fmt inp.toC2PRIInput) label sk ct

/-- `CG` encapsulation ([ConnollyBarnesGrubbs2026], Section 5.5 and PR `#130` Section 5.7). -/
@[expose] def cgEncaps (kdf : Dom → K) (ek : HybridPublicKey PK₁ WireElem) :
    ProbComp (Option (HybridCiphertext CT₁ WireElem × K)) :=
  ugEncaps kemPQ groupT (fun inp => fmt inp.toC2PRIInput) label kdf ek

/-- KDF-oracle `CG` decapsulation in the expanded-key format ([ConnollyBarnesGrubbs2026],
Sections 5.2, 5.5, and PR `#130` Section 5.7). -/
@[expose] def cgDecapsExpandedOracle (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem)
    (ct : HybridCiphertext CT₁ WireElem) : OracleComp (fun _ : Dom => K) (Option K) :=
  ugDecapsExpandedOracle kemPQ groupT (fun inp => fmt inp.toC2PRIInput) label sk ct

/-- KDF-oracle `CG` decapsulation in the shared-seed format ([ConnollyBarnesGrubbs2026],
Section 5.5 and PR `#130` Section 5.7). -/
@[expose] def cgDecapsSharedSeedOracle (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (dk : SeedH)
    (ct : HybridCiphertext CT₁ WireElem) : OracleComp (fun _ : Dom => K) (Option K) :=
  ugDecapsSharedSeedOracle kemPQ groupT (fun inp => fmt inp.toC2PRIInput) label expandSeed dk ct

/-- Pure `CG` decapsulation in the expanded-key format under a concrete `kdf : Dom → K`. -/
@[expose] def cgDecapsExpanded (kdf : Dom → K) (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem)
    (ct : HybridCiphertext CT₁ WireElem) : Option K :=
  ugDecapsExpanded kemPQ groupT (fun inp => fmt inp.toC2PRIInput) label kdf sk ct

/-- Pure `CG` decapsulation in the shared-seed format under a concrete `kdf : Dom → K`. -/
@[expose] def cgDecapsSharedSeed (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (kdf : Dom → K)
    (dk : SeedH) (ct : HybridCiphertext CT₁ WireElem) : Option K :=
  ugDecapsSharedSeed kemPQ groupT (fun inp => fmt inp.toC2PRIInput) label expandSeed kdf dk ct

/-- Exact biconditional: `CG` expanded-key decapsulation makes `0` KDF queries if and only if
`prepareDecapsG` fails. -/
theorem cgDecapsExpandedOracle_isQueryBounded_zero_iff
    (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem) (ct : HybridCiphertext CT₁ WireElem) :
    (cgDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct).IsQueryBounded 0 ↔
      prepareDecapsG kemPQ groupT sk ct = none :=
  ugDecapsExpandedOracle_isQueryBounded_zero_iff kemPQ groupT
    (fun inp => fmt inp.toC2PRIInput) label sk ct

/-- Exact biconditional: `CG` shared-seed decapsulation makes `0` KDF queries if and only if either
seed expansion or `prepareDecapsG` fails. -/
theorem cgDecapsSharedSeedOracle_isQueryBounded_zero_iff
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (dk : SeedH)
    (ct : HybridCiphertext CT₁ WireElem) :
    (cgDecapsSharedSeedOracle kemPQ groupT fmt label (K := K) expandSeed dk ct).IsQueryBounded 0 ↔
      expandDecapsKeyG kemPQ groupT expandSeed dk = none ∨
        ∃ sk, expandDecapsKeyG kemPQ groupT expandSeed dk = some sk ∧
          prepareDecapsG kemPQ groupT sk ct = none :=
  ugDecapsSharedSeedOracle_isQueryBounded_zero_iff kemPQ groupT
    (fun inp => fmt inp.toC2PRIInput) label expandSeed dk ct

/-- Explicit rejection & zero KDF evaluation for `CG` when `KEM_PQ.Decaps` fails. -/
theorem cgDecapsExpandedOracle_reject_of_pq_none (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem)
    (ct : HybridCiphertext CT₁ WireElem) (h : kemPQ.decaps sk.skPQ ct.pq = none) :
    cgDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct = pure none ∧
    (cgDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct).IsQueryBounded 0 ∧
    (∀ kdf : Dom → K, cgDecapsExpanded kemPQ groupT fmt label kdf sk ct = none) :=
  ugDecapsExpandedOracle_reject_of_pq_none kemPQ groupT
    (fun inp => fmt inp.toC2PRIInput) label sk ct h

/-- Explicit rejection & zero KDF evaluation for `CG` when `Group_T.DeserializeElement` (hence
`Group_T.Exp`) fails on an invalid group element. -/
theorem cgDecapsExpandedOracle_reject_of_deserialize_none
    (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem) (ct : HybridCiphertext CT₁ WireElem)
    (h : groupT.deserializeElement ct.trad = none) :
    cgDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct = pure none ∧
    (cgDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct).IsQueryBounded 0 ∧
    (∀ kdf : Dom → K, cgDecapsExpanded kemPQ groupT fmt label kdf sk ct = none) :=
  ugDecapsExpandedOracle_reject_of_deserialize_none kemPQ groupT
    (fun inp => fmt inp.toC2PRIInput) label sk ct h

/-- Explicit rejection & zero KDF evaluation for `CG` when `Group_T.ElementToSharedSecret` rejects
the exponentiated element (e.g., X25519 all-zero output). -/
theorem cgDecapsExpandedOracle_reject_of_elementToSharedSecret_none
    (sk : HybridSecretKey SK₁ Scalar PK₁ WireElem) (ct : HybridCiphertext CT₁ WireElem) {e : Elem}
    (hd : groupT.deserializeElement ct.trad = some e)
    (hs : groupT.elementToSharedSecret (groupT.expElem e sk.skTrad) = none) :
    cgDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct = pure none ∧
    (cgDecapsExpandedOracle kemPQ groupT fmt label (K := K) sk ct).IsQueryBounded 0 ∧
    (∀ kdf : Dom → K, cgDecapsExpanded kemPQ groupT fmt label kdf sk ct = none) :=
  ugDecapsExpandedOracle_reject_of_elementToSharedSecret_none kemPQ groupT
    (fun inp => fmt inp.toC2PRIInput) label sk ct hd hs

/-- Packaged `CG` `ComponentKEM` in the expanded-key (`generateKeyPair`) and shared-seed
(`deriveKeyPair` via `expandSeed`) interface. -/
@[expose] def cgComponentKEM (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (kdf : Dom → K) :
    ComponentKEM (HybridPublicKey PK₁ WireElem) (HybridSecretKey SK₁ Scalar PK₁ WireElem)
      (HybridCiphertext CT₁ WireElem) K SeedH :=
  ugComponentKEM kemPQ groupT (fun inp => fmt inp.toC2PRIInput) label expandSeed kdf

/-- **Conditional exact correctness of `cgComponentKEM`** (`δ = 0` conditioned on `some`, covering
both independent expanded keys and shared-seed derived keys). -/
theorem cgComponentKEM_correct (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (kdf : Dom → K)
    (hPQ : kemPQ.Correct) (hL : groupT.Lawful) :
    (cgComponentKEM kemPQ groupT fmt label expandSeed kdf).Correct :=
  ugComponentKEM_correct kemPQ groupT (fun inp => fmt inp.toC2PRIInput) label expandSeed kdf hPQ hL

/-- **Conditional exact shared-seed correctness of `CG`**. -/
theorem cgSharedSeed_correct (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (kdf : Dom → K)
    (hPQ : kemPQ.Correct) (hL : groupT.Lawful) {seed : SeedH}
    {kp : SharedSeedKeyPair (HybridPublicKey PK₁ WireElem) SeedH}
    (hkp : deriveKeyPairG kemPQ groupT expandSeed seed = some kp)
    {ct : HybridCiphertext CT₁ WireElem} {ss : K}
    (hout : some (ct, ss) ∈ (ProbComp.eval (cgEncaps kemPQ groupT fmt label kdf kp.ek)).support) :
    cgDecapsSharedSeed kemPQ groupT fmt label expandSeed kdf kp.dk ct = some ss :=
  ugSharedSeed_correct kemPQ groupT (fun inp => fmt inp.toC2PRIInput) label expandSeed kdf hPQ hL
    hkp hout

end CGFramework

/-! ### CK Framework: C2PRI Combiner with a Traditional KEM (Section 5.6) -/

section CKFramework

variable {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH L Dom K : Type}

/-- Expanded-key `CK` over total `Cslib.Crypto.KEM` components, reusing `qsfHybridKEM` from
`HybridCombiner.Core` directly (generalizing `xWingHybridKEM` to an arbitrary label `label`). -/
@[expose] def ckExpandedKEM (kemPQ : KEM PK₁ SK₁ CT₁ SS₁) (kemTrad : KEM PK₂ SK₂ CT₂ SS₂)
    (combine : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → K) (label : L) :
    KEM (HybridPublicKey PK₁ PK₂) (HybridSecretKey SK₁ SK₂ PK₁ PK₂)
      (HybridCiphertext CT₁ CT₂) K :=
  qsfHybridKEM kemPQ kemTrad (fun inp => combine inp.toC2PRIInput) label

/-- **Exact correctness of `ckExpandedKEM`**. -/
theorem ckExpandedKEM_correct {kemPQ : KEM PK₁ SK₁ CT₁ SS₁} {kemTrad : KEM PK₂ SK₂ CT₂ SS₂}
    (combine : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → K) (label : L)
    (hPQ : kemPQ.Correct) (hTrad : kemTrad.Correct) :
    (ckExpandedKEM kemPQ kemTrad combine label).Correct :=
  qsfHybridKEM_correct _ label hPQ hTrad

variable (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
variable (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
variable (fmt : C2PRIInput SS₁ SS₂ CT₂ PK₂ L → Dom) (label : L)

/-- KDF input assembled by `CK` decapsulation, or `none` when either component decapsulation fails.
-/
@[expose] def ckDecapsKDFInput (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂)
    (ct : HybridCiphertext CT₁ CT₂) : Option Dom :=
  (prepareDecapsK kemPQ kemTrad sk ct).map fun prep =>
    fmt ⟨prep.ssPQ, prep.ssTrad, ct.trad, sk.pkTrad, label⟩

/-- `CK` encapsulation ([ConnollyBarnesGrubbs2026], Section 5.6 and PR `#130` Section 5.7). -/
@[expose] def ckEncaps (kdf : Dom → K) (ek : HybridPublicKey PK₁ PK₂) :
    ProbComp (Option (HybridCiphertext CT₁ CT₂ × K)) :=
  (fun prep? => prep?.map fun prep =>
    (⟨prep.ctPQ, prep.ctTrad⟩,
      kdf (fmt ⟨prep.ssPQ, prep.ssTrad, prep.ctTrad, ek.trad, label⟩))) <$>
    prepareEncapsK kemPQ kemTrad ek

/-- KDF-oracle `CK` decapsulation in the expanded-key format ([ConnollyBarnesGrubbs2026],
Sections 5.2, 5.6, and PR `#130` Section 5.7). -/
@[expose] def ckDecapsExpandedOracle (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂)
    (ct : HybridCiphertext CT₁ CT₂) : OracleComp (fun _ : Dom => K) (Option K) :=
  queryKDFOption (ckDecapsKDFInput kemPQ kemTrad fmt label sk ct)

/-- KDF-oracle `CK` decapsulation in the shared-seed format ([ConnollyBarnesGrubbs2026],
Section 5.6 and PR `#130` Section 5.7). -/
@[expose] def ckDecapsSharedSeedOracle (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (dk : SeedH)
    (ct : HybridCiphertext CT₁ CT₂) : OracleComp (fun _ : Dom => K) (Option K) :=
  queryKDFOption
    ((expandDecapsKeyK kemPQ kemTrad expandSeed dk).bind fun sk =>
      ckDecapsKDFInput kemPQ kemTrad fmt label sk ct)

/-- Pure `CK` decapsulation in the expanded-key format under a concrete `kdf : Dom → K`. -/
@[expose] def ckDecapsExpanded (kdf : Dom → K) (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂)
    (ct : HybridCiphertext CT₁ CT₂) : Option K :=
  OracleComp.evalPure kdf (ckDecapsExpandedOracle kemPQ kemTrad fmt label sk ct)

/-- Pure `CK` decapsulation in the shared-seed format under a concrete `kdf : Dom → K`. -/
@[expose] def ckDecapsSharedSeed (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (kdf : Dom → K)
    (dk : SeedH) (ct : HybridCiphertext CT₁ CT₂) : Option K :=
  OracleComp.evalPure kdf (ckDecapsSharedSeedOracle kemPQ kemTrad fmt label expandSeed dk ct)

/-- Exact biconditional: `CK` expanded-key decapsulation makes `0` KDF queries if and only if
`prepareDecapsK` fails. -/
theorem ckDecapsExpandedOracle_isQueryBounded_zero_iff
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) (ct : HybridCiphertext CT₁ CT₂) :
    (ckDecapsExpandedOracle kemPQ kemTrad fmt label (K := K) sk ct).IsQueryBounded 0 ↔
      prepareDecapsK kemPQ kemTrad sk ct = none := by
  simp only [ckDecapsExpandedOracle, ckDecapsKDFInput, isQueryBounded_zero_queryKDFOption_iff,
    Option.map_eq_none_iff]

/-- Exact biconditional: `CK` shared-seed decapsulation makes `0` KDF queries if and only if either
seed expansion or `prepareDecapsK` fails. -/
theorem ckDecapsSharedSeedOracle_isQueryBounded_zero_iff
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (dk : SeedH)
    (ct : HybridCiphertext CT₁ CT₂) :
    (ckDecapsSharedSeedOracle kemPQ kemTrad fmt label (K := K) expandSeed dk ct).IsQueryBounded 0 ↔
      expandDecapsKeyK kemPQ kemTrad expandSeed dk = none ∨
        ∃ sk, expandDecapsKeyK kemPQ kemTrad expandSeed dk = some sk ∧
          prepareDecapsK kemPQ kemTrad sk ct = none := by
  simp only [ckDecapsSharedSeedOracle, ckDecapsKDFInput, isQueryBounded_zero_queryKDFOption_iff]
  cases hExp : expandDecapsKeyK kemPQ kemTrad expandSeed dk with
  | none => simp only [Option.bind_none, true_or]
  | some sk =>
    simp only [Option.bind_some, Option.map_eq_none_iff, reduceCtorEq, false_or, Option.some.injEq,
      exists_eq_left']

/-- Explicit rejection & zero KDF evaluation for `CK` when `KEM_PQ.Decaps` fails. -/
theorem ckDecapsExpandedOracle_reject_of_pq_none (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂)
    (ct : HybridCiphertext CT₁ CT₂) (h : kemPQ.decaps sk.skPQ ct.pq = none) :
    ckDecapsExpandedOracle kemPQ kemTrad fmt label (K := K) sk ct = pure none ∧
    (ckDecapsExpandedOracle kemPQ kemTrad fmt label (K := K) sk ct).IsQueryBounded 0 ∧
    (∀ kdf : Dom → K, ckDecapsExpanded kemPQ kemTrad fmt label kdf sk ct = none) :=
  queryKDFOption_reject_of_map_none _ (by simp only [prepareDecapsK, h, Option.bind_none])

/-- Explicit rejection & zero KDF evaluation for `CK` when `KEM_T.Decaps` fails. -/
theorem ckDecapsExpandedOracle_reject_of_trad_none (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂)
    (ct : HybridCiphertext CT₁ CT₂) (h : kemTrad.decaps sk.skTrad ct.trad = none) :
    ckDecapsExpandedOracle kemPQ kemTrad fmt label (K := K) sk ct = pure none ∧
    (ckDecapsExpandedOracle kemPQ kemTrad fmt label (K := K) sk ct).IsQueryBounded 0 ∧
    (∀ kdf : Dom → K, ckDecapsExpanded kemPQ kemTrad fmt label kdf sk ct = none) :=
  queryKDFOption_reject_of_map_none _ (by
    simp only [prepareDecapsK, h]
    cases kemPQ.decaps sk.skPQ ct.pq <;> rfl)

/-- Packaged `CK` `ComponentKEM` in the expanded-key (`generateKeyPair`) and shared-seed
(`deriveKeyPair` via `expandSeed`) interface. -/
@[expose] def ckComponentKEM (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (kdf : Dom → K) :
    ComponentKEM (HybridPublicKey PK₁ PK₂) (HybridSecretKey SK₁ SK₂ PK₁ PK₂)
      (HybridCiphertext CT₁ CT₂) K SeedH where
  generateKeyPair := generateExpandedKeyPairK kemPQ kemTrad
  deriveKeyPair seed :=
    (expandDecapsKeyK kemPQ kemTrad expandSeed seed).map fun sk => (sk.publicKey, sk)
  encaps := ckEncaps kemPQ kemTrad fmt label kdf
  decaps := ckDecapsExpanded kemPQ kemTrad fmt label kdf

/-- **Conditional exact correctness of `ckComponentKEM`** (`δ = 0` conditioned on `some`, covering
both independent expanded keys and shared-seed derived keys). -/
theorem ckComponentKEM_correct (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (kdf : Dom → K)
    (hPQ : kemPQ.Correct) (hTrad : kemTrad.Correct) :
    (ckComponentKEM kemPQ kemTrad fmt label expandSeed kdf).Correct where
  generate_correct keys hkeys ct ss hout := by
    supp_cases hkeys [ckComponentKEM, generateExpandedKeyPairK] with ⟨pq?, hpq?, trad?, htrad?, hEq⟩
    cases pq? with
    | none => simp only [Option.bind_none, reduceCtorEq] at hEq
    | some pq =>
      cases trad? with
      | none => simp only [Option.bind_some, Option.map_none, reduceCtorEq] at hEq
      | some trad =>
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hEq
        subst hEq
        supp_cases hout [ckComponentKEM, ckEncaps] with ⟨prep?, hprep?, hEq⟩
        cases prep? with
        | none => simp only [Option.map_none, reduceCtorEq] at hEq
        | some prep =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          have hdec := prepareEncapsK_correct (sk := ⟨pq.2, trad.2, pq.1, trad.1⟩)
            (hPQ.generate_correct pq hpq?) (hTrad.generate_correct trad htrad?) hprep?
          simp only [ckComponentKEM, ckDecapsExpanded, ckDecapsExpandedOracle, ckDecapsKDFInput,
            evalPure_queryKDFOption, hdec, Option.map_some]
  derive_correct seed keys hseed ct ss hout := by
    simp only [ckComponentKEM, Option.map_eq_some_iff] at hseed
    obtain ⟨sk, hExp, rfl⟩ := hseed
    obtain ⟨s₁, s₂, ekPQ, dkPQ, ekT, dkT, _, hpq, htrad, rfl⟩ :=
      expandDecapsKeyK_eq_some_iff.mp hExp
    supp_cases hout [ckComponentKEM, ckEncaps] with ⟨prep?, hprep?, hEq⟩
    cases prep? with
    | none => simp only [Option.map_none, reduceCtorEq] at hEq
    | some prep =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hdec := prepareEncapsK_correct (sk := ⟨dkPQ, dkT, ekPQ, ekT⟩)
        (hPQ.derive_correct s₁ (ekPQ, dkPQ) hpq) (hTrad.derive_correct s₂ (ekT, dkT) htrad) hprep?
      simp only [ckComponentKEM, ckDecapsExpanded, ckDecapsExpandedOracle, ckDecapsKDFInput,
        HybridSecretKey.publicKey, evalPure_queryKDFOption, hdec, Option.map_some]

/-- **Conditional exact shared-seed correctness of `CK`**. -/
theorem ckSharedSeed_correct (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (kdf : Dom → K)
    (hPQ : kemPQ.Correct) (hTrad : kemTrad.Correct) {seed : SeedH}
    {kp : SharedSeedKeyPair (HybridPublicKey PK₁ PK₂) SeedH}
    (hkp : deriveKeyPairK kemPQ kemTrad expandSeed seed = some kp)
    {ct : HybridCiphertext CT₁ CT₂} {ss : K}
    (hout : some (ct, ss) ∈ (ProbComp.eval (ckEncaps kemPQ kemTrad fmt label kdf kp.ek)).support) :
    ckDecapsSharedSeed kemPQ kemTrad fmt label expandSeed kdf kp.dk ct = some ss := by
  simp only [deriveKeyPairK, Option.map_eq_some_iff] at hkp
  obtain ⟨sk, hExp, rfl⟩ := hkp
  have hdec :=
    (ckComponentKEM_correct kemPQ kemTrad fmt label expandSeed kdf hPQ hTrad).derive_correct
      seed (sk.publicKey, sk) (by simp only [ckComponentKEM, hExp, Option.map_some]) ct ss hout
  simp only [ckDecapsSharedSeed, ckDecapsSharedSeedOracle, evalPure_queryKDFOption, hExp,
    Option.bind_some]
  simpa only [ckComponentKEM, ckDecapsExpanded, ckDecapsExpandedOracle, evalPure_queryKDFOption]
    using hdec

end CKFramework

/-! ### Fixed-Length Wire-Byte `UG`, `CG`, and `CK` Instantiations (Sections 5.3–5.7) -/

section WireByteFrameworks

/-- Parse a fixed-length hybrid ciphertext byte string and run a typed KDF-oracle decapsulation
returning `pure none` with `0` KDF queries on wrong length (`split` failure per PR `#130`
Section 5.7). -/
@[expose] def decapsByteOracle {SK : Type} (nCTPQ nCTTrad : ℕ)
    (kdfInput : SK → HybridCiphertext (List Byte) (List Byte) → Option (List Byte))
    (dk : SK) (ctBytes : List Byte) :
    OracleComp (fun _ : List Byte => List Byte) (Option (List Byte)) :=
  queryKDFOption ((decodeHybridCiphertextBytes nCTPQ nCTTrad ctBytes).bind (kdfInput dk))

/-- On any ciphertext of length other than `nCTPQ + nCTTrad`, `decapsByteOracle` explicitly rejects
with `pure none` and makes `0` KDF oracle queries. -/
theorem decapsByteOracle_reject_of_length_ne {SK : Type} (nCTPQ nCTTrad : ℕ)
    (kdfInput : SK → HybridCiphertext (List Byte) (List Byte) → Option (List Byte))
    (dk : SK) {ctBytes : List Byte} (hne : ctBytes.length ≠ nCTPQ + nCTTrad) :
    decapsByteOracle nCTPQ nCTTrad kdfInput dk ctBytes = pure none ∧
    (decapsByteOracle nCTPQ nCTTrad kdfInput dk ctBytes).IsQueryBounded 0 ∧
    (∀ kdf : List Byte → List Byte,
      OracleComp.evalPure kdf (decapsByteOracle nCTPQ nCTTrad kdfInput dk ctBytes) = none) := by
  have hnone : decodeHybridCiphertextBytes nCTPQ nCTTrad ctBytes = none :=
    decodeHybridCiphertextBytes_eq_none_iff.mpr hne
  refine ⟨by simp only [decapsByteOracle, hnone, Option.bind_none, queryKDFOption_none],
    by simp only [decapsByteOracle, hnone, Option.bind_none,
      isQueryBounded_zero_queryKDFOption_iff],
    fun kdf => by simp only [decapsByteOracle, hnone, Option.bind_none, evalPure_queryKDFOption,
      Option.map_none]⟩

/-- Wrap a typed hybrid `ComponentKEM` over byte components with exact fixed-length wire
concatenation, `splitBytes` parsing (`ek = ek_PQ ‖ ek_T`, `ct = ct_PQ ‖ ct_T`), hybrid seed-length
enforcement (`seed.length = nSeedH`), and shared-seed decapsulation keys (`dk = seed`), expanding
`dk` via `inner.deriveKeyPair` and propagating any failure cleanly as `none` per PR `#130`
Section 5.7. -/
@[expose] def wrapWireByteKEM {SK : Type}
    (nSeedH nEKPQ nEKTrad nCTPQ nCTTrad : ℕ)
    (inner : ComponentKEM (HybridPublicKey (List Byte) (List Byte)) SK
      (HybridCiphertext (List Byte) (List Byte)) (List Byte) (List Byte))
    (sampleSeed : ProbComp (List Byte)) :
    ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) where
  generateKeyPair := do
    let seed ← sampleSeed
    if seed.length = nSeedH then
      return (inner.deriveKeyPair seed).map fun p => (encodeHybridPublicKeyBytes p.1, seed)
    else
      return none
  deriveKeyPair seed :=
    if seed.length = nSeedH then
      (inner.deriveKeyPair seed).map fun p => (encodeHybridPublicKeyBytes p.1, seed)
    else
      none
  encaps ekBytes :=
    match decodeHybridPublicKeyBytes nEKPQ nEKTrad ekBytes with
    | none => pure none
    | some ek =>
      (fun out? => out?.map fun p => (encodeHybridCiphertextBytes p.1, p.2)) <$> inner.encaps ek
  decaps dk ctBytes :=
    if dk.length = nSeedH then
      (decodeHybridCiphertextBytes nCTPQ nCTTrad ctBytes).bind fun ct =>
        ((inner.deriveKeyPair dk).map Prod.snd).bind fun sk => inner.decaps sk ct
    else
      none

/-- Wire-byte `UG` hybrid KEM ([ConnollyBarnesGrubbs2026], Section 5.3) with `encodeUniversalBytes`,
shared-seed `PRG` expansion `prgExpandSeedBytes`, hybrid seed length `nSeedH`, and
explicit-rejection wire `splitBytes`. -/
@[expose] def ugByteKEM {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes)
    (nSeedH : ℕ) (prg : List Byte → List Byte) (kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte)) :
    ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) :=
  let exp := prgExpandSeedBytes nSeedH pqSizes.nSeed grpSizes.nSeed prg
  wrapWireByteKEM nSeedH pqSizes.nEK grpSizes.nElem pqSizes.nCT grpSizes.nElem
    (ugComponentKEM kemPQ groupT encodeUniversalBytes label exp kdf)
    sampleSeed

/-- Wire-byte `CG` hybrid KEM ([ConnollyBarnesGrubbs2026], Section 5.5) with `encodeC2PRIBytes`,
shared-seed `PRG` expansion `prgExpandSeedBytes`, hybrid seed length `nSeedH`, and
explicit-rejection wire `splitBytes`. -/
@[expose] def cgByteKEM {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes)
    (nSeedH : ℕ) (prg : List Byte → List Byte) (kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte)) :
    ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) :=
  let exp := prgExpandSeedBytes nSeedH pqSizes.nSeed grpSizes.nSeed prg
  wrapWireByteKEM nSeedH pqSizes.nEK grpSizes.nElem pqSizes.nCT grpSizes.nElem
    (cgComponentKEM kemPQ groupT encodeC2PRIBytes label exp kdf)
    sampleSeed

/-- Wire-byte `CK` hybrid KEM ([ConnollyBarnesGrubbs2026], Section 5.6) with `encodeC2PRIBytes`,
shared-seed `PRG` expansion `prgExpandSeedBytes`, hybrid seed length `nSeedH`, and
explicit-rejection wire `splitBytes`. -/
@[expose] def ckByteKEM
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (kemTrad : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (tradSizes : ComponentKEM.ByteSizes)
    (nSeedH : ℕ) (prg : List Byte → List Byte) (kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte)) :
    ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) :=
  let exp := prgExpandSeedBytes nSeedH pqSizes.nSeed tradSizes.nSeed prg
  wrapWireByteKEM nSeedH pqSizes.nEK tradSizes.nEK pqSizes.nCT tradSizes.nCT
    (ckComponentKEM kemPQ kemTrad encodeC2PRIBytes label exp kdf)
    sampleSeed

private theorem evalPure_decapsByteOracle_wrapWireByteKEM {SK : Type}
    (nSeedH nEKPQ nEKTrad nCTPQ nCTTrad : ℕ)
    (inner : ComponentKEM (HybridPublicKey (List Byte) (List Byte)) SK
      (HybridCiphertext (List Byte) (List Byte)) (List Byte) (List Byte))
    (sampleSeed : ProbComp (List Byte)) (expandSeed : List Byte → Option SK)
    (kdf : List Byte → List Byte)
    (kdfInput : SK → HybridCiphertext (List Byte) (List Byte) → Option (List Byte))
    (hExpandLen : ∀ dk sk, expandSeed dk = some sk → dk.length = nSeedH)
    (hDeriveSnd : ∀ dk, (inner.deriveKeyPair dk).map Prod.snd = expandSeed dk)
    (hDec : ∀ sk ct, inner.decaps sk ct = (kdfInput sk ct).map kdf)
    (dk ctBytes : List Byte) :
    OracleComp.evalPure kdf
      (decapsByteOracle nCTPQ nCTTrad
        (fun dk ct => (expandSeed dk).bind fun sk => kdfInput sk ct) dk ctBytes) =
      (wrapWireByteKEM nSeedH nEKPQ nEKTrad nCTPQ nCTTrad inner sampleSeed).decaps dk ctBytes := by
  simp only [decapsByteOracle, wrapWireByteKEM, evalPure_queryKDFOption, hDeriveSnd]
  by_cases hLen : dk.length = nSeedH
  · simp only [hLen, ↓reduceIte]
    cases decodeHybridCiphertextBytes nCTPQ nCTTrad ctBytes with
    | none => rfl
    | some ct =>
      cases expandSeed dk with
      | none => rfl
      | some sk => simp only [Option.bind_some, hDec]
  · simp only [hLen, ↓reduceIte]
    have hExpNone : expandSeed dk = none := by
      cases h : expandSeed dk with
      | none => rfl
      | some sk => exact absurd (hExpandLen dk sk h) hLen
    cases decodeHybridCiphertextBytes nCTPQ nCTTrad ctBytes with
    | none => rfl
    | some ct => simp only [Option.bind_some, hExpNone, Option.bind_none, Option.map_none]

/-- Pure evaluation of `decapsByteOracle` on the shared-seed `UG` KDF input equals
`ugByteKEM.decaps`, tying `decapsByteOracle_reject_of_length_ne` directly to `ugByteKEM`. -/
theorem evalPure_decapsByteOracle_ug {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes)
    (nSeedH : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte)) (dk ctBytes : List Byte) :
    OracleComp.evalPure kdf
      (decapsByteOracle pqSizes.nCT grpSizes.nElem
        (fun dk ct =>
          (expandDecapsKeyG kemPQ groupT
            (prgExpandSeedBytes nSeedH pqSizes.nSeed grpSizes.nSeed prg) dk).bind fun sk =>
              ugDecapsKDFInput kemPQ groupT encodeUniversalBytes label sk ct)
        dk ctBytes) =
      (ugByteKEM kemPQ pqSizes groupT grpSizes nSeedH prg kdf label sampleSeed).decaps dk ctBytes :=
  evalPure_decapsByteOracle_wrapWireByteKEM nSeedH pqSizes.nEK grpSizes.nElem pqSizes.nCT
    grpSizes.nElem _ sampleSeed _ kdf _
    (fun dk sk h => by
      obtain ⟨_, _, _, _, _, hprg, _, _, _⟩ := expandDecapsKeyG_eq_some_iff.mp h
      exact (length_of_prgExpandSeedBytes_eq_some hprg).1)
    (fun dk => by simp only [ugComponentKEM, Option.map_map, Function.comp_def, Option.map_id'])
    (fun _ _ => by
      simp only [ugComponentKEM, ugDecapsExpanded, ugDecapsExpandedOracle, evalPure_queryKDFOption])
    dk ctBytes

/-- Pure evaluation of `decapsByteOracle` on the shared-seed `CG` KDF input equals
`cgByteKEM.decaps`, tying `decapsByteOracle_reject_of_length_ne` directly to `cgByteKEM`. -/
theorem evalPure_decapsByteOracle_cg {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes)
    (nSeedH : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte)) (dk ctBytes : List Byte) :
    OracleComp.evalPure kdf
      (decapsByteOracle pqSizes.nCT grpSizes.nElem
        (fun dk ct =>
          (expandDecapsKeyG kemPQ groupT
            (prgExpandSeedBytes nSeedH pqSizes.nSeed grpSizes.nSeed prg) dk).bind fun sk =>
              cgDecapsKDFInput kemPQ groupT encodeC2PRIBytes label sk ct)
        dk ctBytes) =
      (cgByteKEM kemPQ pqSizes groupT grpSizes nSeedH prg kdf label sampleSeed).decaps dk ctBytes :=
  evalPure_decapsByteOracle_wrapWireByteKEM nSeedH pqSizes.nEK grpSizes.nElem pqSizes.nCT
    grpSizes.nElem _ sampleSeed _ kdf _
    (fun dk sk h => by
      obtain ⟨_, _, _, _, _, hprg, _, _, _⟩ := expandDecapsKeyG_eq_some_iff.mp h
      exact (length_of_prgExpandSeedBytes_eq_some hprg).1)
    (fun dk => by
      simp only [cgComponentKEM, ugComponentKEM, Option.map_map, Function.comp_def, Option.map_id'])
    (fun _ _ => by
      simp only [cgComponentKEM, ugComponentKEM, ugDecapsExpanded, ugDecapsExpandedOracle,
        cgDecapsKDFInput, evalPure_queryKDFOption])
    dk ctBytes

/-- Pure evaluation of `decapsByteOracle` on the shared-seed `CK` KDF input equals
`ckByteKEM.decaps`, tying `decapsByteOracle_reject_of_length_ne` directly to `ckByteKEM`. -/
theorem evalPure_decapsByteOracle_ck
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (kemTrad : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (tradSizes : ComponentKEM.ByteSizes)
    (nSeedH : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte)) (dk ctBytes : List Byte) :
    OracleComp.evalPure kdf
      (decapsByteOracle pqSizes.nCT tradSizes.nCT
        (fun dk ct =>
          (expandDecapsKeyK kemPQ kemTrad
            (prgExpandSeedBytes nSeedH pqSizes.nSeed tradSizes.nSeed prg) dk).bind fun sk =>
              ckDecapsKDFInput kemPQ kemTrad encodeC2PRIBytes label sk ct)
        dk ctBytes) =
      (ckByteKEM kemPQ pqSizes kemTrad tradSizes nSeedH prg kdf label sampleSeed).decaps dk
        ctBytes :=
  evalPure_decapsByteOracle_wrapWireByteKEM nSeedH pqSizes.nEK tradSizes.nEK pqSizes.nCT
    tradSizes.nCT _ sampleSeed _ kdf _
    (fun dk sk h => by
      obtain ⟨_, _, _, _, _, _, hprg, _, _, _⟩ := expandDecapsKeyK_eq_some_iff.mp h
      exact (length_of_prgExpandSeedBytes_eq_some hprg).1)
    (fun dk => by simp only [ckComponentKEM, Option.map_map, Function.comp_def, Option.map_id'])
    (fun _ _ => by
      simp only [ckComponentKEM, ckDecapsExpanded, ckDecapsExpandedOracle, evalPure_queryKDFOption])
    dk ctBytes

private theorem wrapWireByteKEM_deriveKeyPair_distEq {SK : Type}
    (nSeedH nEKPQ nEKTrad nCTPQ nCTTrad : ℕ)
    (inner : ComponentKEM (HybridPublicKey (List Byte) (List Byte)) SK
      (HybridCiphertext (List Byte) (List Byte)) (List Byte) (List Byte))
    (sampleSeed : ProbComp (List Byte)) :
    DeriveKeyPairDistEq
      (wrapWireByteKEM nSeedH nEKPQ nEKTrad nCTPQ nCTTrad inner sampleSeed) sampleSeed := by
  simp only [DeriveKeyPairDistEq, wrapWireByteKEM, ProbComp.eval_map, ProbComp.eval_bind, PMF.map]
  congr 1
  funext seed
  simp only [Function.comp_apply]
  split_ifs <;> rfl

private theorem wrapWireByteKEM_derive_correct {SK : Type}
    {nSeedH nEKPQ nEKTrad nCTPQ nCTTrad : ℕ}
    {inner : ComponentKEM (HybridPublicKey (List Byte) (List Byte)) SK
      (HybridCiphertext (List Byte) (List Byte)) (List Byte) (List Byte)}
    {sampleSeed : ProbComp (List Byte)}
    (hInner : inner.Correct)
    (hDeriveLen : ∀ seed ek sk, inner.deriveKeyPair seed = some (ek, sk) →
      ek.pq.length = nEKPQ ∧ ek.trad.length = nEKTrad)
    (hEncCTLen : ∀ ek ct ss, some (ct, ss) ∈ (ProbComp.eval (inner.encaps ek)).support →
      ct.pq.length = nCTPQ ∧ ct.trad.length = nCTTrad)
    {seed : List Byte} {keys : List Byte × List Byte}
    (hseed : (wrapWireByteKEM nSeedH nEKPQ nEKTrad nCTPQ nCTTrad inner sampleSeed).deriveKeyPair
      seed = some keys)
    {ctBytes ss : List Byte}
    (hout : some (ctBytes, ss) ∈ (ProbComp.eval ((wrapWireByteKEM nSeedH nEKPQ nEKTrad nCTPQ nCTTrad
      inner sampleSeed).encaps keys.1)).support) :
    (wrapWireByteKEM nSeedH nEKPQ nEKTrad nCTPQ nCTTrad inner sampleSeed).decaps keys.2 ctBytes =
      some ss := by
  simp only [wrapWireByteKEM] at hseed
  split_ifs at hseed with hLen
  simp only [Option.map_eq_some_iff] at hseed
  obtain ⟨⟨ek, sk⟩, hder, rfl⟩ := hseed
  obtain ⟨hEK1, hEK2⟩ := hDeriveLen seed ek sk hder
  simp only [wrapWireByteKEM, decodeHybridPublicKeyBytes_encode hEK1 hEK2] at hout
  supp_cases hout with ⟨inOut, hinOut, hEq⟩
  cases inOut with
  | none => simp only [Option.map_none, reduceCtorEq] at hEq
  | some p =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    have hdec := hInner.derive_correct seed (ek, sk) hder p.1 p.2 hinOut
    obtain ⟨hCT1, hCT2⟩ := hEncCTLen ek p.1 p.2 hinOut
    simp only [wrapWireByteKEM, hLen, ↓reduceIte, decodeHybridCiphertextBytes_encode hCT1 hCT2,
      hder, Option.map_some, Option.bind_some, hdec]

private theorem wrapWireByteKEM_correct {SK : Type}
    {nSeedH nEKPQ nEKTrad nCTPQ nCTTrad : ℕ}
    {inner : ComponentKEM (HybridPublicKey (List Byte) (List Byte)) SK
      (HybridCiphertext (List Byte) (List Byte)) (List Byte) (List Byte)}
    {sampleSeed : ProbComp (List Byte)}
    (hInner : inner.Correct)
    (hDeriveLen : ∀ seed ek sk, inner.deriveKeyPair seed = some (ek, sk) →
      ek.pq.length = nEKPQ ∧ ek.trad.length = nEKTrad)
    (hEncCTLen : ∀ ek ct ss, some (ct, ss) ∈ (ProbComp.eval (inner.encaps ek)).support →
      ct.pq.length = nCTPQ ∧ ct.trad.length = nCTTrad) :
    (wrapWireByteKEM nSeedH nEKPQ nEKTrad nCTPQ nCTTrad inner sampleSeed).Correct :=
  ComponentKEM.Correct.of_derive_eq
    (wrapWireByteKEM_deriveKeyPair_distEq nSeedH nEKPQ nEKTrad nCTPQ nCTTrad inner sampleSeed)
    (fun _ _ hseed _ _ hout =>
      wrapWireByteKEM_derive_correct hInner hDeriveLen hEncCTLen hseed hout)

private theorem wrapWireByteKEM_byteWellFormed {SK : Type}
    {nSeedH nEKPQ nEKTrad nCTPQ nCTTrad nSS : ℕ}
    {inner : ComponentKEM (HybridPublicKey (List Byte) (List Byte)) SK
      (HybridCiphertext (List Byte) (List Byte)) (List Byte) (List Byte)}
    {sampleSeed : ProbComp (List Byte)}
    (hDeriveLen : ∀ seed ek sk, inner.deriveKeyPair seed = some (ek, sk) →
      ek.pq.length = nEKPQ ∧ ek.trad.length = nEKTrad)
    (hEncLen : ∀ ek ct ss, some (ct, ss) ∈ (ProbComp.eval (inner.encaps ek)).support →
      ct.pq.length = nCTPQ ∧ ct.trad.length = nCTTrad ∧ ss.length = nSS)
    (hDecLen : ∀ sk ct ss, inner.decaps sk ct = some ss → ss.length = nSS) :
    (wrapWireByteKEM nSeedH nEKPQ nEKTrad nCTPQ nCTTrad inner sampleSeed).ByteWellFormed
      ⟨nSeedH, nEKPQ + nEKTrad, nSeedH, nCTPQ + nCTTrad, nSS⟩ where
  generate_lengths keys hkeys := by
    rw [← wrapWireByteKEM_deriveKeyPair_distEq nSeedH nEKPQ nEKTrad nCTPQ nCTTrad inner sampleSeed]
      at hkeys
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff, wrapWireByteKEM] at hkeys
    obtain ⟨seed, _, hder⟩ := hkeys
    split_ifs at hder with hLen
    simp only [Option.map_eq_some_iff] at hder
    obtain ⟨⟨ek, sk⟩, hinner, rfl⟩ := hder
    obtain ⟨h1, h2⟩ := hDeriveLen seed ek sk hinner
    exact ⟨by simp only [length_encodeHybridPublicKeyBytes, h1, h2], hLen⟩
  derive_lengths seed keys hseed := by
    simp only [wrapWireByteKEM] at hseed
    split_ifs at hseed with hLen
    simp only [Option.map_eq_some_iff] at hseed
    obtain ⟨⟨ek, sk⟩, hinner, rfl⟩ := hseed
    obtain ⟨h1, h2⟩ := hDeriveLen seed ek sk hinner
    exact ⟨hLen, by simp only [length_encodeHybridPublicKeyBytes, h1, h2], hLen⟩
  encaps_lengths ekBytes ctBytes ss hout := by
    simp only [wrapWireByteKEM] at hout
    cases hdek : decodeHybridPublicKeyBytes nEKPQ nEKTrad ekBytes with
    | none =>
      rw [hdek] at hout
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hout
    | some ek =>
      rw [hdek] at hout
      obtain ⟨hEK1, hEK2, hEKEq⟩ := decodeHybridPublicKeyBytes_eq_some_iff.mp hdek
      supp_cases hout with ⟨inOut, hinOut, hEq⟩
      cases inOut with
      | none => simp only [Option.map_none, reduceCtorEq] at hEq
      | some p =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        obtain ⟨hCT1, hCT2, hSS⟩ := hEncLen ek p.1 p.2 hinOut
        exact ⟨by rw [← hEKEq, length_encodeHybridPublicKeyBytes, hEK1, hEK2],
          by simp only [length_encodeHybridCiphertextBytes, hCT1, hCT2], hSS⟩
  decaps_lengths dk ctBytes ss hdec := by
    simp only [wrapWireByteKEM] at hdec
    split_ifs at hdec with hLen
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hdec
    obtain ⟨ct, hct, _, ⟨⟨_, sk⟩, _, rfl⟩, hinner⟩ := hdec
    obtain ⟨hCT1, hCT2, hCTEq⟩ := decodeHybridCiphertextBytes_eq_some_iff.mp hct
    exact ⟨hLen, by rw [← hCTEq, length_encodeHybridCiphertextBytes, hCT1, hCT2],
      hDecLen sk ct ss hinner⟩

private theorem lengths_of_prepareEncapsG {Elem Scalar : Type}
    {kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {pqSizes : ComponentKEM.ByteSizes}
    {groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte)}
    {grpSizes : NominalGroup.Sizes}
    (hPQWF : kemPQ.ByteWellFormed pqSizes) (hL : groupT.Lawful)
    (hGrpWF : groupT.ByteWellFormed grpSizes)
    {ek : HybridPublicKey (List Byte) (List Byte)}
    {prep : PreparedEncaps (List Byte) (List Byte) (List Byte) (List Byte)}
    (hmem : some prep ∈ (ProbComp.eval (prepareEncapsG kemPQ groupT ek)).support) :
    prep.ctPQ.length = pqSizes.nCT ∧ prep.ctTrad.length = grpSizes.nElem := by
  supp_cases hmem [prepareEncapsG] with ⟨pqOut, hpqOut, hrest⟩
  cases pqOut with
  | none => simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hrest
  | some p =>
    supp_cases hrest with ⟨seed, _, hrest₂⟩
    cases hrand : groupT.randomScalar seed with
    | none =>
      rw [hrand] at hrest₂
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hrest₂
    | some skE =>
      simp only [hrand] at hrest₂
      cases hdh : groupT.dhSharedSecret ek.trad skE with
      | none =>
        simp only [hdh, ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hrest₂
      | some ssT =>
        simp only [hdh, ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hrest₂
        subst hrest₂
        exact ⟨(hPQWF.encaps_lengths ek.pq p.1 p.2 hpqOut).2.1,
          hGrpWF.length_publicKey hL (hL.randomScalar_valid seed skE hrand)⟩

private theorem groupByteKEM_correct {Elem Scalar : Type}
    {kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {pqSizes : ComponentKEM.ByteSizes}
    {groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte)}
    {grpSizes : NominalGroup.Sizes}
    (fmt : QSFInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)
      (List Byte) → List Byte)
    (nSeedH : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte))
    (hPQ : kemPQ.Correct) (hPQWF : kemPQ.ByteWellFormed pqSizes)
    (hL : groupT.Lawful) (hGrpWF : groupT.ByteWellFormed grpSizes) :
    (wrapWireByteKEM nSeedH pqSizes.nEK grpSizes.nElem pqSizes.nCT grpSizes.nElem
      (ugComponentKEM kemPQ groupT fmt label
        (prgExpandSeedBytes nSeedH pqSizes.nSeed grpSizes.nSeed prg) kdf)
      sampleSeed).Correct := by
  refine wrapWireByteKEM_correct
    (ugComponentKEM_correct kemPQ groupT fmt label _ kdf hPQ hL)
    (fun seed ek sk hder => by
      simp only [ugComponentKEM, Option.map_eq_some_iff] at hder
      obtain ⟨sk', hExp, hpair⟩ := hder
      cases hpair
      obtain ⟨s₁, s₂, ekPQ, dkPQ, dkT, _, hpq, hdkT, rfl⟩ := expandDecapsKeyG_eq_some_iff.mp hExp
      exact ⟨(hPQWF.derive_lengths s₁ (ekPQ, dkPQ) hpq).2.1,
        hGrpWF.length_publicKey hL (hL.randomScalar_valid s₂ dkT hdkT)⟩)
    (fun ek ct ss hmem => by
      supp_cases hmem [ugComponentKEM, ugEncaps] with ⟨prep?, hprep?, hEq⟩
      cases prep? with
      | none => simp only [Option.map_none, reduceCtorEq] at hEq
      | some prep =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
        obtain ⟨rfl, _⟩ := hEq
        exact lengths_of_prepareEncapsG hPQWF hL hGrpWF hprep?)

private theorem groupByteKEM_byteWellFormed {Elem Scalar : Type}
    {kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {pqSizes : ComponentKEM.ByteSizes}
    {groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte)}
    {grpSizes : NominalGroup.Sizes}
    (fmt : QSFInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)
      (List Byte) → List Byte)
    (nSeedH nSS : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte))
    (hPQWF : kemPQ.ByteWellFormed pqSizes) (hL : groupT.Lawful)
    (hGrpWF : groupT.ByteWellFormed grpSizes) (hKDF : ∀ d, (kdf d).length = nSS) :
    (wrapWireByteKEM nSeedH pqSizes.nEK grpSizes.nElem pqSizes.nCT grpSizes.nElem
      (ugComponentKEM kemPQ groupT fmt label
        (prgExpandSeedBytes nSeedH pqSizes.nSeed grpSizes.nSeed prg) kdf)
      sampleSeed).ByteWellFormed
      ⟨nSeedH, pqSizes.nEK + grpSizes.nElem, nSeedH, pqSizes.nCT + grpSizes.nElem, nSS⟩ :=
  wrapWireByteKEM_byteWellFormed
    (fun seed ek sk hder => by
      simp only [ugComponentKEM, Option.map_eq_some_iff] at hder
      obtain ⟨sk', hExp, hpair⟩ := hder
      cases hpair
      obtain ⟨s₁, s₂, ekPQ, dkPQ, dkT, _, hpq, hdkT, rfl⟩ := expandDecapsKeyG_eq_some_iff.mp hExp
      exact ⟨(hPQWF.derive_lengths s₁ (ekPQ, dkPQ) hpq).2.1,
        hGrpWF.length_publicKey hL (hL.randomScalar_valid s₂ dkT hdkT)⟩)
    (fun ek ct ss hmem => by
      supp_cases hmem [ugComponentKEM, ugEncaps] with ⟨prep?, hprep?, hEq⟩
      cases prep? with
      | none => simp only [Option.map_none, reduceCtorEq] at hEq
      | some prep =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        obtain ⟨h1, h2⟩ := lengths_of_prepareEncapsG hPQWF hL hGrpWF hprep?
        exact ⟨h1, h2, hKDF _⟩)
    (fun sk ct ss hdec => by
      simp only [ugComponentKEM, ugDecapsExpanded, ugDecapsExpandedOracle, evalPure_queryKDFOption,
        Option.map_eq_some_iff] at hdec
      obtain ⟨d, _, rfl⟩ := hdec
      exact hKDF d)

/-- **Conditional exact correctness of wire-byte `UG`** (`ugByteKEM`) over any seed distribution
`sampleSeed`, including rejection-capable samplers where some seeds return `none`. -/
theorem ugByteKEM_correct {Elem Scalar : Type}
    {kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {pqSizes : ComponentKEM.ByteSizes}
    {groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte)}
    {grpSizes : NominalGroup.Sizes}
    (nSeedH : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte))
    (hPQ : kemPQ.Correct) (hPQWF : kemPQ.ByteWellFormed pqSizes)
    (hL : groupT.Lawful) (hGrpWF : groupT.ByteWellFormed grpSizes) :
    (ugByteKEM kemPQ pqSizes groupT grpSizes nSeedH prg kdf label sampleSeed).Correct :=
  groupByteKEM_correct encodeUniversalBytes nSeedH prg kdf label sampleSeed hPQ hPQWF hL hGrpWF

/-- **Fixed-width byte well-formedness of wire-byte `UG`** (`ugByteKEM`). -/
theorem ugByteKEM_byteWellFormed {Elem Scalar : Type}
    {kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {pqSizes : ComponentKEM.ByteSizes}
    {groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte)}
    {grpSizes : NominalGroup.Sizes}
    (nSeedH nSS : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte))
    (hPQWF : kemPQ.ByteWellFormed pqSizes) (hL : groupT.Lawful)
    (hGrpWF : groupT.ByteWellFormed grpSizes) (hKDF : ∀ d, (kdf d).length = nSS) :
    (ugByteKEM kemPQ pqSizes groupT grpSizes nSeedH prg kdf label sampleSeed).ByteWellFormed
      ⟨nSeedH, pqSizes.nEK + grpSizes.nElem, nSeedH, pqSizes.nCT + grpSizes.nElem, nSS⟩ :=
  groupByteKEM_byteWellFormed encodeUniversalBytes nSeedH nSS prg kdf label sampleSeed hPQWF hL
    hGrpWF hKDF

/-- **Conditional exact correctness of wire-byte `CG`** (`cgByteKEM`) over any seed distribution
`sampleSeed`, including rejection-capable samplers where some seeds return `none`. -/
theorem cgByteKEM_correct {Elem Scalar : Type}
    {kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {pqSizes : ComponentKEM.ByteSizes}
    {groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte)}
    {grpSizes : NominalGroup.Sizes}
    (nSeedH : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte))
    (hPQ : kemPQ.Correct) (hPQWF : kemPQ.ByteWellFormed pqSizes)
    (hL : groupT.Lawful) (hGrpWF : groupT.ByteWellFormed grpSizes) :
    (cgByteKEM kemPQ pqSizes groupT grpSizes nSeedH prg kdf label sampleSeed).Correct :=
  groupByteKEM_correct (fun inp => encodeC2PRIBytes inp.toC2PRIInput) nSeedH prg kdf label
    sampleSeed hPQ hPQWF hL hGrpWF

/-- **Fixed-width byte well-formedness of wire-byte `CG`** (`cgByteKEM`). -/
theorem cgByteKEM_byteWellFormed {Elem Scalar : Type}
    {kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {pqSizes : ComponentKEM.ByteSizes}
    {groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte)}
    {grpSizes : NominalGroup.Sizes}
    (nSeedH nSS : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte))
    (hPQWF : kemPQ.ByteWellFormed pqSizes) (hL : groupT.Lawful)
    (hGrpWF : groupT.ByteWellFormed grpSizes) (hKDF : ∀ d, (kdf d).length = nSS) :
    (cgByteKEM kemPQ pqSizes groupT grpSizes nSeedH prg kdf label sampleSeed).ByteWellFormed
      ⟨nSeedH, pqSizes.nEK + grpSizes.nElem, nSeedH, pqSizes.nCT + grpSizes.nElem, nSS⟩ :=
  groupByteKEM_byteWellFormed (fun inp => encodeC2PRIBytes inp.toC2PRIInput) nSeedH nSS prg kdf
    label sampleSeed hPQWF hL hGrpWF hKDF

private theorem lengths_of_prepareEncapsK
    {kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {pqSizes : ComponentKEM.ByteSizes}
    {kemTrad : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {tradSizes : ComponentKEM.ByteSizes}
    (hPQWF : kemPQ.ByteWellFormed pqSizes) (hTradWF : kemTrad.ByteWellFormed tradSizes)
    {ek : HybridPublicKey (List Byte) (List Byte)}
    {prep : PreparedEncaps (List Byte) (List Byte) (List Byte) (List Byte)}
    (hmem : some prep ∈ (ProbComp.eval (prepareEncapsK kemPQ kemTrad ek)).support) :
    prep.ctPQ.length = pqSizes.nCT ∧ prep.ctTrad.length = tradSizes.nCT := by
  supp_cases hmem [prepareEncapsK] with ⟨pqOut, hpqOut, hrest⟩
  cases pqOut with
  | none => simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hrest
  | some p =>
    supp_cases hrest with ⟨tOut, htOut, hrest₂⟩
    cases tOut with
    | none => simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hrest₂
    | some t =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hrest₂
      subst hrest₂
      exact ⟨(hPQWF.encaps_lengths ek.pq p.1 p.2 hpqOut).2.1,
        (hTradWF.encaps_lengths ek.trad t.1 t.2 htOut).2.1⟩

/-- **Conditional exact correctness of wire-byte `CK`** (`ckByteKEM`) over any seed distribution
`sampleSeed`, including rejection-capable samplers where some seeds return `none`. -/
theorem ckByteKEM_correct
    {kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {pqSizes : ComponentKEM.ByteSizes}
    {kemTrad : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {tradSizes : ComponentKEM.ByteSizes}
    (nSeedH : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte))
    (hPQ : kemPQ.Correct) (hPQWF : kemPQ.ByteWellFormed pqSizes)
    (hTrad : kemTrad.Correct) (hTradWF : kemTrad.ByteWellFormed tradSizes) :
    (ckByteKEM kemPQ pqSizes kemTrad tradSizes nSeedH prg kdf label sampleSeed).Correct := by
  refine wrapWireByteKEM_correct
    (ckComponentKEM_correct kemPQ kemTrad encodeC2PRIBytes label _ kdf hPQ hTrad)
    (fun seed ek sk hder => by
      simp only [ckComponentKEM, Option.map_eq_some_iff] at hder
      obtain ⟨sk', hExp, hpair⟩ := hder
      cases hpair
      obtain ⟨s₁, s₂, ekPQ, dkPQ, ekT, dkT, _, hpq, htrad, rfl⟩ :=
        expandDecapsKeyK_eq_some_iff.mp hExp
      exact ⟨(hPQWF.derive_lengths s₁ (ekPQ, dkPQ) hpq).2.1,
        (hTradWF.derive_lengths s₂ (ekT, dkT) htrad).2.1⟩)
    (fun ek ct ss hmem => by
      supp_cases hmem [ckComponentKEM, ckEncaps] with ⟨prep?, hprep?, hEq⟩
      cases prep? with
      | none => simp only [Option.map_none, reduceCtorEq] at hEq
      | some prep =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
        obtain ⟨rfl, _⟩ := hEq
        exact lengths_of_prepareEncapsK hPQWF hTradWF hprep?)

/-- **Fixed-width byte well-formedness of wire-byte `CK`** (`ckByteKEM`). -/
theorem ckByteKEM_byteWellFormed
    {kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {pqSizes : ComponentKEM.ByteSizes}
    {kemTrad : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {tradSizes : ComponentKEM.ByteSizes}
    (nSeedH nSS : ℕ) (prg kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte))
    (hPQWF : kemPQ.ByteWellFormed pqSizes) (hTradWF : kemTrad.ByteWellFormed tradSizes)
    (hKDF : ∀ d, (kdf d).length = nSS) :
    (ckByteKEM kemPQ pqSizes kemTrad tradSizes nSeedH prg kdf label sampleSeed).ByteWellFormed
      ⟨nSeedH, pqSizes.nEK + tradSizes.nEK, nSeedH, pqSizes.nCT + tradSizes.nCT, nSS⟩ :=
  wrapWireByteKEM_byteWellFormed
    (fun seed ek sk hder => by
      simp only [ckComponentKEM, Option.map_eq_some_iff] at hder
      obtain ⟨sk', hExp, hpair⟩ := hder
      cases hpair
      obtain ⟨s₁, s₂, ekPQ, dkPQ, ekT, dkT, _, hpq, htrad, rfl⟩ :=
        expandDecapsKeyK_eq_some_iff.mp hExp
      exact ⟨(hPQWF.derive_lengths s₁ (ekPQ, dkPQ) hpq).2.1,
        (hTradWF.derive_lengths s₂ (ekT, dkT) htrad).2.1⟩)
    (fun ek ct ss hmem => by
      supp_cases hmem [ckComponentKEM, ckEncaps] with ⟨prep?, hprep?, hEq⟩
      cases prep? with
      | none => simp only [Option.map_none, reduceCtorEq] at hEq
      | some prep =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        obtain ⟨h1, h2⟩ := lengths_of_prepareEncapsK hPQWF hTradWF hprep?
        exact ⟨h1, h2, hKDF _⟩)
    (fun sk ct ss hdec => by
      simp only [ckComponentKEM, ckDecapsExpanded, ckDecapsExpandedOracle, evalPure_queryKDFOption,
        Option.map_eq_some_iff] at hdec
      obtain ⟨d, _, rfl⟩ := hdec
      exact hKDF d)

end WireByteFrameworks

/-! ### Non-Vacuity and Explicit-Rejection Boundary Witnesses -/

section NonVacuity

private def demoKEMSizes : ComponentKEM.ByteSizes := ⟨1, 1, 1, 1, 1⟩

private def demoExplicitKEM :
    ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) where
  generateKeyPair := pure (some ([0x02], [0x02]))
  deriveKeyPair
    | [s] => some ([s], [s])
    | _ => none
  encaps
    | [ek] => pure (some ([ek], [ek]))
    | _ => pure none
  decaps dk ct := if ct.length = 1 ∧ ct = dk then some ct else none

private def demoGroupSizes : NominalGroup.Sizes := ⟨2, 1, 1⟩

private def demoZMod5Group :
    NominalGroup (ZMod 5) (ZMod 5) (List Byte) (List Byte) (List Byte) where
  generator := 1
  serializeElement e := [⟨e.val, by have := e.val_lt; omega⟩]
  deserializeElement
    | [b] => if b.val < 5 then some (b.val : ZMod 5) else none
    | _ => none
  expElem e x := x * e
  randomScalar
    | [b₁, b₂] =>
      if 0 < b₁.val ∧ b₁.val < 5 then some (b₁.val : ZMod 5)
      else if 0 < b₂.val ∧ b₂.val < 5 then some (b₂.val : ZMod 5)
      else none
    | _ => none
  sampleSeed :=
    (fun i : Fin 2 => if i = 0 then [0x01, 0x02] else [0x00, 0x00]) <$> ProbComp.unifFin 1
  sampleScalar := pure 2
  elementToSharedSecret e := if e = 0 then none else some [⟨e.val, by have := e.val_lt; omega⟩]
  validScalar x := x ≠ 0

private def demoSeedDist : ProbComp (List Byte) :=
  (fun i : Fin 2 => if i = 0 then [0x02] else [0x00]) <$> ProbComp.unifFin 1

private def demoGroupPRG (s : List Byte) : List Byte :=
  if s = [0x00] then [0x00, 0x00, 0x00] else s ++ [0x01, 0x02]

private def demoFixedKDF (d : List Byte) : List Byte :=
  [d.headD 0x00]

private theorem demoExplicitKEM_correct : demoExplicitKEM.Correct where
  generate_correct keys hkeys ct ss hout := by
    supp_cases hkeys [demoExplicitKEM]
    supp_cases hout [demoExplicitKEM]
    rfl
  derive_correct seed keys hseed ct ss hout := by
    match seed with
    | [s] =>
      simp only [demoExplicitKEM, Option.some.injEq] at hseed
      subst hseed
      supp_cases hout [demoExplicitKEM]
      simp only [demoExplicitKEM, List.length_singleton, and_self, ↓reduceIte]
    | [] | _ :: _ :: _ => simp only [demoExplicitKEM, reduceCtorEq] at hseed

private theorem demoExplicitKEM_wf : demoExplicitKEM.ByteWellFormed demoKEMSizes where
  generate_lengths keys hkeys := by
    supp_cases hkeys [demoExplicitKEM]
    exact ⟨rfl, rfl⟩
  derive_lengths seed keys hseed := by
    match seed with
    | [s] =>
      simp only [demoExplicitKEM, Option.some.injEq] at hseed
      subst hseed
      exact ⟨rfl, rfl, rfl⟩
    | [] | _ :: _ :: _ => simp only [demoExplicitKEM, reduceCtorEq] at hseed
  encaps_lengths ek ct ss hout := by
    match ek with
    | [b] =>
      supp_cases hout [demoExplicitKEM]
      exact ⟨rfl, rfl, rfl⟩
    | [] | _ :: _ :: _ =>
      simp only [demoExplicitKEM, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        reduceCtorEq] at hout
  decaps_lengths dk ct ss hdec := by
    simp only [demoExplicitKEM] at hdec
    split_ifs at hdec with h
    cases hdec
    exact ⟨by rw [← h.2]; exact h.1, h.1, h.1⟩

private theorem demoZMod5Group_lawful : demoZMod5Group.Lawful :=
  NominalGroup.Lawful.of_mulAction (R := ZMod 5) (fun _ _ => rfl)
    (fun e _ => by simp only [demoZMod5Group, ZMod.val_lt, ↓reduceIte, ZMod.natCast_zmod_val])
    (fun _ _ _ => trivial)
    (fun _ _ => trivial)
    (fun x hx => by
      supp_cases hx [demoZMod5Group]
      change (2 : ZMod 5) ≠ 0
      decide)
    (fun seed x hx => by
      match seed with
      | [b₁, b₂] =>
        simp only [demoZMod5Group] at hx
        split_ifs at hx with h₁ h₂
        · cases hx
          intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt h₁.2, ZMod.val_zero] at hv
          omega
        · cases hx
          intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt h₂.2, ZMod.val_zero] at hv
          omega
      | [] | [_] | _ :: _ :: _ :: _ => simp only [demoZMod5Group, reduceCtorEq] at hx)
    (fun x y hx hy => by
      dsimp only [demoZMod5Group] at hx hy
      have hne : y * x ≠ 0 := by
        revert x y hx hy
        decide
      simp only [demoZMod5Group, smul_eq_mul, mul_one, hne, ↓reduceIte, Option.isSome_some])

private theorem demoZMod5Group_wf : demoZMod5Group.ByteWellFormed demoGroupSizes where
  length_serializeElement _ _ := rfl
  length_of_deserializeElement_eq_some bytes _ h := by
    rcases bytes with _ | ⟨_, _ | _⟩ <;> simp_all [demoZMod5Group, demoGroupSizes]
  length_of_randomScalar_eq_some seed _ h := by
    rcases seed with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp_all [demoZMod5Group, demoGroupSizes]
  length_of_elementToSharedSecret_eq_some _ _ h := by
    dsimp only [demoZMod5Group] at h
    split_ifs at h
    cases h
    rfl

private example :
    -- 1. Concrete wire-byte UG, CG, CK correctness & ByteWellFormed over rejection-capable seeds
    (ugByteKEM demoExplicitKEM demoKEMSizes demoZMod5Group demoGroupSizes
      1 demoGroupPRG demoFixedKDF xWingLabel demoSeedDist).Correct ∧
    (ugByteKEM demoExplicitKEM demoKEMSizes demoZMod5Group demoGroupSizes
      1 demoGroupPRG demoFixedKDF xWingLabel demoSeedDist).ByteWellFormed ⟨1, 2, 1, 2, 1⟩ ∧
    (cgByteKEM demoExplicitKEM demoKEMSizes demoZMod5Group demoGroupSizes
      1 demoGroupPRG demoFixedKDF xWingLabel demoSeedDist).Correct ∧
    (cgByteKEM demoExplicitKEM demoKEMSizes demoZMod5Group demoGroupSizes
      1 demoGroupPRG demoFixedKDF xWingLabel demoSeedDist).ByteWellFormed ⟨1, 2, 1, 2, 1⟩ ∧
    (ckByteKEM demoExplicitKEM demoKEMSizes demoExplicitKEM demoKEMSizes
      1 (fun s => s ++ [0x02]) demoFixedKDF xWingLabel demoSeedDist).Correct ∧
    (ckByteKEM demoExplicitKEM demoKEMSizes demoExplicitKEM demoKEMSizes
      1 (fun s => s ++ [0x02]) demoFixedKDF xWingLabel demoSeedDist).ByteWellFormed
        ⟨1, 2, 1, 2, 1⟩ ∧
    -- 2. Wrong hybrid seed length is rejected by `deriveKeyPair` and `decaps`
    (ugByteKEM demoExplicitKEM demoKEMSizes demoZMod5Group demoGroupSizes
      1 demoGroupPRG demoFixedKDF xWingLabel demoSeedDist).deriveKeyPair [0x02, 0x02] = none ∧
    -- 3. Rejection-capable keygen & ephemeral encapsulation emit both `none` and valid `some`
    none ∈ (ProbComp.eval (ugByteKEM demoExplicitKEM demoKEMSizes demoZMod5Group demoGroupSizes
      1 demoGroupPRG demoFixedKDF xWingLabel demoSeedDist).generateKeyPair).support ∧
    some ([0x02, 0x01], [0x02]) ∈
      (ProbComp.eval (ugByteKEM demoExplicitKEM demoKEMSizes demoZMod5Group demoGroupSizes
        1 demoGroupPRG demoFixedKDF xWingLabel demoSeedDist).generateKeyPair).support ∧
    none ∈ (ProbComp.eval ((ugByteKEM demoExplicitKEM demoKEMSizes demoZMod5Group demoGroupSizes
      1 demoGroupPRG demoFixedKDF xWingLabel demoSeedDist).encaps [0x02, 0x01])).support ∧
    some ([0x02, 0x01], [0x02]) ∈
      (ProbComp.eval ((ugByteKEM demoExplicitKEM demoKEMSizes demoZMod5Group demoGroupSizes
        1 demoGroupPRG demoFixedKDF xWingLabel demoSeedDist).encaps [0x02, 0x01])).support ∧
    -- 4. Positive non-failing path makes >0 (specifically 1) KDF query
    ¬ (ugDecapsExpandedOracle demoExplicitKEM demoZMod5Group encodeUniversalBytes xWingLabel
        (K := List Byte) ⟨[0x02], 2, [0x02], demoZMod5Group.publicKey 2⟩
        ⟨[0x02], demoZMod5Group.publicKey 3⟩).IsQueryBounded 0 ∧
    -- 5. Every failing path explicitly rejects with 0 KDF queries
    (ugDecapsExpandedOracle demoExplicitKEM demoZMod5Group encodeUniversalBytes xWingLabel
        (K := List Byte) ⟨[0x02], 2, [0x02], demoZMod5Group.publicKey 2⟩
        ⟨[0x03], demoZMod5Group.publicKey 3⟩).IsQueryBounded 0 ∧
    (cgDecapsExpandedOracle demoExplicitKEM demoZMod5Group encodeC2PRIBytes xWingLabel
        (K := List Byte) ⟨[0x02], 2, [0x02], demoZMod5Group.publicKey 2⟩
        ⟨[0x02], [0x05]⟩).IsQueryBounded 0 ∧
    (cgDecapsExpandedOracle demoExplicitKEM demoZMod5Group encodeC2PRIBytes xWingLabel
        (K := List Byte) ⟨[0x02], 2, [0x02], demoZMod5Group.publicKey 2⟩
        ⟨[0x02], [0x00]⟩).IsQueryBounded 0 ∧
    (ckDecapsExpandedOracle demoExplicitKEM demoExplicitKEM encodeC2PRIBytes xWingLabel
        (K := List Byte) ⟨[0x02], [0x02], [0x02], [0x02]⟩
        ⟨[0x02], [0x03]⟩).IsQueryBounded 0 ∧
    -- 6. Wrong wire ciphertext length rejects with 0 KDF queries
    (decapsByteOracle 1 1
        (ugDecapsKDFInput demoExplicitKEM demoZMod5Group encodeUniversalBytes xWingLabel)
        ⟨[0x02], 2, [0x02], demoZMod5Group.publicKey 2⟩ [0x02]).IsQueryBounded 0 := by
  refine ⟨ugByteKEM_correct _ _ _ _ _ demoExplicitKEM_correct demoExplicitKEM_wf
      demoZMod5Group_lawful demoZMod5Group_wf,
    ugByteKEM_byteWellFormed _ _ _ _ _ _ demoExplicitKEM_wf demoZMod5Group_lawful
      demoZMod5Group_wf (fun _ => rfl),
    cgByteKEM_correct _ _ _ _ _ demoExplicitKEM_correct demoExplicitKEM_wf
      demoZMod5Group_lawful demoZMod5Group_wf,
    cgByteKEM_byteWellFormed _ _ _ _ _ _ demoExplicitKEM_wf demoZMod5Group_lawful
      demoZMod5Group_wf (fun _ => rfl),
    ckByteKEM_correct _ _ _ _ _ demoExplicitKEM_correct demoExplicitKEM_wf
      demoExplicitKEM_correct demoExplicitKEM_wf,
    ckByteKEM_byteWellFormed _ _ _ _ _ _ demoExplicitKEM_wf demoExplicitKEM_wf (fun _ => rfl),
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ugByteKEM, wrapWireByteKEM, demoSeedDist, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_unifFin, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    refine ⟨[0x00], ⟨1, by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply], rfl⟩, ?_⟩
    simp only [List.length_singleton, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff]
    decide
  · simp only [ugByteKEM, wrapWireByteKEM, demoSeedDist, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_unifFin, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    refine ⟨[0x02], ⟨0, by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply], rfl⟩, ?_⟩
    simp only [List.length_singleton, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff]
    decide
  · have hdec : decodeHybridPublicKeyBytes demoKEMSizes.nEK demoGroupSizes.nElem [0x02, 0x01] =
        some ⟨[0x02], [0x01]⟩ := by decide
    have hBadSeed : [0x00, 0x00] ∈ (ProbComp.eval demoZMod5Group.sampleSeed).support := by
      simp only [demoZMod5Group, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.mem_support_map_iff]
      exact ⟨1, by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply], rfl⟩
    have hBadRand : demoZMod5Group.randomScalar [0x00, 0x00] = none := by decide
    simp only [ugByteKEM, wrapWireByteKEM, hdec, ugComponentKEM, ugEncaps, prepareEncapsG,
      demoExplicitKEM, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_map_iff, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨none, ⟨none, ⟨some ([0x02], [0x02]), rfl, ?_⟩, rfl⟩, rfl⟩
    simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    exact ⟨[0x00, 0x00], hBadSeed,
      by simp only [hBadRand, ProbComp.eval_pure, PMF.mem_support_pure_iff]⟩
  · have hdec : decodeHybridPublicKeyBytes demoKEMSizes.nEK demoGroupSizes.nElem [0x02, 0x01] =
        some ⟨[0x02], [0x01]⟩ := by decide
    have hSeed : [0x01, 0x02] ∈ (ProbComp.eval demoZMod5Group.sampleSeed).support := by
      simp only [demoZMod5Group, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.mem_support_map_iff]
      exact ⟨0, by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply], rfl⟩
    obtain ⟨ssT, hprep⟩ := prepareEncapsG_exists_some (kemPQ := demoExplicitKEM)
      (groupT := demoZMod5Group) demoZMod5Group_lawful (ekPQ := [0x02]) (dkT := 1)
      (by change (1 : ZMod 5) ≠ 0; decide) (ctPQ := [0x02]) (ssPQ := [0x02])
      (by simp only [demoExplicitKEM, ProbComp.eval_pure, PMF.mem_support_pure_iff])
      hSeed (skE := 1) (by decide)
    simp only [ugByteKEM, wrapWireByteKEM, hdec, ugComponentKEM, ugEncaps, ProbComp.eval_map,
      PMF.mem_support_map_iff]
    refine ⟨some (⟨[0x02], demoZMod5Group.publicKey 1⟩, demoFixedKDF
      (encodeUniversalBytes ⟨[0x02], ssT, [0x02], demoZMod5Group.publicKey 1,
        [0x02], [0x01], xWingLabel⟩)),
      ⟨some ⟨[0x02], ssT, [0x02], demoZMod5Group.publicKey 1⟩, hprep, rfl⟩, rfl⟩
  · rw [ugDecapsExpandedOracle_isQueryBounded_zero_iff]
    decide
  · exact (ugDecapsExpandedOracle_reject_of_pq_none _ _ _ _ _ _ rfl).2.1
  · exact (cgDecapsExpandedOracle_reject_of_deserialize_none _ _ _ _ _ _ rfl).2.1
  · exact (cgDecapsExpandedOracle_reject_of_elementToSharedSecret_none _ _ _ _ _ _
      (e := (0 : ZMod 5)) rfl rfl).2.1
  · exact (ckDecapsExpandedOracle_reject_of_trad_none _ _ _ _ _ _ rfl).2.1
  · exact (decapsByteOracle_reject_of_length_ne 1 1 _ _ (by decide)).2.1

end NonVacuity

end Cslib.Crypto.Protocols.KEM.HybridCombiner
