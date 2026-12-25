/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BatchVerify
public import CslibFrontier.Crypto.Computational.DiscreteLog.CanonicalMembership
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.SchnorrSignature
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Word-Level Batch Verification for Schnorr and BLS Signatures

This module realizes executable, uniform strict oracle-PPT word-level batch verification for
Schnorr signatures over any `F : DecodablePrimeOrderGroupFamily` and shared-public-key BLS
signatures over any `P : BiDecodablePairingGroupFamily`, bridging directly to the algebraic and
exact-`PMF` core in `CslibFrontier.Crypto.Protocols.BatchVerify`.

## Main definitions

* `Cslib.Crypto.WordSchnorrBatchEntry`: `(pk, msg, sig)` batch entry encoded via `enc_structure`,
  with random-oracle query point `Cslib.Crypto.WordSchnorrBatchEntry.hashKey`.
* `Cslib.Crypto.WordBLSBatchEntry`: `(msg, sig)` shared-key BLS batch entry encoded via
  `enc_structure`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isValidSchnorrBatchEntry`: polynomial-time canonical
  entry check validating `F.isElem` on `pk` and `R`, canonical `encProd encBits encBits` framing on
  `sig`, and canonical reduced scalar encoding `F.isScalarWord` on `z`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchSchnorrCheck`: deterministic polynomial-time
  batched Schnorr equation checker rejecting non-canonical entries via `isValidSchnorrBatchEntry`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchVerifySchnorrWordSmall`: strict oracle-PPT
  small-exponent (`ℓ`-bit weight) batch Schnorr verifier.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchVerifySchnorrWord`: strict oracle-PPT
  full-scalar (`sampleExp`) batch Schnorr verifier.
* `Cslib.Crypto.BiDecodablePairingGroupFamily.batchBLSCheckShared`: deterministic polynomial-time
  `2`-pairing shared-public-key BLS batch checker enforcing canonical non-identity `G₁` public-key
  membership (`P.isElem₁ (d, pk)` and `pk != P.G₁.encode d 0`) and canonical `G₀` signatures/hashes
  via `P.isElem₀`.
* `Cslib.Crypto.BiDecodablePairingGroupFamily.batchVerifyBLSWordShared`: strict oracle-PPT
  shared-key BLS batch pairing verifier rejecting non-subgroup or identity public keys upfront.

## Main results

* `isValidSchnorrBatchEntry_eq_true_iff`, `computableInPolyTime_isValidSchnorrBatchEntry`:
  canonical characterization and polynomial-time certificate for Schnorr batch entries.
* `computableInPolyTime_batchSchnorrCheck`, `computableInPolyTime_batchBLSCheckShared`:
  polynomial-time certificates via `FoldBounds` and `exists_length_encode_le`.
* `isOraclePPTOn_batchVerifySchnorrWordSmall`, `isOraclePPTOn_batchVerifySchnorrWord`,
  `isOraclePPTOn_batchVerifyBLSWordShared`: uniform strict oracle-PPT certificates.
* `batchSchnorrCheck_eq_false_of_not_isValid`,
  `batchVerifySchnorrWordSmall_eq_pure_false_of_not_isValid`,
  `batchVerifySchnorrWord_eq_pure_false_of_not_isValid`,
  `batchBLSCheckShared_eq_false_of_invalid_pk`,
  `batchVerifyBLSWordShared_eq_pure_false_of_invalid_pk`: unconditional rejection of non-canonical
  Schnorr entries and non-subgroup or identity BLS public keys.
* `batchSchnorrCheck_iff_batchVerifySchnorrSmall`, `batchSchnorrCheck_iff_batchVerifySchnorr`,
  `batchBLSCheckShared_iff_batchVerifyPairingShared`: exact bridges to `Protocols.BatchVerify`.
* `batchSchnorrCheck_of_forall_verify`, `batchBLSCheckShared_of_forall_verify`: completeness for
  canonical batches of individually valid signatures.
* `eval_batchSchnorrCheck_small_le_inv`, `eval_batchSchnorrCheck_small_le_inv_q_add_inv`,
  `eval_batchSchnorrCheck_sampleExp_le_inv_q`, `eval_batchBLSCheckShared_le_inv_q`: exact soundness
  bounds for any fixed invalid batch.

## Scope

This module formalizes an unregistered step building on `CslibFrontier.Crypto.Protocols.BatchVerify`
and the existing native Schnorr and BLS word schemes. Bellare, Garay, and Rabin (EUROCRYPT 1998)
serve as background motivation only; no primary-source theorem, section, or page locators are
claimed, and `references.bib` / `manual/` are untouched. `[BonehShoup2023]` Sections 15.5.1 and
19.2.2 are cited solely as context for the underlying BLS and Schnorr signature schemes.

## References

* M. Bellare, J. A. Garay, and T. Rabin, *Fast Batch Verification for Modular Exponentiation and
  Digital Signatures*, EUROCRYPT 1998.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 15.5.1 and 19.2.2.
-/

public section

namespace Cslib.Crypto

open Probability OracleComp Protocols Protocols.BatchVerify Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Batch entry structures (`enc_structure`) -/

/-- A word-level Schnorr batch entry `(pk, msg, sig)`. -/
structure WordSchnorrBatchEntry where
  /-- Encoded public key word. -/
  pk : List Bool
  /-- Message bit string. -/
  msg : List Bool
  /-- Encoded `(R, z)` signature bit string. -/
  sig : List Bool
  deriving DecidableEq

/-- Framed encoding of `WordSchnorrBatchEntry` via `enc_structure`. -/
enc_structure encWordSchnorrBatchEntry : WordSchnorrBatchEntry where
  pk : encBits, msg : encBits, sig : encBits

/-- Random-oracle query word `encProd encBits encBits (e.msg, R)` extracted from a
`WordSchnorrBatchEntry`. -/
@[expose] def WordSchnorrBatchEntry.hashKey (e : WordSchnorrBatchEntry) : List Bool :=
  encProd encBits encBits (e.msg, ((Decoder.bits.pair Decoder.bits).decode e.sig).1)

/-- A word-level shared-public-key BLS batch entry `(msg, sig)`. -/
structure WordBLSBatchEntry where
  /-- Message bit string. -/
  msg : List Bool
  /-- Encoded `G₀` signature bit string. -/
  sig : List Bool
  deriving DecidableEq

/-- Framed encoding of `WordBLSBatchEntry` via `enc_structure`. -/
enc_structure encWordBLSBatchEntry : WordBLSBatchEntry where
  msg : encBits, sig : encBits

/-! ### Shared list-fold, group-fold, and oracle-PPT helpers -/

private theorem foldl_zSum_mod {α : Type*} (q : ℕ) (f : α → ℕ)
    (l : List α) (init : ℕ) :
    ((l.foldl (fun acc x => (acc + f x) % q) init : ℕ) : ZMod q) =
      (init : ZMod q) + ∑ i : Fin l.length, (f l[i] : ZMod q) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [ZMod.natCast_mod, Fin.sum_univ_succ, add_assoc]

private theorem foldl_encode_add {α : Type*} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (cond : α → Bool) (elem : α → F.Carrier d)
    (step : List Bool → α → List Bool)
    (hstep : ∀ x a, cond a = true →
      step (F.encode d x) a = F.encode d (x + elem a))
    (l : List α) (hcond : ∀ a ∈ l, cond a = true)
    (init : F.Carrier d) :
    l.foldl step (F.encode d init) =
      F.encode d (init + ∑ i : Fin l.length, elem l[i]) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    have hx : cond x = true := hcond x List.mem_cons_self
    have hxs : ∀ a ∈ xs, cond a = true := fun a ha => hcond a (List.mem_cons_of_mem x ha)
    rw [List.foldl_cons, hstep init x hx, ih hxs (init + elem x)]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, add_assoc]
    rfl

private theorem list_all_iff_fin {α : Type*} (p : α → Bool) (l : List α) :
    l.all p = true ↔ ∀ i : Fin l.length, p l[i] = true := by
  rw [List.all_eq_true]
  exact ⟨fun h i => h _ (List.getElem_mem i.isLt),
    fun h a ha => let ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ha; heq ▸ h ⟨i, hi⟩⟩

private theorem iid_sampleExp_prob_le_of_uniform (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (m : ℕ) (pred : (Fin m → ZMod (F.order d)) → Bool) {pBound : ℝ≥0∞}
    (hunif : ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map pred) true ≤ pBound) :
    ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind
      fun a => PMF.pure (pred fun i => (a i : ZMod (F.order d)))) true ≤
      pBound + (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hle := (Game.apply_true_le_of_advantage_le
    (F.advantage_bind_iid_sampleExp_le n d m (fun s => PMF.pure (pred s)))).1
  refine hle.trans (add_le_add ?_ le_rfl)
  simpa [PMF.iid_uniformOfFintype, PMF.map] using hunif

/-- Shared `FoldBounds` polytime certificate for guarded additive folds in any
`PrimeOrderGroupFamily`, maintaining `acc ∈ Set.range (F.encode d)` across every step. -/
private theorem computableInPolyTime_groupFold {Item : Type}
    (F : PrimeOrderGroupFamily) (encItem : Item ↪ List Bool)
    (cond : F.Desc → Item → Bool) (term : F.Desc → Item → List Bool)
    (hcond : ComputableInPolyTime (fun p : F.Desc × Item => cond p.1 p.2)
      (encProd F.encDesc encItem) encBool)
    (hterm : ComputableInPolyTime (fun p : F.Desc × Item => term p.1 p.2)
      (encProd F.encDesc encItem) encBits)
    (hmem : ∀ d item, cond d item = true → term d item ∈ Set.range (F.encode d)) :
    ComputableInPolyTime
      (fun p : F.Desc × List Item =>
        p.2.foldl (fun acc item =>
          if cond p.1 item then F.add (p.1, acc, term p.1 item) else acc)
          (F.encode p.1 0))
      (encProd F.encDesc (encList encItem)) encBits := by
  obtain ⟨c, k, hck⟩ := F.exists_length_encode_le
  let EIn := encProd F.encDesc (encList encItem)
  let EStep := encProd (encProd F.encDesc encBits) encItem
  have hsz : PolyBounded (fun x : F.Desc × List Item => (EIn x).length)
      (fun x => c * ((EIn x).length + 1) ^ k + 1) := by
    growth_poly
  have hstep : ComputableInPolyTime (fun q : (F.Desc × List Bool) × Item =>
      if cond q.1.1 q.2 then F.add (q.1.1, q.1.2, term q.1.1 q.2) else q.1.2)
      EStep encBits := by
    have hdi : ComputableInPolyTime (fun q : (F.Desc × List Bool) × Item => (q.1.1, q.2))
        EStep (encProd F.encDesc encItem) := by realize_ppt
    exact (hcond.comp hdi).ite
      (F.computableInPolyTime_add.comp ((by realize_ppt : ComputableInPolyTime
        (fun q : (F.Desc × List Bool) × Item => q.1.1) EStep F.encDesc).prod
        ((by realize_ppt : ComputableInPolyTime
          (fun q : (F.Desc × List Bool) × Item => q.1.2) EStep encBits).prod
          (hterm.comp hdi))))
      (by realize_ppt)
  refine ComputableInPolyTime.foldlWith_inv (encIn := EIn) (encA := encItem) (encP := F.encDesc)
    (par := Prod.fst) (list := Prod.snd) (init := fun p => F.encode p.1 0)
    (step := fun d acc item => if cond d item then F.add (d, acc, term d item) else acc)
    (.fst _ _) (.snd _ _) (F.computableInPolyTime_encode_zero (.fst _ _)) hstep
    (fun p acc => acc ∈ Set.range (F.encode p.1)) (fun _ => ⟨0, rfl⟩) ?_ hsz ?_
  · intro p acc item _ ⟨x, hx⟩
    split_ifs with hc
    · obtain ⟨y, hy⟩ := hmem p.1 item hc
      rw [← hx, ← hy, F.add_encode]
      exact ⟨_, rfl⟩
    · exact ⟨x, hx⟩
  · intro p acc ⟨x, hx⟩
    rw [← hx, encBits_apply]
    have hdesc : (F.encDesc p.1).length ≤ (EIn p).length := by enc_len [EIn]
    exact (hck p.1 x).trans (Nat.le_trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
      (Nat.add_le_add_right hdesc 1) k)) (Nat.le_succ _))

/-- Shared strict oracle-PPT certificate for query-then-sample-weights-then-check batch verifiers.
-/
private theorem isOraclePPTOn_querySampleCheck {In Entry W : Type}
    (encIn : In ↪ List Bool) (encEntry : Entry ↪ List Bool) (encW : W ↪ List Bool)
    (entries : In → List Entry) (limit : In → ℕ) (key : Entry → List Bool)
    (sampleW : In → ProbComp W) (post : In → List (List Bool) → List W → Bool)
    (hentries : ComputableInPolyTime entries encIn (encList encEntry))
    (hlimit : ComputableInPolyTime limit encIn encUnary)
    (hkey : ComputableInPolyTime key encEntry encBits)
    (hsample : IsPPTOn encIn encW sampleW)
    (hpost : ComputableInPolyTime
      (fun q : (In × List (List Bool)) × List W => post q.1.1 q.1.2 q.2)
      (encProd (encProd encIn (encList encBits)) (encList encW)) encBool) :
    IsOraclePPTOn encIn encBool fun p => do
      let cs ← (entries p).mapM fun e =>
        List.take (limit p) <$> ProbOracleComp.query ((), key e)
      let ws ← ProbOracleComp.sample (OracleComp.replicate (entries p).length (sampleW p))
      return post p cs ws := by
  have hkeys : ComputableInPolyTime (fun p => (entries p).map key) encIn (encList encBits) := by
    realize_ppt
  have hq : IsOraclePPTOn encIn (encList encBits) (fun p =>
      ((entries p).map key).mapM fun x =>
        List.take (limit p) <$> ProbOracleComp.query ((), x)) :=
    IsOraclePPTOn.mapM_query_take () hkeys hlimit
  have hq' : IsOraclePPTOn encIn (encList encBits) (fun p =>
      (entries p).mapM fun e => List.take (limit p) <$> ProbOracleComp.query ((), key e)) :=
    hq.congr fun _ _ _ _ => by simp only [List.mapM_map, Function.comp_def]
  have hs0 : IsPPTOn encIn (encList encW)
      (fun p => OracleComp.replicate (entries p).length (sampleW p)) :=
    IsPPTOn.replicate hsample (by realize_ppt)
  realize_ppt

/-! ### 1. Word-level Schnorr batch verification (`DecodablePrimeOrderGroupFamily`) -/

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- Canonical word-level Schnorr batch entry check: verifies canonical group membership on `e.pk`,
canonical pair framing `encProd encBits encBits rs == e.sig`, canonical group membership on the
decoded commitment `rs.1`, and canonical reduced scalar encoding `F.isScalarWord d rs.2`
(`ofBits rs.2 < F.order d` in canonical `Nat.bits` form). -/
@[expose] def isValidSchnorrBatchEntry (d : F.Desc) (e : WordSchnorrBatchEntry) : Bool :=
  let rs := (Decoder.bits.pair Decoder.bits).decode e.sig
  F.isElem (d, e.pk) && (encProd encBits encBits rs == e.sig) &&
    F.isElem (d, rs.1) && F.isScalarWord d rs.2

/-- `isValidSchnorrBatchEntry d e = true` iff `e.pk` canonically encodes a group element and `e.sig`
is the canonical pair encoding of a canonical commitment and reduced scalar. -/
theorem isValidSchnorrBatchEntry_eq_true_iff (d : F.Desc) (e : WordSchnorrBatchEntry) :
    F.isValidSchnorrBatchEntry d e = true ↔
      (∃ u : F.Carrier d, e.pk = F.encode d u) ∧
      ∃ (R : F.Carrier d) (z : ZMod (F.order d)),
        e.sig = encProd encBits encBits (F.encode d R, F.encScalar d z) := by
  simp only [isValidSchnorrBatchEntry, Bool.and_eq_true, beq_iff_eq, F.isElem_eq_true_iff,
    Set.mem_range, PrimeOrderGroupFamily.isScalarWord_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨u, hu⟩, hframe⟩, ⟨R, hR⟩⟩, ⟨z, hz⟩⟩
    exact ⟨⟨u, hu.symm⟩, R, z,
      hframe.symm.trans (congrArg (encProd encBits encBits) (Prod.ext hR.symm hz))⟩
  · rintro ⟨⟨u, hu⟩, R, z, hsig⟩
    rw [hu, hsig, (Decoder.bits.pair Decoder.bits).decode_enc]
    exact ⟨⟨⟨⟨u, rfl⟩, rfl⟩, ⟨R, rfl⟩⟩, ⟨z, rfl⟩⟩

variable {F} in
/-- `isValidSchnorrBatchEntry` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isValidSchnorrBatchEntry {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {e : α → WordSchnorrBatchEntry}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (he : ComputableInPolyTime e encIn encWordSchnorrBatchEntry) :
    ComputableInPolyTime (fun a => F.isValidSchnorrBatchEntry (d a) (e a)) encIn encBool := by
  have hsig : ComputableInPolyTime (fun a => (e a).sig) encIn encBits := by realize_ppt
  have hdec : ComputableInPolyTime
      (fun a => (Decoder.bits.pair Decoder.bits).decode (e a).sig)
      encIn (encProd encBits encBits) :=
    (Decoder.bits.pair Decoder.bits).computableInPolyTime.comp hsig
  have hreenc : ComputableInPolyTime
      (fun a => encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode (e a).sig))
      encIn encBits := hdec.of_enc_eq fun _ => rfl
  have hframe : ComputableInPolyTime
      (fun a =>
        encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode (e a).sig) == (e a).sig)
      encIn encBool :=
    hreenc.beq hsig
  have hsc : ComputableInPolyTime
      (fun a => F.isScalarWord (d a) ((Decoder.bits.pair Decoder.bits).decode (e a).sig).2)
      encIn encBool :=
    PrimeOrderGroupFamily.computableInPolyTime_isScalarWord hd hdec.snd'
  have hpk : ComputableInPolyTime (fun a => F.isElem (d a, (e a).pk)) encIn encBool := by
    realize_ppt
  have hR : ComputableInPolyTime
      (fun a => F.isElem (d a, ((Decoder.bits.pair Decoder.bits).decode (e a).sig).1))
      encIn encBool :=
    F.computableInPolyTime_isElem_app hd hdec.fst'
  exact (((hpk.bool_and' hframe).bool_and' hR).bool_and' hsc).of_enc_eq fun _ => rfl

/-- Deterministic word-level batch Schnorr check against challenge words `cs` and integer weights
`ws`: verifies length alignment, canonical `isValidSchnorrBatchEntry` membership (canonical `pk`,
canonical pair framing on `sig`, canonical commitment `R`, and canonical reduced scalar `z`), and
the combined Schnorr equation. -/
@[expose] def batchSchnorrCheck (d : F.Desc) (entries : List WordSchnorrBatchEntry)
    (cs : List (List Bool)) (ws : List ℕ) : Bool :=
  let items := (entries.zip cs).zip ws
  let zSum := items.foldl (fun acc ((e, _), w) =>
    (acc + w * ofBits ((Decoder.bits.pair Decoder.bits).decode e.sig).2) % F.order d) 0
  let rhsSum := items.foldl (fun acc ((e, c), w) =>
    let sigR := ((Decoder.bits.pair Decoder.bits).decode e.sig).1
    if F.isElem (d, e.pk) && F.isElem (d, sigR) then
      F.add (d, acc, F.add (d, F.smul (d, w, sigR),
        F.smul (d, (w * ofBits c) % F.order d, e.pk)))
    else acc) (F.encode d 0)
  decide (cs.length = entries.length) && decide (ws.length = entries.length) &&
    entries.all (F.isValidSchnorrBatchEntry d) &&
    (F.smul (d, zSum, F.encode d (F.generator d)) == rhsSum)

/-- Encoding of `(d, (entries, (cs, ws)))` passed to `batchSchnorrCheck` as right-nested framed
pairs (`encProd`): `d` via `F.encDesc`, `entries` via `encList encWordSchnorrBatchEntry`, challenge
words `cs` via `encList encBits`, and integer weights `ws` in binary via `encList encNat`. -/
abbrev encSchnorrCheckInput :
    (F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ) ↪ List Bool :=
  encProd F.encDesc (encProd (encList encWordSchnorrBatchEntry)
    (encProd (encList encBits) (encList encNat)))

/-- `batchSchnorrCheck` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_batchSchnorrCheck :
    ComputableInPolyTime
      (fun p : F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ =>
        F.batchSchnorrCheck p.1 p.2.1 p.2.2.1 p.2.2.2)
      F.encSchnorrCheckInput encBool := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  let encItem := encProd (encProd encWordSchnorrBatchEntry encBits) encNat
  have hzFold : ComputableInPolyTime
      (fun p : F.Desc × List ((WordSchnorrBatchEntry × List Bool) × ℕ) =>
        p.2.foldl (fun acc ((e, _), w) =>
          (acc + w * ofBits ((Decoder.bits.pair Decoder.bits).decode e.sig).2) %
            F.order p.1) 0)
      (encProd F.encDesc (encList encItem)) encNat :=
    ComputableInPolyTime.foldlWith_nat_le (encIn := encProd F.encDesc (encList encItem))
      (encA := encItem) (encP := F.encDesc) (par := Prod.fst) (list := Prod.snd)
      (init := fun _ => 0) (bound := fun p => F.order p.1)
      (step := fun d acc ((e, _), w) =>
        (acc + w * ofBits ((Decoder.bits.pair Decoder.bits).decode e.sig).2) % F.order d)
      (.fst _ _) (.snd _ _) (.const 0) (by realize_ppt) (by realize_ppt)
      (fun _ => Nat.zero_le _) fun p _ _ _ _ => Nat.le_of_lt (Nat.mod_lt _ (F.prime_order p.1).pos)
  have hrhsFold : ComputableInPolyTime
      (fun p : F.Desc × List ((WordSchnorrBatchEntry × List Bool) × ℕ) =>
        p.2.foldl (fun acc ((e, c), w) =>
          if F.isElem (p.1, e.pk) &&
              F.isElem (p.1, ((Decoder.bits.pair Decoder.bits).decode e.sig).1) then
            F.add (p.1, acc, F.add (p.1,
              F.smul (p.1, w, ((Decoder.bits.pair Decoder.bits).decode e.sig).1),
              F.smul (p.1, (w * ofBits c) % F.order p.1, e.pk)))
          else acc) (F.encode p.1 0))
      (encProd F.encDesc (encList encItem)) encBits := by
    refine computableInPolyTime_groupFold F.toPrimeOrderGroupFamily encItem
      (fun d ((e, _), _) => F.isElem (d, e.pk) &&
        F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode e.sig).1))
      (fun d ((e, c), w) => F.add (d,
        F.smul (d, w, ((Decoder.bits.pair Decoder.bits).decode e.sig).1),
        F.smul (d, (w * ofBits c) % F.order d, e.pk)))
      (by realize_ppt) (by realize_ppt) fun d ((e, c), w) hc => ?_
    dsimp only at hc ⊢
    simp only [Bool.and_eq_true] at hc
    obtain ⟨u, _, hu⟩ := F.exists_decode_eq_some_of_isElem hc.1
    obtain ⟨rP, _, hR⟩ := F.exists_decode_eq_some_of_isElem hc.2
    rw [← hu, ← hR, F.smul_encode, F.smul_encode, F.add_encode]
    exact ⟨_, rfl⟩
  have hall : ComputableInPolyTime
      (fun p : F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ =>
        p.2.1.all (F.isValidSchnorrBatchEntry p.1))
      F.encSchnorrCheckInput encBool :=
    ComputableInPolyTime.allWith
      (computableInPolyTime_isValidSchnorrBatchEntry (.fst _ _) (.snd _ _))
      (by realize_ppt) (by realize_ppt)
  have hitems : ComputableInPolyTime
      (fun p : F.Desc × List WordSchnorrBatchEntry × List (List Bool) × List ℕ =>
        (p.1, (p.2.1.zip p.2.2.1).zip p.2.2.2))
      F.encSchnorrCheckInput (encProd F.encDesc (encList encItem)) := by realize_ppt
  have _ := hzFold.comp hitems
  have _ := hrhsFold.comp hitems
  realize_ppt [batchSchnorrCheck]

/-- Small-exponent word-level Schnorr batch verification: rejects any batch containing an entry
failing `isValidSchnorrBatchEntry` upfront with zero oracle queries, otherwise queries the shared
random oracle at `(e.msg, R)` for each entry (`m` challenge bits), samples independent `ℓ`-bit
weights via `BitString.sampleList ℓ`, and invokes `batchSchnorrCheck`. -/
@[expose] noncomputable def batchVerifySchnorrWordSmall (d : F.Desc) (m ℓ : ℕ)
    (entries : List WordSchnorrBatchEntry) : FunctionOracleComp Unit Bool :=
  if entries.all (F.isValidSchnorrBatchEntry d) then do
    let cs ← entries.mapM fun e => List.take m <$> ProbOracleComp.query ((), e.hashKey)
    let wsBits ←
      ProbOracleComp.sample (OracleComp.replicate entries.length (BitString.sampleList ℓ))
    return F.batchSchnorrCheck d entries cs (wsBits.map ofBits)
  else
    pure false

/-- Full-scalar word-level Schnorr batch verification: rejects any batch containing an entry failing
`isValidSchnorrBatchEntry` upfront with zero oracle queries, otherwise queries the shared random
oracle at `(e.msg, R)` for each entry (`m` challenge bits), samples independent `sampleExp n d`
weights, and invokes `batchSchnorrCheck`. -/
@[expose] noncomputable def batchVerifySchnorrWord (n : ℕ) (d : F.Desc) (m : ℕ)
    (entries : List WordSchnorrBatchEntry) : FunctionOracleComp Unit Bool :=
  if entries.all (F.isValidSchnorrBatchEntry d) then do
    let cs ← entries.mapM fun e => List.take m <$> ProbOracleComp.query ((), e.hashKey)
    let ws ← ProbOracleComp.sample (OracleComp.replicate entries.length (F.sampleExp n d))
    return F.batchSchnorrCheck d entries cs ws
  else
    pure false

/-- Any batch containing an entry failing `isValidSchnorrBatchEntry` is rejected by
`batchSchnorrCheck` for all challenges and weights. -/
theorem batchSchnorrCheck_eq_false_of_not_isValid (d : F.Desc)
    (entries : List WordSchnorrBatchEntry) (cs : List (List Bool)) (ws : List ℕ)
    (hbad : ∃ e ∈ entries, F.isValidSchnorrBatchEntry d e = false) :
    F.batchSchnorrCheck d entries cs ws = false := by
  obtain ⟨e, he, hne⟩ := hbad
  have hall : entries.all (F.isValidSchnorrBatchEntry d) = false :=
    List.all_eq_false.mpr ⟨e, he, by simp [hne]⟩
  simp only [batchSchnorrCheck, hall, Bool.and_false, Bool.false_and]

/-- `batchVerifySchnorrWordSmall` immediately returns `pure false` with zero oracle queries whenever
any entry fails `isValidSchnorrBatchEntry`. -/
theorem batchVerifySchnorrWordSmall_eq_pure_false_of_not_isValid (d : F.Desc) (m ℓ : ℕ)
    (entries : List WordSchnorrBatchEntry)
    (hbad : ∃ e ∈ entries, F.isValidSchnorrBatchEntry d e = false) :
    F.batchVerifySchnorrWordSmall d m ℓ entries = pure false := by
  obtain ⟨e, he, hne⟩ := hbad
  have hall : entries.all (F.isValidSchnorrBatchEntry d) = false :=
    List.all_eq_false.mpr ⟨e, he, by simp [hne]⟩
  simp only [batchVerifySchnorrWordSmall, hall, Bool.false_eq_true, ↓reduceIte]

/-- `batchVerifySchnorrWord` immediately returns `pure false` with zero oracle queries whenever any
entry fails `isValidSchnorrBatchEntry`. -/
theorem batchVerifySchnorrWord_eq_pure_false_of_not_isValid (n : ℕ) (d : F.Desc) (m : ℕ)
    (entries : List WordSchnorrBatchEntry)
    (hbad : ∃ e ∈ entries, F.isValidSchnorrBatchEntry d e = false) :
    F.batchVerifySchnorrWord n d m entries = pure false := by
  obtain ⟨e, he, hne⟩ := hbad
  have hall : entries.all (F.isValidSchnorrBatchEntry d) = false :=
    List.all_eq_false.mpr ⟨e, he, by simp [hne]⟩
  simp only [batchVerifySchnorrWord, hall, Bool.false_eq_true, ↓reduceIte]

/-- Encoding of `(d, (m, (ℓ, entries)))` passed to `batchVerifySchnorrWordSmall` as right-nested
framed pairs (`encProd`): `d` via `F.encDesc`, challenge width `m` and weight bit-length `ℓ` in
unary (`encUnary`), and `entries` via `encList encWordSchnorrBatchEntry`. -/
abbrev encSchnorrSmallInput :
    (F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry) ↪ List Bool :=
  encProd F.encDesc (encProd encUnary (encProd encUnary (encList encWordSchnorrBatchEntry)))

/-- Encoding of `(n, (d, (m, entries)))` passed to `batchVerifySchnorrWord` as right-nested
framed pairs (`encProd`): security parameter `n` and challenge width `m` in unary (`encUnary`),
`d` via `F.encDesc`, and `entries` via `encList encWordSchnorrBatchEntry`. -/
abbrev encSchnorrWordInput :
    (ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc (encProd encUnary (encList encWordSchnorrBatchEntry)))

private theorem isOraclePPTOn_batchVerifySchnorr_of_weights {In W : Type}
    (encIn : In ↪ List Bool) (encW : W ↪ List Bool)
    (desc : In → F.Desc) (m : In → ℕ) (entries : In → List WordSchnorrBatchEntry)
    (sampleW : In → ProbComp W) (toWeights : List W → List ℕ)
    (hdesc : ComputableInPolyTime desc encIn F.encDesc)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hentries : ComputableInPolyTime entries encIn (encList encWordSchnorrBatchEntry))
    (hsample : IsPPTOn encIn encW sampleW)
    (hto : ComputableInPolyTime toWeights (encList encW) (encList encNat)) :
    IsOraclePPTOn encIn encBool fun p =>
      if (entries p).all (F.isValidSchnorrBatchEntry (desc p)) then do
        let cs ← (entries p).mapM fun e => List.take (m p) <$> ProbOracleComp.query ((), e.hashKey)
        let ws ← ProbOracleComp.sample (OracleComp.replicate (entries p).length (sampleW p))
        return F.batchSchnorrCheck (desc p) (entries p) cs (toWeights ws)
      else
        pure false := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hcond : ComputableInPolyTime
      (fun p => decide ((entries p).all (F.isValidSchnorrBatchEntry (desc p)) = true))
      encIn encBool :=
    (ComputableInPolyTime.allWith
      (computableInPolyTime_isValidSchnorrBatchEntry (.fst _ _) (.snd _ _))
      hdesc hentries).of_enc_eq fun _ => congrArg encBool (by simp only [Bool.decide_eq_true])
  refine IsOraclePPTOn.ite hcond ?_ (ComputableInPolyTime.const false).isOraclePPTOn
  exact isOraclePPTOn_querySampleCheck encIn encWordSchnorrBatchEntry encW entries m
    WordSchnorrBatchEntry.hashKey sampleW
    (fun p cs ws => F.batchSchnorrCheck (desc p) (entries p) cs (toWeights ws))
    hentries hm (by realize_ppt [WordSchnorrBatchEntry.hashKey]) hsample (by realize_ppt)

/-- `batchVerifySchnorrWordSmall` is uniformly strict oracle-PPT in `(d, unary m, unary ℓ,
entries)`. -/
theorem isOraclePPTOn_batchVerifySchnorrWordSmall :
    IsOraclePPTOn F.encSchnorrSmallInput encBool
      (fun p : F.Desc × ℕ × ℕ × List WordSchnorrBatchEntry =>
        F.batchVerifySchnorrWordSmall p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  F.isOraclePPTOn_batchVerifySchnorr_of_weights F.encSchnorrSmallInput encBits
    (fun p => p.1) (fun p => p.2.1) (fun p => p.2.2.2) (fun p => BitString.sampleList p.2.2.1)
    (List.map ofBits) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (ComputableInPolyTime.sampleList (by realize_ppt)) (by realize_ppt)

/-- `batchVerifySchnorrWord` is uniformly strict oracle-PPT in `(unary n, d, unary m, entries)`.
-/
theorem isOraclePPTOn_batchVerifySchnorrWord :
    IsOraclePPTOn F.encSchnorrWordInput encBool
      (fun p : ℕ × F.Desc × ℕ × List WordSchnorrBatchEntry =>
        F.batchVerifySchnorrWord p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  F.isOraclePPTOn_batchVerifySchnorr_of_weights F.encSchnorrWordInput encNat
    (fun p => p.2.1) (fun p => p.2.2.1) (fun p => p.2.2.2) (fun p => F.sampleExp p.1 p.2.1)
    id (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (F.toPrimeOrderGroupFamily.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt))
    (by realize_ppt)

/-- Algebraic `SchnorrEntry` extracted from a canonical batch entry `e`, challenge word `c`, and
group elements `(u, R)`. -/
@[expose] def decodeSchnorrEntry (d : F.Desc) (u R : F.Carrier d) (c z : List Bool) :
    SchnorrEntry (F.order d) (F.Carrier d) where
  pk := u
  R := R
  c := (ofBits c : ZMod (F.order d))
  z := (ofBits z : ZMod (F.order d))

/-- On canonical `entries` (all satisfying `F.isElem`), `decodeSchnorrEntry` satisfies `valid g` iff
`F.schnorrSigVerifyBits` accepts. -/
private theorem decodeSchnorrEntry_valid_iff (d : F.Desc) (u R : F.Carrier d)
    (msg c z : List Bool) :
    (F.decodeSchnorrEntry d u R c z).valid (F.generator d) ↔
      F.schnorrSigVerifyBits (d, F.encode d u, msg, (F.encode d R, z), c) = true := by
  rw [SchnorrEntry.valid, PrimeOrderGroupFamily.schnorrSigVerifyBits,
    PrimeOrderGroupFamily.encodeSchnorrVerify_eq_true_iff, (F.encode_injective d).eq_iff]
  simp only [decodeSchnorrEntry]
  exact ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩

/-- **Bridge to `Protocols.BatchVerify.batchVerifySchnorr`**: on canonical entries satisfying
`isValidSchnorrBatchEntry` with matching lengths, `batchSchnorrCheck` agrees iff
`batchVerifySchnorr` holds on the decoded entries. -/
theorem batchSchnorrCheck_iff_batchVerifySchnorr (d : F.Desc)
    (entries : List WordSchnorrBatchEntry) (cs : List (List Bool)) (ws : List ℕ)
    (hcs : cs.length = entries.length) (hws : ws.length = entries.length)
    (uFn : Fin entries.length → F.Carrier d)
    (RFn : Fin entries.length → F.Carrier d)
    (hu : ∀ i : Fin entries.length, F.encode d (uFn i) = entries[i].pk)
    (hR : ∀ i : Fin entries.length,
      F.encode d (RFn i) = ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1)
    (hvalid : ∀ i : Fin entries.length, F.isValidSchnorrBatchEntry d entries[i] = true) :
    F.batchSchnorrCheck d entries cs ws = true ↔
      batchVerifySchnorr (F.generator d) (fun i => (ws[i.cast hws.symm] : ZMod (F.order d)))
        (fun i => F.decodeSchnorrEntry d (uFn i) (RFn i) cs[i.cast hcs.symm]
          ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2) := by
  let items := (entries.zip cs).zip ws
  have hlen : items.length = entries.length := by simp [items, hcs, hws]
  have hElem : ∀ i : Fin entries.length,
      (F.isElem (d, entries[i].pk) &&
        F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1)) = true :=
    fun i => by simp only [← hu i, ← hR i, F.isElem_encode, Bool.and_self]
  have hcond : ∀ item ∈ items,
      (F.isElem (d, item.1.1.pk) &&
        F.isElem (d, ((Decoder.bits.pair Decoder.bits).decode item.1.1.sig).1)) = true := by
    rintro item hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    simpa [items, List.getElem_zip] using hElem ⟨i, hlen ▸ hi⟩
  have hz : ((items.foldl (fun acc ((e, _), w) =>
      (acc + w * ofBits ((Decoder.bits.pair Decoder.bits).decode e.sig).2) %
        F.order d) 0 : ℕ) : ZMod (F.order d)) =
      ∑ i : Fin entries.length, (ws[i.cast hws.symm] : ZMod (F.order d)) *
        (ofBits ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2 :
          ZMod (F.order d)) := by
    rw [foldl_zSum_mod, Nat.cast_zero, zero_add]
    exact Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i => by
      simp [items, List.getElem_zip]
  let elemFn : ((WordSchnorrBatchEntry × List Bool) × ℕ) → F.Carrier d := fun ((e, c), w) =>
    (w : ZMod (F.order d)) • (F.decode d ((Decoder.bits.pair Decoder.bits).decode e.sig).1).getD 0 +
      ((w * ofBits c : ℕ) : ZMod (F.order d)) • (F.decode d e.pk).getD 0
  have hrhs : items.foldl (fun acc ((e, c), w) =>
        let sigR := ((Decoder.bits.pair Decoder.bits).decode e.sig).1
        if F.isElem (d, e.pk) && F.isElem (d, sigR) then
          F.add (d, acc, F.add (d, F.smul (d, w, sigR),
            F.smul (d, (w * ofBits c) % F.order d, e.pk)))
        else acc) (F.encode d 0) =
      F.encode d ((∑ i : Fin entries.length, (ws[i.cast hws.symm] : ZMod (F.order d)) • RFn i) +
        ∑ i : Fin entries.length, ((ws[i.cast hws.symm] : ZMod (F.order d)) *
          (ofBits cs[i.cast hcs.symm] : ZMod (F.order d))) • uFn i) := by
    rw [foldl_encode_add F.toPrimeOrderGroupFamily d _ elemFn _
      (fun x ⟨⟨e, c⟩, s⟩ hc => by
        obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hc
        obtain ⟨u, hdu, huenc⟩ := F.exists_decode_eq_some_of_isElem h1
        obtain ⟨rP, hdr, hRenc⟩ := F.exists_decode_eq_some_of_isElem h2
        simp only [h1, h2, Bool.and_self, ↓reduceIte]
        rw [← huenc, ← hRenc, F.smul_encode, F.smul_encode, F.add_encode, F.add_encode]
        simp [elemFn, hdu, hdr, ZMod.natCast_mod])
      items hcond 0, zero_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i => ?_
    have hi : i.val < entries.length := hlen ▸ i.isLt
    have hui : F.encode d (uFn ⟨i.val, hi⟩) = (entries[i.val]'hi).pk := hu ⟨i.val, hi⟩
    have hRi : F.encode d (RFn ⟨i.val, hi⟩) =
        ((Decoder.bits.pair Decoder.bits).decode (entries[i.val]'hi).sig).1 := hR ⟨i.val, hi⟩
    simp only [items, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast, Fin.getElem_fin,
      List.getElem_zip, elemFn, ← hui, ← hRi, F.decode_encode, Nat.cast_mul]
    rfl
  simp only [batchSchnorrCheck, hcs, decide_true, hws,
    (list_all_iff_fin (F.isValidSchnorrBatchEntry d) entries).mpr hvalid,
    Bool.true_and, batchVerifySchnorr, decodeSchnorrEntry]
  change (F.smul (d, _, F.encode d (F.generator d)) == _) = true ↔ _
  rw [F.smul_encode, hz, hrhs]
  exact beq_iff_eq.trans (F.encode_injective d).eq_iff

/-- **Bridge to `Protocols.BatchVerify.batchVerifySchnorrSmall`**: on canonical entries satisfying
`isValidSchnorrBatchEntry` with small exponents `s : Fin entries.length → Fin L`,
`batchSchnorrCheck` agrees iff `batchVerifySchnorrSmall` holds on the decoded entries. -/
theorem batchSchnorrCheck_iff_batchVerifySchnorrSmall (d : F.Desc) {L : ℕ}
    (entries : List WordSchnorrBatchEntry) (cs : List (List Bool)) (s : Fin entries.length → Fin L)
    (hcs : cs.length = entries.length)
    (uFn : Fin entries.length → F.Carrier d)
    (RFn : Fin entries.length → F.Carrier d)
    (hu : ∀ i : Fin entries.length, F.encode d (uFn i) = entries[i].pk)
    (hR : ∀ i : Fin entries.length,
      F.encode d (RFn i) = ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1)
    (hvalid : ∀ i : Fin entries.length, F.isValidSchnorrBatchEntry d entries[i] = true) :
    F.batchSchnorrCheck d entries cs (List.ofFn fun i => (s i).val) = true ↔
      batchVerifySchnorrSmall (F.generator d) s
        (fun i => F.decodeSchnorrEntry d (uFn i) (RFn i) cs[i.cast hcs.symm]
          ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2) := by
  have hws : (List.ofFn fun i => (s i).val).length = entries.length := by simp
  rw [F.batchSchnorrCheck_iff_batchVerifySchnorr d entries cs _ hcs hws uFn RFn hu hR hvalid]
  simp only [batchVerifySchnorr, batchVerifySchnorrSmall, Fin.getElem_fin, List.getElem_ofFn,
    Fin.val_cast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod (F.order d))]

/-- Every canonical list of `WordSchnorrBatchEntry` passing `isValidSchnorrBatchEntry` passes
`batchSchnorrCheck` when all entries individually verify against `cs`. -/
theorem batchSchnorrCheck_of_forall_verify (d : F.Desc) (entries : List WordSchnorrBatchEntry)
    (cs : List (List Bool)) (ws : List ℕ) (hcs : cs.length = entries.length)
    (hws : ws.length = entries.length)
    (hcanon : ∀ i : Fin entries.length,
      F.isValidSchnorrBatchEntry d entries[i] = true ∧
      F.schnorrSigVerifyBits (d, entries[i].pk, entries[i].msg,
        (Decoder.bits.pair Decoder.bits).decode entries[i].sig, cs[i.cast hcs.symm]) = true) :
    F.batchSchnorrCheck d entries cs ws = true := by
  have hpk : ∀ i : Fin entries.length, ∃ u, F.encode d u = entries[i].pk := fun i =>
    let ⟨⟨u, hu⟩, _⟩ := (F.isValidSchnorrBatchEntry_eq_true_iff d entries[i]).mp (hcanon i).1
    ⟨u, hu.symm⟩
  choose uFn hu using hpk
  have hR : ∀ i : Fin entries.length, ∃ R,
      F.encode d R = ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1 := fun i => by
    obtain ⟨_, R, z, hsig⟩ := (F.isValidSchnorrBatchEntry_eq_true_iff d entries[i]).mp (hcanon i).1
    exact ⟨R, by rw [hsig, (Decoder.bits.pair Decoder.bits).decode_enc]⟩
  choose RFn hR using hR
  rw [F.batchSchnorrCheck_iff_batchVerifySchnorr d entries cs ws hcs hws uFn RFn hu hR
    (fun i => (hcanon i).1)]
  refine batchVerifySchnorr_of_forall_valid (F.generator d) (fun i => ?_) _
  rw [F.decodeSchnorrEntry_valid_iff d (uFn i) (RFn i) entries[i].msg _ _]
  rw [hu i, hR i]
  exact (hcanon i).2

private theorem eval_batchSchnorrCheck_le_of_sound {α : Type} (d : F.Desc)
    (entries : List WordSchnorrBatchEntry) (cs : List (List Bool))
    (hcs : cs.length = entries.length)
    (sample : ProbComp α) (toWeights : α → List ℕ) {bound : ℝ≥0∞}
    (hbad : ∃ i : Fin entries.length,
      F.isValidSchnorrBatchEntry d entries[i] = false ∨
      F.schnorrSigVerifyBits (d, entries[i].pk, entries[i].msg,
        (Decoder.bits.pair Decoder.bits).decode entries[i].sig, cs[i.cast hcs.symm]) = false)
    (hcanBound : ∀ (uFn RFn : Fin entries.length → F.Carrier d),
      (∀ i, F.encode d (uFn i) = entries[i].pk) →
      (∀ i, F.encode d (RFn i) = ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1) →
      (∀ i : Fin entries.length, F.isValidSchnorrBatchEntry d entries[i] = true) →
      (∃ i : Fin entries.length,
        ¬ (F.decodeSchnorrEntry d (uFn i) (RFn i) cs[i.cast hcs.symm]
          ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2).valid (F.generator d)) →
      ((ProbComp.eval sample).map fun w => F.batchSchnorrCheck d entries cs (toWeights w)) true ≤
        bound) :
    ((ProbComp.eval sample).map fun w => F.batchSchnorrCheck d entries cs (toWeights w)) true ≤
      bound := by
  by_cases hcan : ∀ i : Fin entries.length, F.isValidSchnorrBatchEntry d entries[i] = true
  · have hpk : ∀ i : Fin entries.length, ∃ u, F.encode d u = entries[i].pk := fun i =>
      let ⟨⟨u, hu⟩, _⟩ := (F.isValidSchnorrBatchEntry_eq_true_iff d entries[i]).mp (hcan i)
      ⟨u, hu.symm⟩
    have hR : ∀ i : Fin entries.length, ∃ R,
        F.encode d R = ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1 := fun i => by
      obtain ⟨_, R, z, hsig⟩ := (F.isValidSchnorrBatchEntry_eq_true_iff d entries[i]).mp (hcan i)
      exact ⟨R, by rw [hsig, (Decoder.bits.pair Decoder.bits).decode_enc]⟩
    choose uFn hu using hpk
    choose RFn hR using hR
    obtain ⟨i, hi⟩ := hbad
    refine hcanBound uFn RFn hu hR hcan ⟨i, ?_⟩
    rcases hi with h1 | h2
    · exact absurd (hcan i) (by simp [Fin.getElem_fin] at h1; simp [h1])
    · rw [F.decodeSchnorrEntry_valid_iff, hu i, hR i]
      simpa [Prod.mk.eta] using Bool.eq_false_iff.mp h2
  · obtain ⟨i, hi⟩ := not_forall.mp hcan
    have hfalse : ∀ w, F.batchSchnorrCheck d entries cs (toWeights w) = false := fun w =>
      F.batchSchnorrCheck_eq_false_of_not_isValid d entries cs (toWeights w)
        ⟨entries[i], List.getElem_mem i.isLt, Bool.eq_false_iff.mpr hi⟩
    rw [PMF.map_apply]
    simp [hfalse]

private theorem eval_batchSchnorrCheck_small_eq_uniform (d : F.Desc) (ℓ : ℕ)
    (entries : List WordSchnorrBatchEntry) (cs : List (List Bool))
    (hcs : cs.length = entries.length)
    (uFn RFn : Fin entries.length → F.Carrier d)
    (hu : ∀ i : Fin entries.length, F.encode d (uFn i) = entries[i].pk)
    (hR : ∀ i : Fin entries.length,
      F.encode d (RFn i) = ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).1)
    (hvalid : ∀ i : Fin entries.length, F.isValidSchnorrBatchEntry d entries[i] = true) :
    have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ two_ne_zero⟩
    ((ProbComp.eval (OracleComp.replicate entries.length (BitString.sampleList ℓ))).map
      fun wsBits => F.batchSchnorrCheck d entries cs (wsBits.map ofBits)) =
      (PMF.uniformOfFintype (Fin entries.length → Fin (2 ^ ℓ))).map fun s =>
        decide (batchVerifySchnorrSmall (F.generator d) s
          (fun i => F.decodeSchnorrEntry d (uFn i) (RFn i) cs[i.cast hcs.symm]
            ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2)) := by
  have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ two_ne_zero⟩
  dsimp only
  let equivW : (Fin entries.length → BitString ℓ) ≃ (Fin entries.length → Fin (2 ^ ℓ)) :=
    Equiv.piCongrRight fun _ => BitString.equivFin ℓ
  rw [ProbComp.eval_replicate_sampleList, PMF.map_comp]
  relabel_uniform equivW with w
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  have hmap : (List.map List.ofFn (List.ofFn w)).map ofBits =
      List.ofFn fun i => (equivW w i).val :=
    List.ext_getElem (by simp) fun j _ _ => by simp [equivW, ofBits_ofFn]
  simpa only [Function.comp_apply, hmap] using
    F.batchSchnorrCheck_iff_batchVerifySchnorrSmall d entries cs (equivW w) hcs uFn RFn hu hR hvalid

/-- Conditioned soundness for `batchVerifySchnorrWordSmall` given any already-resolved challenge
list `cs : List (List Bool)` of length `entries.length`: if either some entry fails
`isValidSchnorrBatchEntry` or fails `schnorrSigVerifyBits` against `cs`, then sampling `ℓ`-bit
weights in `batchSchnorrCheck` passes with probability at most `(2 ^ ℓ : ℝ≥0∞)⁻¹` when
`2 ^ ℓ ≤ F.order d`. -/
theorem eval_batchSchnorrCheck_small_le_inv (d : F.Desc) {ℓ : ℕ}
    (hL : 2 ^ ℓ ≤ F.order d)
    (entries : List WordSchnorrBatchEntry) (cs : List (List Bool))
    (hcs : cs.length = entries.length)
    (hbad : ∃ i : Fin entries.length,
      F.isValidSchnorrBatchEntry d entries[i] = false ∨
      F.schnorrSigVerifyBits (d, entries[i].pk, entries[i].msg,
        (Decoder.bits.pair Decoder.bits).decode entries[i].sig, cs[i.cast hcs.symm]) = false) :
    ((ProbComp.eval (OracleComp.replicate entries.length (BitString.sampleList ℓ))).map
      fun wsBits => F.batchSchnorrCheck d entries cs (wsBits.map ofBits)) true ≤
      (2 ^ ℓ : ℝ≥0∞)⁻¹ := by
  refine F.eval_batchSchnorrCheck_le_of_sound d entries cs hcs _ _ hbad
    fun uFn RFn hu hR hvalid hinv => ?_
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ two_ne_zero⟩
  rw [F.eval_batchSchnorrCheck_small_eq_uniform d ℓ entries cs hcs uFn RFn hu hR hvalid]
  exact (eval_batchVerifySchnorrSmall_le_inv hL (F.generator d) hinv).trans_eq
    (by push_cast; rfl)

/-- Unconditional soundness for `batchVerifySchnorrWordSmall` for any weight bit-length `ℓ`
(without requiring `2 ^ ℓ ≤ F.order d`): if any entry fails `isValidSchnorrBatchEntry` or
`schnorrSigVerifyBits`, sampling `ℓ`-bit weights passes with probability at most
`(F.order d : ℝ≥0∞)⁻¹ + (2 ^ ℓ : ℝ≥0∞)⁻¹`. -/
theorem eval_batchSchnorrCheck_small_le_inv_q_add_inv (d : F.Desc) (ℓ : ℕ)
    (entries : List WordSchnorrBatchEntry) (cs : List (List Bool))
    (hcs : cs.length = entries.length)
    (hbad : ∃ i : Fin entries.length,
      F.isValidSchnorrBatchEntry d entries[i] = false ∨
      F.schnorrSigVerifyBits (d, entries[i].pk, entries[i].msg,
        (Decoder.bits.pair Decoder.bits).decode entries[i].sig, cs[i.cast hcs.symm]) = false) :
    ((ProbComp.eval (OracleComp.replicate entries.length (BitString.sampleList ℓ))).map
      fun wsBits => F.batchSchnorrCheck d entries cs (wsBits.map ofBits)) true ≤
      (F.order d : ℝ≥0∞)⁻¹ + (2 ^ ℓ : ℝ≥0∞)⁻¹ := by
  refine F.eval_batchSchnorrCheck_le_of_sound d entries cs hcs _ _ hbad
    fun uFn RFn hu hR hvalid hinv => ?_
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (2 ^ ℓ) := ⟨pow_ne_zero ℓ two_ne_zero⟩
  rw [F.eval_batchSchnorrCheck_small_eq_uniform d ℓ entries cs hcs uFn RFn hu hR hvalid]
  exact (eval_batchVerifySchnorrSmall_le_inv_q_add_inv (F.generator d) hinv).trans_eq
    (by push_cast; rfl)

/-- Conditioned soundness for `batchVerifySchnorrWord` given any already-resolved challenge list
`cs : List (List Bool)` of length `entries.length`: if any entry fails `isValidSchnorrBatchEntry`
or `schnorrSigVerifyBits`, sampling `sampleExp n d` weights passes with probability at most
`(F.order d : ℝ≥0∞)⁻¹ + entries.length / 2 ^ n`. -/
theorem eval_batchSchnorrCheck_sampleExp_le_inv_q (n : ℕ) (d : F.Desc)
    (entries : List WordSchnorrBatchEntry) (cs : List (List Bool))
    (hcs : cs.length = entries.length)
    (hbad : ∃ i : Fin entries.length,
      F.isValidSchnorrBatchEntry d entries[i] = false ∨
      F.schnorrSigVerifyBits (d, entries[i].pk, entries[i].msg,
        (Decoder.bits.pair Decoder.bits).decode entries[i].sig, cs[i.cast hcs.symm]) = false) :
    ((ProbComp.eval (OracleComp.replicate entries.length (F.sampleExp n d))).map
      fun ws => F.batchSchnorrCheck d entries cs ws) true ≤
      (F.order d : ℝ≥0∞)⁻¹ + (((entries.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  refine F.eval_batchSchnorrCheck_le_of_sound d entries cs hcs _ id hbad
    fun uFn RFn hu hR hvalid hinv => ?_
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let pred : (Fin entries.length → ZMod (F.order d)) → Bool := fun s =>
    decide (batchVerifySchnorr (F.generator d) s
      (fun i => F.decodeSchnorrEntry d (uFn i) (RFn i) cs[i.cast hcs.symm]
        ((Decoder.bits.pair Decoder.bits).decode entries[i].sig).2))
  have hreal : (ProbComp.eval (OracleComp.replicate entries.length (F.sampleExp n d))).map
      (fun ws => F.batchSchnorrCheck d entries cs ws) =
      (PMF.iid (ProbComp.eval (F.sampleExp n d)) entries.length).bind fun a =>
        PMF.pure (pred fun i => (a i : ZMod (F.order d))) := by
    rw [ProbComp.eval_replicate_iid, PMF.map_comp, ← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun a _ => congrArg PMF.pure ?_
    change F.batchSchnorrCheck d entries cs (List.ofFn a) = pred fun i => (a i : ZMod (F.order d))
    rw [Bool.eq_iff_iff, F.batchSchnorrCheck_iff_batchVerifySchnorr d entries cs (List.ofFn a) hcs
      (by simp) uFn RFn hu hR hvalid]
    simp [pred]
  dsimp only [id]
  rw [hreal]
  exact iid_sampleExp_prob_le_of_uniform F.toPrimeOrderGroupFamily n d entries.length pred
    (eval_batchVerifySchnorr_le_inv_q (F.generator d) hinv)

end DecodablePrimeOrderGroupFamily

/-! ### 2. Word-level shared-PK BLS batch pairing verification (`BiDecodablePairingGroupFamily`) -/

namespace BiDecodablePairingGroupFamily

variable (P : BiDecodablePairingGroupFamily)

/-- Deterministic shared-public-key BLS batch pairing check (`2` pairings total): verifies
canonical non-identity `G₁` public-key membership (`P.isElem₁ (d, pk)` and
`pk != P.G₁.encode d 0`), length alignment, canonical `G₀` membership on every signature and hash
digest, and `e(∑ s_i • σ_i, g₁) = e(∑ s_i • H(m_i), pk)`. -/
@[expose] def batchBLSCheckShared (d : P.G₀.Desc) (pk : List Bool)
    (entries : List WordBLSBatchEntry) (hs : List (List Bool)) (ws : List ℕ) : Bool :=
  if P.isElem₁ (d, pk) && (pk != P.G₁.encode d 0) then
    let aggSig := (entries.zip ws).foldl (fun acc item =>
      if P.isElem₀ (d, item.1.sig) then P.G₀.add (d, acc, P.G₀.smul (d, item.2, item.1.sig))
      else acc) (P.G₀.encode d 0)
    let aggHash := (hs.zip ws).foldl (fun acc item =>
      if P.isElem₀ (d, item.1) then P.G₀.add (d, acc, P.G₀.smul (d, item.2, item.1))
      else acc) (P.G₀.encode d 0)
    decide (hs.length = entries.length) && decide (ws.length = entries.length) &&
      entries.all (fun e => P.isElem₀ (d, e.sig)) &&
      hs.all (fun h => P.isElem₀ (d, h)) &&
      (P.pairEncoded (d, aggSig, P.G₁.encode d (P.G₁.generator d)) ==
        P.pairEncoded (d, aggHash, pk))
  else false

/-- Encoding of `(d, (pk, (entries, (hs, ws))))` passed to `batchBLSCheckShared` as right-nested
framed pairs (`encProd`): `d` via `P.G₀.encDesc`, `pk` via `encBits`, `entries` via
`encList encWordBLSBatchEntry`, hash digests `hs` via `encList encBits`, and integer weights `ws`
in binary via `encList encNat`. -/
abbrev encBLSCheckInput :
    (P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ) ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd (encList encWordBLSBatchEntry)
    (encProd (encList encBits) (encList encNat))))

private theorem computableInPolyTime_isValidBLSPk {α : Type} {encIn : α ↪ List Bool}
    {d : α → P.G₀.Desc} {pk : α → List Bool}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits) :
    ComputableInPolyTime (fun a => P.isElem₁ (d a, pk a) && (pk a != P.G₁.encode (d a) 0))
      encIn encBool := by
  have hzero : ComputableInPolyTime (fun a => P.G₁.encode (d a) 0) encIn encBits :=
    P.G₁.toFamily.computableInPolyTime_encode_zero hd
  have _ : ComputableInPolyTime (fun a => pk a != P.G₁.encode (d a) 0) encIn encBool :=
    hpk.bne hzero
  realize_ppt

private theorem computableInPolyTime_batchBLSAgg {Item : Type} (encItem : Item ↪ List Bool)
    (proj : Item → List Bool)
    (hproj : ComputableInPolyTime proj encItem encBits) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List (Item × ℕ) =>
        p.2.foldl (fun acc item =>
          if P.isElem₀ (p.1, proj item.1) then
            P.G₀.add (p.1, acc, P.G₀.smul (p.1, item.2, proj item.1))
          else acc) (P.G₀.encode p.1 0))
      (encProd P.G₀.encDesc (encList (encProd encItem encNat))) encBits := by
  refine computableInPolyTime_groupFold P.G₀ (encProd encItem encNat)
    (fun d item => P.isElem₀ (d, proj item.1))
    (fun d item => P.G₀.smul (d, item.2, proj item.1))
    (P.computableInPolyTime_isElem₀_app (by realize_ppt)
      (hproj.comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))))
    (P.G₀.computableInPolyTime_smul.comp
      ((by realize_ppt : ComputableInPolyTime (fun q : P.G₀.Desc × (Item × ℕ) => q.1)
          (encProd P.G₀.encDesc (encProd encItem encNat)) P.G₀.encDesc).prod
        ((by realize_ppt : ComputableInPolyTime (fun q : P.G₀.Desc × (Item × ℕ) => q.2.2)
            (encProd P.G₀.encDesc (encProd encItem encNat)) encNat).prod
          (hproj.comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))))))
    fun d item hc => ?_
  obtain ⟨(y : P.G₀.Carrier d), _, hy⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem hc
  change P.G₀.encode d y = proj item.1 at hy
  rw [← hy, P.G₀.smul_encode]
  exact ⟨_, rfl⟩

/-- `batchBLSCheckShared` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_batchBLSCheckShared :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        P.batchBLSCheckShared p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      P.encBLSCheckInput encBool := by
  have hpkOk := P.computableInPolyTime_isValidBLSPk (encIn := P.encBLSCheckInput)
    (d := fun p => p.1) (pk := fun p => p.2.1) (by realize_ppt) (by realize_ppt)
  have hallE : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        p.2.2.1.all (fun e => P.isElem₀ (p.1, e.sig))) P.encBLSCheckInput encBool :=
    ComputableInPolyTime.allWith
      (P.computableInPolyTime_isElem₀_app (.fst _ _)
        (by realize_ppt : ComputableInPolyTime (fun q : P.G₀.Desc × WordBLSBatchEntry => q.2.sig)
          (encProd P.G₀.encDesc encWordBLSBatchEntry) encBits))
      (by realize_ppt) (by realize_ppt)
  have hallH : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        p.2.2.2.1.all (fun h => P.isElem₀ (p.1, h))) P.encBLSCheckInput encBool :=
    ComputableInPolyTime.allWith (encP := P.G₀.encDesc) (encA := encBits)
      (P.computableInPolyTime_isElem₀_app (.fst _ _) (.snd _ _))
      (by realize_ppt) (by realize_ppt)
  have _ := (P.computableInPolyTime_batchBLSAgg encWordBLSBatchEntry WordBLSBatchEntry.sig
    (by realize_ppt)).comp (by realize_ppt : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        (p.1, p.2.2.1.zip p.2.2.2.2)) P.encBLSCheckInput
      (encProd P.G₀.encDesc (encList (encProd encWordBLSBatchEntry encNat))))
  have _ := (P.computableInPolyTime_batchBLSAgg encBits id (by realize_ppt)).comp
    (by realize_ppt : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        (p.1, p.2.2.2.1.zip p.2.2.2.2)) P.encBLSCheckInput
      (encProd P.G₀.encDesc (encList (encProd encBits encNat))))
  have hbody : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List WordBLSBatchEntry × List (List Bool) × List ℕ =>
        let aggSig := (p.2.2.1.zip p.2.2.2.2).foldl (fun acc item =>
          if P.isElem₀ (p.1, item.1.sig) then
            P.G₀.add (p.1, acc, P.G₀.smul (p.1, item.2, item.1.sig))
          else acc) (P.G₀.encode p.1 0)
        let aggHash := (p.2.2.2.1.zip p.2.2.2.2).foldl (fun acc item =>
          if P.isElem₀ (p.1, item.1) then P.G₀.add (p.1, acc, P.G₀.smul (p.1, item.2, item.1))
          else acc) (P.G₀.encode p.1 0)
        decide (p.2.2.2.1.length = p.2.2.1.length) && decide (p.2.2.2.2.length = p.2.2.1.length) &&
          p.2.2.1.all (fun e => P.isElem₀ (p.1, e.sig)) &&
          p.2.2.2.1.all (fun h => P.isElem₀ (p.1, h)) &&
          (P.pairEncoded (p.1, aggSig, P.G₁.encode p.1 (P.G₁.generator p.1)) ==
            P.pairEncoded (p.1, aggHash, p.2.1)))
      P.encBLSCheckInput encBool := by realize_ppt
  exact (hpkOk.ite hbody (.const false)).of_enc_eq fun _ => rfl

/-- Word-level shared-public-key BLS batch pairing verification: rejects non-subgroup or identity
public keys (`!P.isElem₁ (d, pk)` or `pk == P.G₁.encode d 0`) upfront with zero oracle queries,
otherwise queries the shared random oracle at `e.msg` for each entry (`limit` digest bits), samples
independent `P.G₀.sampleExp n d` weights, and executes the `2`-pairing `batchBLSCheckShared`
test. -/
@[expose] noncomputable def batchVerifyBLSWordShared (n : ℕ) (d : P.G₀.Desc) (limit : ℕ)
    (pk : List Bool) (entries : List WordBLSBatchEntry) : FunctionOracleComp Unit Bool :=
  if P.isElem₁ (d, pk) && (pk != P.G₁.encode d 0) then do
    let hs ← entries.mapM fun e => List.take limit <$> ProbOracleComp.query ((), e.msg)
    let ws ← ProbOracleComp.sample (OracleComp.replicate entries.length (P.G₀.sampleExp n d))
    return P.batchBLSCheckShared d pk entries hs ws
  else
    pure false

/-- `batchBLSCheckShared` rejects any non-subgroup or identity `G₁` public key for all batches,
digests, and weights. -/
theorem batchBLSCheckShared_eq_false_of_invalid_pk (d : P.G₀.Desc) {pk : List Bool}
    (hbad : P.isElem₁ (d, pk) = false ∨ pk = P.G₁.encode d 0)
    (entries : List WordBLSBatchEntry) (hs : List (List Bool)) (ws : List ℕ) :
    P.batchBLSCheckShared d pk entries hs ws = false := by
  have hcond : (P.isElem₁ (d, pk) && (pk != P.G₁.encode d 0)) = false := by
    rcases hbad with h1 | rfl
    · simp [h1]
    · simp
  simp only [batchBLSCheckShared, hcond, Bool.false_eq_true, ↓reduceIte]

/-- `batchVerifyBLSWordShared` immediately returns `pure false` with zero oracle queries for any
non-subgroup or identity `G₁` public key. -/
theorem batchVerifyBLSWordShared_eq_pure_false_of_invalid_pk (n : ℕ) (d : P.G₀.Desc) (limit : ℕ)
    {pk : List Bool} (hbad : P.isElem₁ (d, pk) = false ∨ pk = P.G₁.encode d 0)
    (entries : List WordBLSBatchEntry) :
    P.batchVerifyBLSWordShared n d limit pk entries = pure false := by
  have hcond : (P.isElem₁ (d, pk) && (pk != P.G₁.encode d 0)) = false := by
    rcases hbad with h1 | rfl
    · simp [h1]
    · simp
  simp only [batchVerifyBLSWordShared, hcond, Bool.false_eq_true, ↓reduceIte]

/-- Encoding of `(n, (d, (limit, (pk, entries))))` passed to `batchVerifyBLSWordShared` as
right-nested framed pairs (`encProd`): security parameter `n` and digest length bound `limit` in
unary (`encUnary`), `d` via `P.G₀.encDesc`, `pk` via `encBits`, and `entries` via
`encList encWordBLSBatchEntry`. -/
abbrev encBLSWordInput :
    (ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry) ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc (encProd encUnary
    (encProd encBits (encList encWordBLSBatchEntry))))

/-- `batchVerifyBLSWordShared` is uniformly strict oracle-PPT in `(unary n, d, unary limit, pk,
entries)`. -/
theorem isOraclePPTOn_batchVerifyBLSWordShared :
    IsOraclePPTOn P.encBLSWordInput encBool
      (fun p : ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry =>
        P.batchVerifyBLSWordShared p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hcond : ComputableInPolyTime
      (fun p : ℕ × P.G₀.Desc × ℕ × List Bool × List WordBLSBatchEntry =>
        decide ((P.isElem₁ (p.2.1, p.2.2.2.1) && (p.2.2.2.1 != P.G₁.encode p.2.1 0)) = true))
      P.encBLSWordInput encBool :=
    (P.computableInPolyTime_isValidBLSPk (encIn := P.encBLSWordInput)
      (d := fun p => p.2.1) (pk := fun p => p.2.2.2.1) (by realize_ppt)
      (by realize_ppt)).of_enc_eq fun _ => congrArg encBool (by simp only [Bool.decide_eq_true])
  refine IsOraclePPTOn.ite hcond ?_ (ComputableInPolyTime.const false).isOraclePPTOn
  exact isOraclePPTOn_querySampleCheck P.encBLSWordInput encWordBLSBatchEntry encNat
    (fun p => p.2.2.2.2) (fun p => p.2.2.1) WordBLSBatchEntry.msg
    (fun p => P.G₀.sampleExp p.1 p.2.1)
    (fun p hs ws => P.batchBLSCheckShared p.2.1 p.2.2.2.1 p.2.2.2.2 hs ws)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (P.G₀.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt)) (by realize_ppt)

private theorem batchBLSAgg_eq_encode_sum {Item : Type} (proj : Item → List Bool)
    (d : P.G₀.Desc) {m : ℕ} (items : List Item) (ws : List ℕ)
    (hitems : items.length = m) (hws : ws.length = m)
    (fn : Fin m → P.G₀.Carrier d)
    (hfn : ∀ i : Fin m, P.G₀.encode d (fn i) = proj items[i.cast hitems.symm]) :
    (items.zip ws).foldl (fun acc item =>
      if P.isElem₀ (d, proj item.1) then P.G₀.add (d, acc, P.G₀.smul (d, item.2, proj item.1))
      else acc) (P.G₀.encode d 0) =
      P.G₀.encode d (∑ i : Fin m, (ws[i.cast hws.symm] : ZMod (P.G₀.order d)) • fn i) := by
  have hlen : (items.zip ws).length = m := by simp [hitems, hws]
  have hcond : ∀ item ∈ items.zip ws, P.isElem₀ (d, proj item.1) = true := by
    intro item hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hji := hfn ⟨j, hlen ▸ hj⟩
    simp only [Fin.getElem_fin, Fin.val_cast] at hji
    simp only [List.getElem_zip, ← hji]
    exact DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d (fn ⟨j, hlen ▸ hj⟩)
  rw [foldl_encode_add P.G₀ d (fun item => P.isElem₀ (d, proj item.1))
    (fun item => (item.2 : ZMod (P.G₀.order d)) • (P.decode₀ d (proj item.1)).getD 0)
    _ (fun x item hc => by
      obtain ⟨(y : P.G₀.Carrier d), hdec, henc⟩ :=
        P.toDecodableG₀.exists_decode_eq_some_of_isElem hc
      change P.decode₀ d (proj item.1) = some y at hdec
      change P.G₀.encode d y = proj item.1 at henc
      simp only [hc, ↓reduceIte, hdec]
      rw [← henc, P.G₀.smul_encode, P.G₀.add_encode]
      rfl)
    (items.zip ws) hcond 0, zero_add]
  congr 1
  refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i => ?_
  have hji := hfn ⟨i.val, hlen ▸ i.isLt⟩
  simp only [Fin.getElem_fin, Fin.val_cast] at hji
  simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast, Fin.getElem_fin,
    List.getElem_zip, ← hji, P.decode₀_encode]
  rfl

/-- **Bridge to `Protocols.BatchVerify.batchVerifyPairingShared`**: under a canonical non-identity
public key `P.G₁.encode d u` (`u ≠ 0`), canonical `G₀` signatures, and canonical `G₀` hash digests,
`batchBLSCheckShared` agrees iff `batchVerifyPairingShared` holds. -/
theorem batchBLSCheckShared_iff_batchVerifyPairingShared (d : P.G₀.Desc) (u : P.G₁.Carrier d)
    (hu : u ≠ 0) (entries : List WordBLSBatchEntry) (hs : List (List Bool)) (ws : List ℕ)
    (hhs : hs.length = entries.length) (hws : ws.length = entries.length)
    (σFn hFn : Fin entries.length → P.G₀.Carrier d)
    (hσ : ∀ i : Fin entries.length, P.G₀.encode d (σFn i) = entries[i].sig)
    (hh : ∀ i : Fin entries.length, P.G₀.encode d (hFn i) = hs[i.cast hhs.symm]) :
    P.batchBLSCheckShared d (P.G₁.encode d u) entries hs ws = true ↔
      batchVerifyPairingShared (P.pair d) (P.G₁.generator d) u
        (fun i => (ws[i.cast hws.symm] : ZMod (P.G₀.order d))) σFn hFn := by
  have hpkElem : P.isElem₁ (d, P.G₁.encode d u) = true := P.G₁Dec.isElem_encode d u
  have hpkNe : (P.G₁.encode d u != P.G₁.encode d 0) = true :=
    bne_iff_ne.mpr fun h => hu (P.G₁.encode_injective d h)
  have hallE : entries.all (fun e => P.isElem₀ (d, e.sig)) = true :=
    (list_all_iff_fin _ entries).mpr fun i => by
      rw [← hσ i]
      exact DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d (σFn i)
  have hallH : hs.all (fun h => P.isElem₀ (d, h)) = true :=
    (list_all_iff_fin _ hs).mpr fun i => by
      have hi := hh ⟨i.val, hhs ▸ i.isLt⟩
      simp only [Fin.getElem_fin, Fin.val_cast] at hi ⊢
      rw [← hi]
      exact DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d
        (hFn ⟨i.val, hhs ▸ i.isLt⟩)
  have hsigAgg :=
    P.batchBLSAgg_eq_encode_sum WordBLSBatchEntry.sig d entries ws rfl hws σFn hσ
  have hhashAgg :=
    show (hs.zip ws).foldl (fun acc item =>
        if P.isElem₀ (d, item.1) then P.G₀.add (d, acc, P.G₀.smul (d, item.2, item.1))
        else acc) (P.G₀.encode d 0) =
      P.G₀.encode d
        (∑ i : Fin entries.length, (ws[i.cast hws.symm] : ZMod (P.G₀.order d)) • hFn i) from
      P.batchBLSAgg_eq_encode_sum id d hs ws hhs hws hFn hh
  simp only [batchBLSCheckShared, hpkElem, hpkNe, Bool.and_self, ↓reduceIte, hhs, decide_true, hws,
    hallE, hallH]
  change (P.pairEncoded (d, _, P.G₁.encode d (P.G₁.generator d)) ==
    P.pairEncoded (d, _, P.G₁.encode d u)) = true ↔ _
  rw [hsigAgg, hhashAgg, P.pairEncoded_encode, P.pairEncoded_encode]
  exact beq_iff_eq.trans (P.GT.encode_injective d).eq_iff

/-- Completeness of `batchBLSCheckShared`: every canonical list of `WordBLSBatchEntry` passes under
a canonical non-identity public key `P.G₁.encode d u` (`u ≠ 0`) when all entries individually
verify under canonical `G₀` hash digests. -/
theorem batchBLSCheckShared_of_forall_verify (d : P.G₀.Desc) (u : P.G₁.Carrier d) (hu : u ≠ 0)
    (entries : List WordBLSBatchEntry) (hFn : Fin entries.length → P.G₀.Carrier d)
    (ws : List ℕ) (hws : ws.length = entries.length)
    (hvalid : ∀ i : Fin entries.length,
      P.isElem₀ (d, entries[i].sig) = true ∧
      P.pairEncoded (d, P.G₀.encode d (hFn i), P.G₁.encode d u) =
        P.pairEncoded (d, entries[i].sig, P.G₁.encode d (P.G₁.generator d))) :
    P.batchBLSCheckShared d (P.G₁.encode d u) entries
        (List.ofFn fun i => P.G₀.encode d (hFn i)) ws = true := by
  let hs := List.ofFn fun i => P.G₀.encode d (hFn i)
  have hhs : hs.length = entries.length := by simp [hs]
  have hσ : ∀ i : Fin entries.length, ∃ σ, P.G₀.encode d σ = entries[i].sig := fun i =>
    let ⟨σ, _, hσ⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem (hvalid i).1; ⟨σ, hσ⟩
  choose σFn hσ using hσ
  have hh : ∀ i : Fin entries.length, P.G₀.encode d (hFn i) = hs[i.cast hhs.symm] := fun i => by
    simp [hs]
  rw [P.batchBLSCheckShared_iff_batchVerifyPairingShared d u hu entries hs ws hhs hws σFn hFn hσ hh]
  refine batchVerifyPairingShared_of_forall_valid (P.pair d) (P.G₁.generator d) u (fun i => ?_) _
  have hv := (hvalid i).2
  rw [← hσ i, P.pairEncoded_encode, P.pairEncoded_encode, (P.GT.encode_injective d).eq_iff] at hv
  exact hv.symm

/-- Conditioned soundness for `batchVerifyBLSWordShared` given canonical public key
`P.G₁.encode d u` and canonical `G₀` hash digests `hFn : Fin entries.length → P.G₀.Carrier d`: if
any entry fails canonical `G₀` membership or individual pairing verification, sampling
`P.G₀.sampleExp n d` weights passes `batchBLSCheckShared` with probability at most
`(P.G₀.order d : ℝ≥0∞)⁻¹ + entries.length / 2 ^ n`. -/
theorem eval_batchBLSCheckShared_le_inv_q (n : ℕ) (d : P.G₀.Desc) (u : P.G₁.Carrier d)
    (entries : List WordBLSBatchEntry) (hFn : Fin entries.length → P.G₀.Carrier d)
    (hbad : ∃ i : Fin entries.length,
      P.isElem₀ (d, entries[i].sig) = false ∨
      P.pairEncoded (d, P.G₀.encode d (hFn i), P.G₁.encode d u) ≠
        P.pairEncoded (d, entries[i].sig, P.G₁.encode d (P.G₁.generator d))) :
    ((ProbComp.eval (OracleComp.replicate entries.length (P.G₀.sampleExp n d))).map
      fun ws => P.batchBLSCheckShared d (P.G₁.encode d u) entries
        (List.ofFn fun i => P.G₀.encode d (hFn i)) ws) true ≤
      (P.G₀.order d : ℝ≥0∞)⁻¹ + (((entries.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  by_cases hu : u = 0
  · subst hu
    rw [PMF.map_apply]
    simp [P.batchBLSCheckShared_eq_false_of_invalid_pk d (Or.inr rfl)]
  let hs := List.ofFn fun i => P.G₀.encode d (hFn i)
  have hhs : hs.length = entries.length := by simp [hs]
  by_cases hcan : ∀ i : Fin entries.length, P.isElem₀ (d, entries[i].sig) = true
  · have hσ : ∀ i : Fin entries.length, ∃ σ, P.G₀.encode d σ = entries[i].sig := fun i =>
      Exists.elim (P.toDecodableG₀.exists_decode_eq_some_of_isElem (hcan i)) fun σ h => ⟨σ, h.2⟩
    choose σFn hσ using hσ
    have hh : ∀ i : Fin entries.length, P.G₀.encode d (hFn i) = hs[i.cast hhs.symm] := fun i => by
      simp [hs]
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let pred : (Fin entries.length → ZMod (P.G₀.order d)) → Bool := fun s =>
      decide (batchVerifyPairingShared (P.pair d) (P.G₁.generator d) u s σFn hFn)
    have hreal : (ProbComp.eval (OracleComp.replicate entries.length (P.G₀.sampleExp n d))).map
        (fun ws => P.batchBLSCheckShared d (P.G₁.encode d u) entries hs ws) =
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) entries.length).bind fun a =>
          PMF.pure (pred fun i => (a i : ZMod (P.G₀.order d))) := by
      rw [ProbComp.eval_replicate_iid, PMF.map_comp, ← PMF.bind_pure_comp]
      refine PMF.bind_congr_on_support _ _ _ fun a _ => congrArg PMF.pure ?_
      change P.batchBLSCheckShared d (P.G₁.encode d u) entries hs (List.ofFn a) =
        pred fun i => (a i : ZMod (P.G₀.order d))
      rw [Bool.eq_iff_iff, P.batchBLSCheckShared_iff_batchVerifyPairingShared d u hu entries hs
        (List.ofFn a) hhs (by simp) σFn hFn hσ hh]
      simp [pred]
    rw [hreal]
    obtain ⟨i, hi⟩ := hbad
    have hinv : (P.pair d) (σFn i) (P.G₁.generator d) ≠ (P.pair d) (hFn i) u := by
      rcases hi with h1 | h2
      · exact absurd (hcan i) (by simp only [Fin.getElem_fin] at h1 ⊢; simp [h1])
      · exact fun heq => h2 (by rw [← hσ i, P.pairEncoded_encode, P.pairEncoded_encode, heq])
    exact iid_sampleExp_prob_le_of_uniform P.G₀ n d entries.length pred
      (eval_batchVerifyPairingShared_le_inv_q (P.pair d) (P.G₁.generator d) u ⟨i, hinv⟩)
  · obtain ⟨i, hi⟩ := not_forall.mp hcan
    have hall : entries.all (fun e => P.isElem₀ (d, e.sig)) = false :=
      List.all_eq_false.mpr ⟨entries[i], List.getElem_mem i.isLt, by simpa using hi⟩
    rw [PMF.map_apply]
    simp [batchBLSCheckShared, hall]

end BiDecodablePairingGroupFamily

end Cslib.Crypto
