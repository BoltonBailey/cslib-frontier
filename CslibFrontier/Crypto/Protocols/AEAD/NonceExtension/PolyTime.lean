/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.CPA
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.IntCtxt
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict oracle-PPT efficiency certificates for subkey-derivation nonce extension

This module defines the direct Turing-machine encodings and fixed-parameter strict oracle-PPT
(`IsOraclePPTOn`) certificates for the four generic reductions in
`CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.CPA` and `IntCtxt` (reusing
`NonceCipher.encEncQuery` and `NonceCipher.encForgery` from `NonceBased`):

* `PolyCodec`: bundles a typed single-channel `OracleCodec` with polynomial-time coders and a
  polynomial-time reply-truncation schedule. `PolyCodec` certifies syntactic word-level PPT runtime
  on encoded queries and replies only (fixed-parameter `IsOraclePPTOn` under `encQ`/`encR`, not
  asymptotic security-parameter scaling or hardware timing).
* `isOraclePPTOn_kdfCPAReduction`, `isOraclePPTOn_hybridCPAReduction`,
  `isOraclePPTOn_kdfIntCtxtReduction`, and `isOraclePPTOn_slotIntCtxtReduction`: direct
  `IsOraclePPTOn` certificates via `OracleCodec.toWord`, `IsOraclePPTOn.functionOracle_state`, and
  `IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth`.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.encExtCPAQuery`,
  `Cslib.Crypto.Protocols.AEAD.encSingleCPAQuery`,
  `Cslib.Crypto.Protocols.AEAD.encOptForgery`,
  `Cslib.Crypto.Protocols.AEAD.encNonceCipherInput`: named compound encodings for extended-nonce
  and single-user CPA queries, optional forgeries, and 4-tuple cipher inputs.
* `Cslib.Crypto.Protocols.AEAD.PolyCodec`: syntactic word-level polynomial-time codec bundle for
  certifying typed oracle reductions.

## Main results

* `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_kdfCPAReduction`,
  `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_hybridCPAReduction`,
  `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_kdfIntCtxtReduction`,
  `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_slotIntCtxtReduction`: fixed-parameter strict
  oracle-PPT certificates for all four Layer-A reductions.
* `Cslib.Crypto.Protocols.AEAD.polyCodec_query_len_le`,
  `Cslib.Crypto.Protocols.AEAD.simulate_stateless_functionOracle`,
  `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_toWord_simulate_adapt`,
  `Cslib.Crypto.Protocols.AEAD.isPPTOn_functionOracle_closed`,
  `Cslib.Crypto.Protocols.AEAD.isPPTOn_nonceCipher_cpaExperiment`,
  `Cslib.Crypto.Protocols.AEAD.isPPTOn_nonceCipher_intCtxtExperiment`: shared `PolyCodec`
  query-length, stateless word-adapter, and single-user `NonceCipher` experiment PPT helpers.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (Attack Game 5.3) and Section 9.5 (Attack Game 9.3).
* [F. Valsorda, C2SP Contributors, *The XAES-256-GCM Extended-Nonce AEAD*][C2SPXAES256GCM]
  (2026, commit `036496465e60816d209d67dbf550e5f3d7c79d81`).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-! ### 1. `PolyCodec` and shared polynomial-time helpers -/

namespace Protocols.AEAD

open NonceExtension.Internal
open scoped NonceCipher

/-- Framed tuple encoding of an extended-nonce CPA query `(pair, d, (n₁, n₂))`. -/
abbrev encExtCPAQuery {M D N₁ N₂ : Type} (encM : M ↪ List Bool) (encD : D ↪ List Bool)
    (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool) :
    (MessagePair M × D × (N₁ × N₂)) ↪ List Bool :=
  encProd (encMessagePair encM) (encProd encD (encProd encN₁ encN₂))

/-- Framed encoding of a single-user `NonceCipher` CPA query `(pair, d, n)`. -/
abbrev encSingleCPAQuery {M D N : Type} (encM : M ↪ List Bool) (encD : D ↪ List Bool)
    (encN : N ↪ List Bool) : (MessagePair M × D × N) ↪ List Bool :=
  encProd (encMessagePair encM) (encProd encD encN)

/-- Framed encoding of an optional single-user `NonceCipher` forgery. -/
abbrev encOptForgery {C D N : Type} (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encN : N ↪ List Bool) : Option (NonceCipher.Forgery C D N) ↪ List Bool :=
  encSilentOption (NonceCipher.encForgery encC encD encN)

/-- Framed tuple encoding of a 4-tuple `(k', x, d, n₂)` passed to a single-user nonce-cipher
`encrypt` or `decrypt` function. -/
abbrev encNonceCipherInput {K' X D N₂ : Type} (encK' : K' ↪ List Bool) (encX : X ↪ List Bool)
    (encD : D ↪ List Bool) (encN₂ : N₂ ↪ List Bool) : (K' × X × D × N₂) ↪ List Bool :=
  encProd encK' (encProd encX (encProd encD encN₂))

private abbrev encSeenNoncePairs {N₁ N₂ : Type} (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool) :
    List (N₁ × N₂) ↪ List Bool :=
  encList (encProd encN₁ encN₂)

/-- A typed single-channel word codec paired with polynomial-time query/reply coders and a reply
length cap, used to certify typed oracle reductions with `IsOraclePPTOn`.

`PolyCodec` certifies **syntactic word-level PPT runtime** on encoded queries and replies under
`encQ` and `encR` (fixed-parameter `IsOraclePPTOn` overhead; it does not certify asymptotic
security-parameter scaling or concrete hardware timing). -/
structure PolyCodec (Q R : Type) (encQ : Q ↪ List Bool) (encR : R ↪ List Bool) where
  /-- Underlying `OracleCodec` between typed queries `Q → R` and single-channel word requests. -/
  codec : OracleCodec Unit Q (fun _ => R)
  /-- Polynomial-time query decoder. -/
  hDecodeQuery : ComputableInPolyTime codec.decodeQuery (encProd (encFinEnum Unit) encBits)
    (encSilentOption encQ)
  /-- Polynomial-time query encoder. -/
  hEncodeQuery : ComputableInPolyTime codec.encodeQuery encQ (encProd (encFinEnum Unit) encBits)
  /-- Polynomial-time reply encoder. -/
  hEncodeReply : ComputableInPolyTime (fun p : Q × R => codec.encodeReply p.1 p.2)
    (encProd encQ encR) encBits
  /-- Per-query word-reply truncation cap. -/
  replyCap : Q → ℕ
  /-- Total reply decoder from capped word replies. -/
  decodeReply : Q → List Bool → R
  /-- Polynomial-time reply-cap schedule. -/
  hReplyCap : ComputableInPolyTime replyCap encQ encUnary
  /-- Polynomial-time reply decoder. -/
  hDecodeReply : ComputableInPolyTime (fun p : Q × List Bool => decodeReply p.1 p.2)
    (encProd encQ encBits) encR
  /-- Inhabited fallback query for dead `Option.getD` branches. -/
  defaultQuery : Q

/-- Polynomial length bound recovering the typed query encoding length from its word-encoded
request under a `PolyCodec`. -/
theorem polyCodec_query_len_le {Q R : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (pc : PolyCodec Q R encQ encR) :
    ∃ c d : ℕ, ∀ q : Q, (encQ q).length ≤ c * ((pc.codec.encodeQuery q).2.length + 1) ^ d := by
  obtain ⟨c, d, hlen⟩ := pc.hDecodeQuery.polyBounded_length.exists_le
  refine ⟨c * 2 ^ d, d, fun q => ?_⟩
  have h := hlen (pc.codec.encodeQuery q)
  rw [pc.codec.decodeQuery_encodeQuery] at h
  have hunit : (encFinEnum Unit (pc.codec.encodeQuery q).1).length = 0 := by
    cases (pc.codec.encodeQuery q).1
    rfl
  have h2 : (encSilentOption encQ (some q)).length = (encQ q).length + 1 := by enc_len
  have h3 : (encProd (encFinEnum Unit) encBits (pc.codec.encodeQuery q)).length =
      (pc.codec.encodeQuery q).2.length + 1 := by
    rw [length_encProd, hunit, encBits_apply]
    omega
  rw [h2, h3] at h
  have h1 : (encQ q).length ≤ c * ((pc.codec.encodeQuery q).2.length + 2) ^ d := by
    have heq : (pc.codec.encodeQuery q).2.length + 1 + 1 = (pc.codec.encodeQuery q).2.length + 2 :=
      Nat.add_assoc _ 1 1
    rw [heq] at h
    omega
  calc (encQ q).length ≤ c * ((pc.codec.encodeQuery q).2.length + 2) ^ d := h1
    _ ≤ c * (2 * ((pc.codec.encodeQuery q).2.length + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
    _ = c * 2 ^ d * ((pc.codec.encodeQuery q).2.length + 1) ^ d := by
        rw [Nat.mul_pow, mul_assoc]

private theorem polyCodec_reply_len_le {Q R : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (pc : PolyCodec Q R encQ encR) :
    ∃ c d : ℕ, ∀ (q : Q) (w : List Bool),
      (encR (pc.decodeReply q (List.take (pc.replyCap q) w))).length ≤
        c * ((encQ q).length + 1) ^ d := by
  obtain ⟨cr, dr, hcap⟩ := pc.hReplyCap.polyBounded_length.exists_le
  obtain ⟨cd, dd, hdec⟩ := pc.hDecodeReply.polyBounded_length.exists_le
  refine ⟨cd * (2 + cr + 2) ^ dd, (dr + 1) * dd, fun q w => ?_⟩
  have hw : (List.take (pc.replyCap q) w).length ≤ cr * ((encQ q).length + 1) ^ dr := by
    have h := hcap q
    simp only [encUnary_apply, List.length_replicate] at h
    exact (List.length_take_le _ _).trans h
  have h := hdec (q, List.take (pc.replyCap q) w)
  have hbase : (encProd encQ encBits (q, List.take (pc.replyCap q) w)).length + 1 ≤
      (2 + cr + 2) * ((encQ q).length + 1) ^ (dr + 1) := by
    have hp : (encProd encQ encBits (q, List.take (pc.replyCap q) w)).length =
        2 * (encQ q).length + (List.take (pc.replyCap q) w).length + 1 := by enc_len
    have hpow1 : (encQ q).length + 1 ≤ ((encQ q).length + 1) ^ (dr + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero dr) _
    have hpow2 : ((encQ q).length + 1) ^ dr ≤ ((encQ q).length + 1) ^ (dr + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dr)
    have h1 : 2 * (encQ q).length + 2 ≤ 2 * ((encQ q).length + 1) ^ (dr + 1) := by
      have := Nat.mul_le_mul_left 2 hpow1
      omega
    have h2 : cr * ((encQ q).length + 1) ^ dr ≤ cr * ((encQ q).length + 1) ^ (dr + 1) :=
      Nat.mul_le_mul_left cr hpow2
    have h3 : (2 + cr) * ((encQ q).length + 1) ^ (dr + 1) ≤
        (2 + cr + 2) * ((encQ q).length + 1) ^ (dr + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hp]
    calc 2 * (encQ q).length + (List.take (pc.replyCap q) w).length + 1 + 1
        ≤ (2 * (encQ q).length + 2) + cr * ((encQ q).length + 1) ^ dr := by omega
      _ ≤ 2 * ((encQ q).length + 1) ^ (dr + 1) + cr * ((encQ q).length + 1) ^ (dr + 1) :=
          Nat.add_le_add h1 h2
      _ = (2 + cr) * ((encQ q).length + 1) ^ (dr + 1) := (Nat.add_mul _ _ _).symm
      _ ≤ _ := h3
  calc (encR (pc.decodeReply q (List.take (pc.replyCap q) w))).length
      ≤ cd * ((encProd encQ encBits (q, List.take (pc.replyCap q) w)).length + 1) ^ dd := h
    _ ≤ cd * ((2 + cr + 2) * ((encQ q).length + 1) ^ (dr + 1)) ^ dd :=
        Nat.mul_le_mul_left cd (Nat.pow_le_pow_left hbase dd)
    _ = cd * (2 + cr + 2) ^ dd * ((encQ q).length + 1) ^ ((dr + 1) * dd) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc]

private theorem lookupSlot_eq_find? {N₁ V : Type} [DecidableEq N₁] (slots : List (N₁ × V))
    (n₁ : N₁) :
    lookupSlot slots n₁ =
      ((slots.zip (List.range slots.length).reverse).find? fun e => n₁ == e.1.1).map
        fun e => (e.2, e.1.2) := by
  induction slots with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    simp only [lookupSlot, List.length_cons, List.range_succ, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.zip_cons_cons,
      List.find?_cons]
    by_cases h : (n₁ == p) = true <;> simp [h, ih]

private theorem computableInPolyTime_lookup {N₁ V : Type} [DecidableEq N₁]
    {encN₁ : N₁ ↪ List Bool} {encV : V ↪ List Bool} :
    ComputableInPolyTime (fun p : List (N₁ × V) × N₁ => p.1.lookup p.2)
      (encProd (encList (encProd encN₁ encV)) encN₁) (encSilentOption encV) := by
  have heq : (fun p : List (N₁ × V) × N₁ => p.1.lookup p.2) =
      fun p => (p.1.find? fun e => p.2 == e.1).map Prod.snd :=
    funext fun ⟨l, n₁⟩ => List.lookup_eq_map_find? n₁ l
  rw [heq]
  realize_ppt

private theorem computableInPolyTime_lookupSlot {N₁ V : Type} [DecidableEq N₁]
    {encN₁ : N₁ ↪ List Bool} {encV : V ↪ List Bool} :
    ComputableInPolyTime (fun p : List (N₁ × V) × N₁ => lookupSlot p.1 p.2)
      (encProd (encList (encProd encN₁ encV)) encN₁) (encSilentOption (encProd encUnary encV)) := by
  have heq : (fun p : List (N₁ × V) × N₁ => lookupSlot p.1 p.2) =
      fun p => ((p.1.zip (List.range p.1.length).reverse).find? fun e => p.2 == e.1.1).map
        fun e => (e.2, e.1.2) :=
    funext fun ⟨l, n₁⟩ => lookupSlot_eq_find? l n₁
  rw [heq]
  realize_ppt

private theorem simulate_functionOracle {Q₁ Q₂ Q₃ R₁ S : Type}
    {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (c : OracleCodec Unit Q₁ fun _ => R₁)
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) R₁) (req : Unit × List Bool) (s : S) :
    ProbOracleComp.simulate sim
      (c.functionOracle (m := StateT S (ProbOracleComp spec₂)) h req s) =
      c.functionOracle (m := StateT S (ProbOracleComp spec₃))
        (fun q st => ProbOracleComp.simulate sim (h q st)) req s := by
  unfold OracleCodec.functionOracle
  cases c.decodeQuery req with
  | none => rfl
  | some q =>
    dsimp only
    let h' : StateT S (ProbOracleComp spec₃) R₁ := fun st => ProbOracleComp.simulate sim (h q st)
    change ProbOracleComp.simulate sim ((c.encodeReply q <$> h q).run s) =
      (c.encodeReply q <$> h').run s
    rw [StateT.run_map, StateT.run_map, ProbOracleComp.simulate_map]
    rfl

private theorem run_functionOracle_bounded_growth
    {Q R α State : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    {encOut : α ↪ List Bool} {encSt : State ↪ List Bool}
    (pcIn : PolyCodec Q R encQ encR)
    {AWord : FunctionOracleComp Unit α}
    (hA : IsOraclePPTOn encUnit encOut fun _ => AWord)
    {typed : Q → StateT State (FunctionOracleComp Unit) R}
    (htyped : IsOraclePPTOn (encProd encUnit (encProd encQ encSt)) (encProd encR encSt)
      fun p => typed p.2.1 p.2.2)
    (init : State) (inv : State → Prop) (hinit : inv init)
    {growth : List Bool → ℕ}
    (hgrowth : PolyBounded (fun p : Unit × List Bool => (encProd encUnit encBits p).length)
      fun p => growth p.2)
    (hpreserve : ∀ q st, inv st → ∀ res ∈ OracleComp.support (typed q st),
      inv res.2 ∧ (encSt res.2).length ≤ (encSt st).length + growth (pcIn.codec.encodeQuery q).2) :
    IsOraclePPTOn encUnit (encProd encOut encSt) fun _ =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (pcIn.codec.functionOracle typed)) AWord).run init := by
  have hhandler := IsOraclePPTOn.functionOracle_state (Caller := Unit)
    (input := encUnit) (opEncoding := encFinEnum Unit) (typed := fun _ => typed)
    pcIn.codec pcIn.defaultQuery pcIn.hDecodeQuery pcIn.hEncodeReply htyped
  refine hA.run_interpret_preprocess_open_of_bounded_growth
    (input := encUnit) (prepare := fun _ => ()) (initial := fun _ => init)
    (growth := fun _ w => growth w) (.const ()) hhandler (.const init)
    (fun _ => inv) (fun _ => hinit) hgrowth ?_
  intro _ req st hinv res hres
  unfold OracleCodec.functionOracle at hres
  cases hd : pcIn.codec.decodeQuery req with
  | none =>
    simp only [hd] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact ⟨hinv, Nat.le_add_right _ _⟩
  | some q =>
    simp only [hd] at hres
    change res ∈ OracleComp.support ((pcIn.codec.encodeReply q <$> typed q).run st) at hres
    rw [StateT.run_map] at hres
    obtain ⟨raw, hraw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have hreq := (pcIn.codec.decodeQuery_eq_some_iff req q).mp hd
    rw [← hreq]
    exact hpreserve q st hinv raw hraw

private theorem computableInPolyTime_cpaGuard {M D N₁ N₂ St : Type}
    [DecidableEq N₁] [DecidableEq N₂]
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    {encSt : St ↪ List Bool} {valid : M → M → Bool} {validN₁ : N₁ → Bool} {validN₂ : N₂ → Bool}
    (okOf : St → Bool) (seenOf : St → List (N₁ × N₂))
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hOk : ComputableInPolyTime okOf encSt encBool)
    (hSeen : ComputableInPolyTime seenOf encSt (encSeenNoncePairs encN₁ encN₂)) :
    ComputableInPolyTime
      (fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × St =>
        okOf p.2.2 && valid p.2.1.1.msg₀ p.2.1.1.msg₁ && validN₁ p.2.1.2.2.1 &&
          validN₂ p.2.1.2.2.2 && decide ((p.2.1.2.2.1, p.2.1.2.2.2) ∉ seenOf p.2.2))
      (encProd encUnit (encProd (encExtCPAQuery encM encD encN₁ encN₂) encSt)) encBool := by
  realize_ppt

private theorem computableInPolyTime_intCtxtGuard {M D N₁ N₂ St : Type}
    [DecidableEq N₁] [DecidableEq N₂]
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    {encSt : St ↪ List Bool} {validMsg : M → Bool} {validN₁ : N₁ → Bool} {validN₂ : N₂ → Bool}
    (okOf : St → Bool) (seenOf : St → List (N₁ × N₂))
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hOk : ComputableInPolyTime okOf encSt encBool)
    (hSeen : ComputableInPolyTime seenOf encSt (encSeenNoncePairs encN₁ encN₂)) :
    ComputableInPolyTime
      (fun p : Unit × NonceCipher.EncQuery M D (N₁ × N₂) × St =>
        okOf p.2.2 && validMsg p.2.1.msg && validN₁ p.2.1.nonce.1 && validN₂ p.2.1.nonce.2 &&
          decide ((p.2.1.nonce.1, p.2.1.nonce.2) ∉ seenOf p.2.2))
      (encProd encUnit (encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂)) encSt))
      encBool := by
  realize_ppt

private theorem encQuery_component_len_le {M D N₁ N₂ : Type}
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    {q : NonceCipher.EncQuery M D (N₁ × N₂)} {B : ℕ}
    (hQ : (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂) q).length ≤ B) :
    (encM q.msg).length ≤ B ∧ (encD q.ad).length ≤ B ∧
      (encN₁ q.nonce.1).length ≤ B ∧ (encN₂ q.nonce.2).length ≤ B := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> enc_len [NonceCipher.encEncQuery_apply] at hQ ⊢

private theorem enc_encrypt_len_le {K' M D C N₁ N₂ : Type}
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    {E : NonceCipher K' M D C N₂} {ce de B KBound : ℕ}
    (heLen : ∀ p : K' × M × D × N₂,
      (encC (E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)).length ≤
        ce * ((encNonceCipherInput encK' encM encD encN₂ p).length + 1) ^ de)
    {q : NonceCipher.EncQuery M D (N₁ × N₂)}
    (hQ : (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂) q).length ≤ B)
    {k' : K'} (hk : (encK' k').length ≤ KBound) :
    (encC (E.encrypt k' q.msg q.ad q.nonce.2)).length ≤ ce * (2 * KBound + 6 * B + 8) ^ de := by
  obtain ⟨hM, hD, _, hN₂⟩ := encQuery_component_len_le hQ
  refine (heLen (k', q.msg, q.ad, q.nonce.2)).trans
    (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left ?_ de))
  enc_len

/-! ### 3. Private state encodings and handler PPT certificates -/

section ReductionPPT

variable {K' M D C N₁ N₂ : Type}

private enc_structure encKdfCPAState (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool)
    (encK' : K' ↪ List Bool) : KdfCPAState N₁ N₂ K' where
  ok : encBool, seen : (encSeenNoncePairs encN₁ encN₂), cache : (encList (encProd encN₁ encK'))

private enc_structure encHybridCPAState (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool)
    (encK' : K' ↪ List Bool) : HybridCPAState N₁ N₂ K' where
  ok : encBool,
  seen : (encSeenNoncePairs encN₁ encN₂),
  slots : (encList (encProd encN₁ (encSilentOption encK')))

private enc_structure encKdfIntCtxtState (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool) (encK' : K' ↪ List Bool) :
    KdfIntCtxtState C D N₁ N₂ K' where
  ok : encBool,
  seen : (encSeenNoncePairs encN₁ encN₂),
  log : (encList (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))),
  cache : (encList (encProd encN₁ encK'))

private enc_structure encSlotIntCtxtState (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encN₁ : N₁ ↪ List Bool) (encN₂ : N₂ ↪ List Bool) (encK' : K' ↪ List Bool) :
    SlotIntCtxtState C D N₁ N₂ K' where
  ok : encBool,
  seen : (encSeenNoncePairs encN₁ encN₂),
  log : (encList (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))),
  slots : (encList (encProd encN₁ (encSilentOption encK')))

private theorem isOraclePPTOn_kdfHandler_step {In Out N₁ K' : Type} [DecidableEq N₁]
    {encIn : In ↪ List Bool} {encOut : Out ↪ List Bool}
    {encN₁ : N₁ ↪ List Bool} {encK' : K' ↪ List Bool}
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (guard : In → Bool) (cacheOf : In → List (N₁ × K')) (prefixOf : In → N₁)
    (onHit : In → K' → Out) (onMiss : In → K' → Out) (onFail : In → Out)
    (hGuard : ComputableInPolyTime guard encIn encBool)
    (hCache : ComputableInPolyTime cacheOf encIn (encList (encProd encN₁ encK')))
    (hPrefix : ComputableInPolyTime prefixOf encIn encN₁)
    (hHit : ComputableInPolyTime (fun q : In × K' => onHit q.1 q.2) (encProd encIn encK') encOut)
    (hMiss : ComputableInPolyTime (fun q : In × K' => onMiss q.1 q.2) (encProd encIn encK') encOut)
    (hFail : ComputableInPolyTime onFail encIn encOut) :
    IsOraclePPTOn encIn encOut fun p =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (if guard p then
          match (cacheOf p).lookup (prefixOf p) with
          | some k' => pure (onHit p k')
          | none => onMiss p <$> ProbOracleComp.query (spec := fun _ : N₁ => K') (prefixOf p)
        else pure (onFail p)) := by
  have hQueryWord :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  have hLook : ComputableInPolyTime (fun p : In => (cacheOf p).lookup (prefixOf p))
      encIn (encSilentOption encK') :=
    (computableInPolyTime_lookup (encN₁ := encN₁) (encV := encK')).comp (hCache.prod hPrefix)
  have hNone : IsOraclePPTOn encIn encOut fun p =>
      onMiss p <$> pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (prefixOf p) :=
    (hQueryWord.preprocess hPrefix).map_with hMiss
  refine (IsOraclePPTOn.cond hGuard
    (IsOraclePPTOn.optionElim hLook
      (onSome := fun p k' => pure (onHit p k'))
      hNone hHit.isOraclePPTOn) hFail.isOraclePPTOn).of_eq fun p => ?_
  by_cases hcond : guard p = true
  · simp only [hcond, ↓reduceIte]
    cases (cacheOf p).lookup (prefixOf p) <;>
      simp [Option.elim, OracleCodec.toWord_pure, OracleCodec.toWord_map, OracleCodec.toWord_query]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

private theorem isOraclePPTOn_slotHandler_step {In Out Q₂ R₂ N₁ K' : Type} [DecidableEq N₁]
    {encIn : In ↪ List Bool} {encOut : Out ↪ List Bool}
    {encQ₂ : Q₂ ↪ List Bool} {encR₂ : R₂ ↪ List Bool}
    {encN₁ : N₁ ↪ List Bool} {encK' : K' ↪ List Bool}
    (pcOut : PolyCodec Q₂ R₂ encQ₂ encR₂) (sampleKey' : ProbComp K') (j : ℕ)
    (guard : In → Bool) (slotsOf : In → List (N₁ × Option K')) (prefixOf : In → N₁)
    (queryOf : In → Q₂)
    (onHit : In → ℕ → K' → Out) (onSlotQuery : In → R₂ → Out)
    (onNewQuery : In → R₂ → Out) (onNewSample : In → K' → Out) (onFail : In → Out)
    (hGuard : ComputableInPolyTime guard encIn encBool)
    (hSlots : ComputableInPolyTime slotsOf encIn (encList (encProd encN₁ (encSilentOption encK'))))
    (hPrefix : ComputableInPolyTime prefixOf encIn encN₁)
    (hQuery : ComputableInPolyTime queryOf encIn encQ₂)
    (hSample : IsPPTOn encUnit encK' fun _ => sampleKey')
    (hHit : ComputableInPolyTime (fun r : In × ℕ × K' => onHit r.1 r.2.1 r.2.2)
      (encProd encIn (encProd encUnary encK')) encOut)
    (hSlotQuery : ComputableInPolyTime (fun r : In × R₂ => onSlotQuery r.1 r.2)
      (encProd encIn encR₂) encOut)
    (hNewQuery : ComputableInPolyTime (fun r : In × R₂ => onNewQuery r.1 r.2)
      (encProd encIn encR₂) encOut)
    (hNewSample : ComputableInPolyTime (fun r : In × K' => onNewSample r.1 r.2)
      (encProd encIn encK') encOut)
    (hFail : ComputableInPolyTime onFail encIn encOut) :
    IsOraclePPTOn encIn encOut fun p =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (if guard p then
          match lookupSlot (slotsOf p) (prefixOf p) with
          | some (idx, some k') => pure (onHit p idx k')
          | some (_, none) =>
            onSlotQuery p <$> ProbOracleComp.query (spec := fun _ : Q₂ => R₂) (queryOf p)
          | none =>
            if (slotsOf p).length = j then
              onNewQuery p <$> ProbOracleComp.query (spec := fun _ : Q₂ => R₂) (queryOf p)
            else do
              let k' ← ProbOracleComp.sample sampleKey'
              return onNewSample p k'
        else pure (onFail p)) := by
  have hQueryWord :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  have hLook : ComputableInPolyTime (fun p : In => lookupSlot (slotsOf p) (prefixOf p))
      encIn (encSilentOption (encProd encUnary (encSilentOption encK'))) :=
    (computableInPolyTime_lookupSlot (encN₁ := encN₁) (encV := encSilentOption encK')).comp
      (hSlots.prod hPrefix)
  have hNewEq : IsOraclePPTOn encIn encOut fun p =>
      onNewQuery p <$> pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (queryOf p) :=
    (hQueryWord.preprocess hQuery).map_with hNewQuery
  have hNewNe : IsOraclePPTOn encIn encOut fun p =>
      onNewSample p <$> ProbOracleComp.sample sampleKey' :=
    ((hSample.isOraclePPTOn (Operation := Unit)).preprocess (.const ())).map_with hNewSample
  have hNone := IsOraclePPTOn.cond
    (by realize_ppt : ComputableInPolyTime (fun p : In => decide ((slotsOf p).length = j))
      encIn encBool)
    hNewEq hNewNe
  have hSomeNone : IsOraclePPTOn (encProd encIn (encProd encUnary (encSilentOption encK'))) encOut
      fun q => onSlotQuery q.1 <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (queryOf q.1) :=
    ((hQueryWord.preprocess hQuery).map_with hSlotQuery).preprocess (ComputableInPolyTime.fst _ _)
  have hSomeSome : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encIn (encProd encUnary (encSilentOption encK'))) encK') encOut
      fun r => pure (onHit r.1.1 r.1.2.1 r.2) :=
    (hHit.comp (g := fun r : (In × (ℕ × Option K')) × K' => (r.1.1, r.1.2.1, r.2))
      (by realize_ppt)).isOraclePPTOn
  have hSome := IsOraclePPTOn.optionElim
    (opt := fun q : In × (ℕ × Option K') => q.2.2) (by realize_ppt)
    (onSome := fun q k' => pure (onHit q.1 q.2.1 k')) hSomeNone hSomeSome
  refine (IsOraclePPTOn.cond hGuard
    (IsOraclePPTOn.optionElim hLook
      (onSome := fun p v => v.2.elim
        (onSlotQuery p <$> pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (queryOf p))
        (fun k' => pure (onHit p v.1 k')))
      hNone hSome) hFail.isOraclePPTOn).of_eq fun p => ?_
  by_cases hcond : guard p = true
  · simp only [hcond, ↓reduceIte]
    cases lookupSlot (slotsOf p) (prefixOf p) with
    | some val =>
      rcases val with ⟨idx, _ | k'⟩ <;>
        simp [Option.elim, OracleCodec.toWord_pure, OracleCodec.toWord_map,
          OracleCodec.toWord_query]
    | none =>
      by_cases hj : (slotsOf p).length = j
      · simp only [Option.elim, hj, ↓reduceIte, decide_true, OracleCodec.toWord_map,
          OracleCodec.toWord_query]
      · simp only [Option.elim, hj, ↓reduceIte, decide_false, Bool.false_eq_true,
          OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_pure,
          map_eq_bind_pure_comp, Function.comp_def]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

private theorem isOraclePPTOn_kdfCPAHandler [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool) :
    IsOraclePPTOn
      (encProd encUnit
        (encProd (encExtCPAQuery encM encD encN₁ encN₂) (encKdfCPAState encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encKdfCPAState encN₁ encN₂ encK'))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfCPAHandler E valid validN₁ validN₂ b p.2.1 p.2.2) := by
  have hGuard := computableInPolyTime_cpaGuard (encD := encD)
    (encSt := encKdfCPAState encN₁ encN₂ encK')
    KdfCPAState.ok KdfCPAState.seen hValid hValidN₁ hValidN₂ (by realize_ppt) (by realize_ppt)
  refine (isOraclePPTOn_kdfHandler_step pcOut
    (guard := fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × KdfCPAState N₁ N₂ K' =>
      p.2.2.ok && valid p.2.1.1.msg₀ p.2.1.1.msg₁ && validN₁ p.2.1.2.2.1 &&
        validN₂ p.2.1.2.2.2 && decide ((p.2.1.2.2.1, p.2.1.2.2.2) ∉ p.2.2.seen))
    (cacheOf := fun p => p.2.2.cache) (prefixOf := fun p => p.2.1.2.2.1)
    (onHit := fun p k' => (some (E.encrypt k' (if b then p.2.1.1.msg₁ else p.2.1.1.msg₀)
      p.2.1.2.1 p.2.1.2.2.2), ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen, p.2.2.cache⟩))
    (onMiss := fun p k' => (some (E.encrypt k' (if b then p.2.1.1.msg₁ else p.2.1.1.msg₀)
      p.2.1.2.1 p.2.1.2.2.2),
      ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen, (p.2.1.2.2.1, k') :: p.2.2.cache⟩))
    (onFail := fun p => (none, ⟨false, p.2.2.seen, p.2.2.cache⟩))
    hGuard (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt)).of_eq ?_
  rintro ⟨_, ⟨pair, d, n₁, n₂⟩, st⟩
  simp only [kdfCPAHandler, MessagePair.select, Bool.cond_eq_ite]
  rfl

/-- **Fixed-parameter strict oracle-PPT certificate for `kdfCPAReduction`**: given polynomial-time
encryption/validity checks and word codecs for the extended-nonce CPA oracle (`pcIn`) and PRF
oracle (`pcOut`), translating `kdfCPAReduction` to word queries via `pcOut.codec.toWord` preserves
`IsOraclePPTOn`. -/
theorem isOraclePPTOn_kdfCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (MessagePair M × D × (N₁ × N₂)) (Option C)
      (encExtCPAQuery encM encD encN₁ encN₂) (encSilentOption encC))
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (b : Bool)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfCPAReduction E valid validN₁ validN₂ b (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_kdfCPAHandler pcOut E valid validN₁ validN₂ b
    hEnc hValid hValidN₁ hValidN₂
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  obtain ⟨ck, dk, hkLen⟩ := polyCodec_reply_len_le pcOut
  let growth (w : List Bool) : ℕ :=
    16 * (cq * (w.length + 1) ^ dq) + 8 * (ck * (cq * (w.length + 1) ^ dq + 1) ^ dk) + 64
  have hRun := run_functionOracle_bounded_growth pcIn hA
    (typed := fun q st => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (kdfCPAHandler E valid validN₁ validN₂ b q st))
    hTyped (⟨true, [], []⟩ : KdfCPAState N₁ N₂ K') (fun _ => True)
    trivial (growth := growth) (by dsimp only [growth]; growth_poly) fun q st _ res hres => by
      refine ⟨trivial, ?_⟩
      rcases q with ⟨pair, d, n₁, n₂⟩
      have hQ := hqLen (pair, d, (n₁, n₂))
      have hN₁ : (encN₁ n₁).length ≤
          cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq := by
        enc_len at hQ ⊢
      have hN₂ : (encN₂ n₂).length ≤
          cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq := by
        enc_len at hQ ⊢
      dsimp only [kdfCPAHandler] at hres
      split_ifs at hres
      · cases hlook : st.cache.lookup n₁ with
        | some _ =>
          simp only [hlook, OracleCodec.toWord_pure] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          enc_len [encKdfCPAState_apply, encSeenNoncePairs, growth]
        | none =>
          simp only [hlook, OracleCodec.toWord_map, OracleCodec.toWord_query,
            OracleCodec.queryWord, Functor.map_map] at hres
          obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
          have hk : (encK' (pcOut.decodeReply n₁ (List.take (pcOut.replyCap n₁) w))).length ≤
              ck * (cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq +
                1) ^ dk :=
            (hkLen n₁ w).trans (Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (by omega) dk))
          enc_len [encKdfCPAState_apply, encSeenNoncePairs, growth]
      · simp only [OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        enc_len [encKdfCPAState_apply, encSeenNoncePairs, growth]
  refine (hRun.map (f := fun p => p.2.ok && p.1) (by realize_ppt)).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [kdfCPAReduction, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, simulate_run_interpret, OracleCodec.interpret_adapt,
    map_eq_bind_pure_comp, Function.comp_def]
  simp_rw [simulate_functionOracle]

private theorem isOraclePPTOn_hybridCPAHandler [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec (MessagePair M × D × N₂) (Option C)
      (encProd (encMessagePair encM) (encProd encD encN₂)) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hSample : IsPPTOn encUnit encK' fun _ => sampleKey') :
    IsOraclePPTOn
      (encProd encUnit
        (encProd (encExtCPAQuery encM encD encN₁ encN₂)
          (encHybridCPAState encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encHybridCPAState encN₁ encN₂ encK'))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j p.2.1 p.2.2) := by
  have hGuard := computableInPolyTime_cpaGuard (encD := encD)
    (encSt := encHybridCPAState encN₁ encN₂ encK')
    HybridCPAState.ok HybridCPAState.seen hValid hValidN₁ hValidN₂ (by realize_ppt) (by realize_ppt)
  refine (isOraclePPTOn_slotHandler_step pcOut sampleKey' j
    (guard := fun p : Unit × (MessagePair M × D × (N₁ × N₂)) × HybridCPAState N₁ N₂ K' =>
      p.2.2.ok && valid p.2.1.1.msg₀ p.2.1.1.msg₁ && validN₁ p.2.1.2.2.1 &&
        validN₂ p.2.1.2.2.2 && decide ((p.2.1.2.2.1, p.2.1.2.2.2) ∉ p.2.2.seen))
    (slotsOf := fun p => p.2.2.slots) (prefixOf := fun p => p.2.1.2.2.1)
    (queryOf := fun p => (p.2.1.1, p.2.1.2.1, p.2.1.2.2.2))
    (onHit := fun p idx k' =>
      (some (E.encrypt k' (if idx < j then p.2.1.1.msg₁ else p.2.1.1.msg₀)
        p.2.1.2.1 p.2.1.2.2.2), ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen, p.2.2.slots⟩))
    (onSlotQuery := fun p reply =>
      (reply, ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen, p.2.2.slots⟩))
    (onNewQuery := fun p reply =>
      (reply, ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen,
        (p.2.1.2.2.1, none) :: p.2.2.slots⟩))
    (onNewSample := fun p k' =>
      (some (E.encrypt k' (if p.2.2.slots.length < j then p.2.1.1.msg₁ else p.2.1.1.msg₀)
        p.2.1.2.1 p.2.1.2.2.2),
        ⟨true, (p.2.1.2.2.1, p.2.1.2.2.2) :: p.2.2.seen,
          (p.2.1.2.2.1, some k') :: p.2.2.slots⟩))
    (onFail := fun p => (none, ⟨false, p.2.2.seen, p.2.2.slots⟩))
    hGuard (by realize_ppt) (by realize_ppt) (by realize_ppt) hSample
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).of_eq ?_
  rintro ⟨_, ⟨pair, d, n₁, n₂⟩, st⟩
  simp only [hybridCPAHandler, MessagePair.select, Bool.cond_eq_ite, decide_eq_true_eq]
  rfl

/-- **Fixed-parameter strict oracle-PPT certificate for `hybridCPAReduction`**: given
polynomial-time encryption/validity checks, an `IsPPTOn` subkey sampler `sampleKey'`, and word
codecs for the extended-nonce (`pcIn`) and single-user (`pcOut`) CPA oracles, `hybridCPAReduction`
preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_hybridCPAReduction [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (MessagePair M × D × (N₁ × N₂)) (Option C)
      (encExtCPAQuery encM encD encN₁ encN₂) (encSilentOption encC))
    (pcOut : PolyCodec (MessagePair M × D × N₂) (Option C)
      (encProd (encMessagePair encM) (encProd encD encN₂)) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (valid : M → M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hSample : IsPPTOn encUnit encK' fun _ => sampleKey')
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (hybridCPAReduction E valid validN₁ validN₂ sampleKey' j (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_hybridCPAHandler pcOut E valid validN₁ validN₂ sampleKey' j
    hEnc hValid hValidN₁ hValidN₂ hSample
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  obtain ⟨ck, dk, hSampLen⟩ := hSample.length_le
  let kMax : ℕ := ck * ((encUnit ()).length + 1) ^ dk
  let growth (w : List Bool) : ℕ := 16 * (cq * (w.length + 1) ^ dq) + 8 * kMax + 64
  have hRun := run_functionOracle_bounded_growth pcIn hA
    (typed := fun q st => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (hybridCPAHandler E valid validN₁ validN₂ sampleKey' j q st))
    hTyped (⟨true, [], []⟩ : HybridCPAState N₁ N₂ K') (fun _ => True)
    trivial (growth := growth) (by dsimp only [growth]; growth_poly) fun q st _ res hres => by
      refine ⟨trivial, ?_⟩
      rcases q with ⟨pair, d, n₁, n₂⟩
      have hQ := hqLen (pair, d, (n₁, n₂))
      have hN₁ : (encN₁ n₁).length ≤
          cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq := by
        enc_len at hQ ⊢
      have hN₂ : (encN₂ n₂).length ≤
          cq * ((pcIn.codec.encodeQuery (pair, d, (n₁, n₂))).2.length + 1) ^ dq := by
        enc_len at hQ ⊢
      dsimp only [hybridCPAHandler] at hres
      by_cases hcond : (st.ok && valid pair.msg₀ pair.msg₁ && validN₁ n₁ && validN₂ n₂ &&
          decide ((n₁, n₂) ∉ st.seen)) = true
      · simp only [hcond, ↓reduceIte] at hres
        cases hlook : lookupSlot st.slots n₁ with
        | some val =>
          rcases val with ⟨_, _ | _⟩
          · simp only [hlook, OracleCodec.toWord_map, OracleCodec.toWord_query,
              OracleCodec.queryWord, Functor.map_map] at hres
            obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
            enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
          · simp only [hlook, OracleCodec.toWord_pure] at hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
        | none =>
          simp only [hlook] at hres
          by_cases hj : st.slots.length = j
          · simp only [hj, ↓reduceIte, OracleCodec.toWord_map, OracleCodec.toWord_query,
              OracleCodec.queryWord, Functor.map_map] at hres
            obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
            enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
          · simp only [hj, ↓reduceIte, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
              OracleCodec.toWord_pure] at hres
            obtain ⟨k', hk', heq⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure heq
            have hk : (encK' k').length ≤ kMax :=
              hSampLen () k' ((ProbOracleComp.support_sample sampleKey').subset hk')
            enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        enc_len [encHybridCPAState_apply, encSeenNoncePairs, growth]
  refine (hRun.map (f := fun p => p.2.ok && p.1) (by realize_ppt)).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [hybridCPAReduction, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, simulate_run_interpret, OracleCodec.interpret_adapt,
    map_eq_bind_pure_comp, Function.comp_def]
  simp_rw [simulate_functionOracle]

private theorem isOraclePPTOn_kdfIntCtxtHandler [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool) :
    IsOraclePPTOn
      (encProd encUnit
        (encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂))
          (encKdfIntCtxtState encC encD encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encKdfIntCtxtState encC encD encN₁ encN₂ encK'))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfIntCtxtHandler E validMsg validN₁ validN₂ p.2.1 p.2.2) := by
  have hGuard := computableInPolyTime_intCtxtGuard (encD := encD)
    (encSt := encKdfIntCtxtState encC encD encN₁ encN₂ encK')
    KdfIntCtxtState.ok KdfIntCtxtState.seen hValidMsg hValidN₁ hValidN₂
    (by realize_ppt) (by realize_ppt)
  refine (isOraclePPTOn_kdfHandler_step pcOut
    (encOut := encProd (encSilentOption encC) (encKdfIntCtxtState encC encD encN₁ encN₂ encK'))
    (guard := fun p : Unit × NonceCipher.EncQuery M D (N₁ × N₂) × KdfIntCtxtState C D N₁ N₂ K' =>
      p.2.2.ok && validMsg p.2.1.msg && validN₁ p.2.1.nonce.1 && validN₂ p.2.1.nonce.2 &&
        decide ((p.2.1.nonce.1, p.2.1.nonce.2) ∉ p.2.2.seen))
    (cacheOf := fun p => p.2.2.cache) (prefixOf := fun p => p.2.1.nonce.1)
    (onHit := fun p k' =>
      let c := E.encrypt k' p.2.1.msg p.2.1.ad p.2.1.nonce.2
      (some c, ⟨true, (p.2.1.nonce.1, p.2.1.nonce.2) :: p.2.2.seen,
        ⟨c, p.2.1.ad, (p.2.1.nonce.1, p.2.1.nonce.2)⟩ :: p.2.2.log, p.2.2.cache⟩))
    (onMiss := fun p k' =>
      let c := E.encrypt k' p.2.1.msg p.2.1.ad p.2.1.nonce.2
      (some c, ⟨true, (p.2.1.nonce.1, p.2.1.nonce.2) :: p.2.2.seen,
        ⟨c, p.2.1.ad, (p.2.1.nonce.1, p.2.1.nonce.2)⟩ :: p.2.2.log,
        (p.2.1.nonce.1, k') :: p.2.2.cache⟩))
    (onFail := fun p => (none, ⟨false, p.2.2.seen, p.2.2.log, p.2.2.cache⟩))
    hGuard (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt)).of_eq fun ⟨_, _, _⟩ => rfl

private theorem isOraclePPTOn_kdfIntCtxtFinish [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool)
    (hDec : ComputableInPolyTime (fun p : K' × C × D × N₂ => E.decrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encC encD encN₂) (encSilentOption encM))
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool) :
    IsOraclePPTOn
      (encProd (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂)))
        (encKdfIntCtxtState encC encD encN₁ encN₂ encK')) encBool
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfIntCtxtFinish E validN₁ validN₂ p.1 p.2) := by
  let encFP := encProd (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂)))
    (encKdfIntCtxtState encC encD encN₁ encN₂ encK')
  have hSomeBranch := isOraclePPTOn_kdfHandler_step pcOut
    (encIn := encProd encFP (NonceCipher.encForgery encC encD (encProd encN₁ encN₂)))
    (encOut := encBool)
    (guard := fun q =>
      q.1.2.ok && validN₁ q.2.nonce.1 && validN₂ q.2.nonce.2 && decide (q.2 ∉ q.1.2.log))
    (cacheOf := fun q => q.1.2.cache) (prefixOf := fun q => q.2.nonce.1)
    (onHit := fun q k' => (E.decrypt k' q.2.ct q.2.ad q.2.nonce.2).isSome)
    (onMiss := fun q k' => (E.decrypt k' q.2.ct q.2.ad q.2.nonce.2).isSome)
    (onFail := fun _ => false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  refine (IsOraclePPTOn.optionElim (opt := fun p => p.1) (by realize_ppt)
    (onSome := fun p f =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfIntCtxtFinish E validN₁ validN₂ (some f) p.2))
    (by realize_ppt : IsOraclePPTOn (Operation := Unit) encFP encBool fun _ => pure false)
    hSomeBranch).of_eq fun ⟨out, st⟩ => ?_
  cases out <;> simp [Option.elim, kdfIntCtxtFinish, OracleCodec.toWord_pure]

/-- **Fixed-parameter strict oracle-PPT certificate for `kdfIntCtxtReduction`**: given
polynomial-time encryption/decryption/validity checks and word codecs for the extended-nonce
encryption oracle (`pcIn`) and PRF oracle (`pcOut`), `kdfIntCtxtReduction` preserves
`IsOraclePPTOn`. -/
theorem isOraclePPTOn_kdfIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (NonceCipher.EncQuery M D (N₁ × N₂)) (Option C)
      (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂)) (encSilentOption encC))
    (pcOut : PolyCodec N₁ K' encN₁ encK')
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hDec : ComputableInPolyTime (fun p : K' × C × D × N₂ => E.decrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encC encD encN₂) (encSilentOption encM))
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (AWord : FunctionOracleComp Unit (Option (NonceCipher.Forgery C D (N₁ × N₂))))
    (hA : IsOraclePPTOn encUnit
      (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))) fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (kdfIntCtxtReduction E validMsg validN₁ validN₂ (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_kdfIntCtxtHandler pcOut E validMsg validN₁ validN₂
    hEnc hValidMsg hValidN₁ hValidN₂
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  obtain ⟨ck, dk, hkLen⟩ := polyCodec_reply_len_le pcOut
  obtain ⟨ce, de, heLen⟩ := hEnc.polyBounded_length.exists_le
  let inv (st : KdfIntCtxtState C D N₁ N₂ K') : Prop :=
    ∀ p ∈ st.cache, (encK' p.2).length ≤ ck * ((encN₁ p.1).length + 1) ^ dk
  let Q (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let KLen (w : List Bool) : ℕ := ck * (Q w + 1) ^ dk
  let CLen (w : List Bool) : ℕ := ce * (2 * KLen w + 6 * Q w + 8) ^ de
  let growth (w : List Bool) : ℕ := 64 * Q w + 16 * KLen w + 32 * CLen w + 256
  have hRun := run_functionOracle_bounded_growth pcIn hA
    (typed := fun q st => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (kdfIntCtxtHandler E validMsg validN₁ validN₂ q st))
    hTyped (⟨true, [], [], []⟩ : KdfIntCtxtState C D N₁ N₂ K') inv
    (by simp [inv]) (growth := growth) (by dsimp only [growth, CLen, KLen, Q]; growth_poly)
    fun q st hinv res hres => by
      have hQ : (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂) q).length ≤
          Q (pcIn.codec.encodeQuery q).2 := hqLen q
      obtain ⟨_, hD, hN₁, hN₂⟩ := encQuery_component_len_le hQ
      dsimp only [kdfIntCtxtHandler] at hres
      split_ifs at hres
      · cases hlook : st.cache.lookup q.nonce.1 with
        | some k' =>
          simp only [hlook, OracleCodec.toWord_pure] at hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
          obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hlook
          have hk : (encK' k').length ≤ KLen (pcIn.codec.encodeQuery q).2 :=
            (hinv (q.nonce.1, k') (by simp [hlist])).trans
              (Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (Nat.add_le_add_right hN₁ 1) dk))
          have hC : (encC (E.encrypt k' q.msg q.ad q.nonce.2)).length ≤
              CLen (pcIn.codec.encodeQuery q).2 := enc_encrypt_len_le heLen hQ hk
          refine ⟨hinv, ?_⟩
          enc_len
            [encKdfIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply, growth]
        | none =>
          simp only [hlook, OracleCodec.toWord_map, OracleCodec.toWord_query,
            OracleCodec.queryWord, Functor.map_map] at hres
          obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
          set k' := pcOut.decodeReply q.nonce.1 (List.take (pcOut.replyCap q.nonce.1) w)
          have hk0 := hkLen q.nonce.1 w
          have hk : (encK' k').length ≤ KLen (pcIn.codec.encodeQuery q).2 :=
            hk0.trans (Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (by omega) dk))
          have hC : (encC (E.encrypt k' q.msg q.ad q.nonce.2)).length ≤
              CLen (pcIn.codec.encodeQuery q).2 := enc_encrypt_len_le heLen hQ hk
          refine ⟨fun p hp => (List.mem_cons.mp hp).elim (· ▸ hk0) (hinv p), ?_⟩
          enc_len
            [encKdfIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply, growth]
      · simp only [OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        refine ⟨hinv, ?_⟩
        enc_len [encKdfIntCtxtState_apply, encSeenNoncePairs, growth]
  have hFinish := isOraclePPTOn_kdfIntCtxtFinish pcOut E validN₁ validN₂ hDec hValidN₁ hValidN₂
  refine (hRun.bind hFinish).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [kdfIntCtxtReduction, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    simulate_run_interpret, OracleCodec.interpret_adapt]
  simp_rw [simulate_functionOracle]

private def slotIntCtxtReplyUpdate (q : NonceCipher.EncQuery M D (N₁ × N₂))
    (st : SlotIntCtxtState C D N₁ N₂ K') (nextSlots : List (N₁ × Option K')) (reply : Option C) :
    Option C × SlotIntCtxtState C D N₁ N₂ K' :=
  match reply with
  | some c =>
    (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
      ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, nextSlots⟩)
  | none => (none, ⟨false, st.seen, st.log, st.slots⟩)

private def slotIntCtxtEncryptStep (E : NonceCipher K' M D C N₂)
    (q : NonceCipher.EncQuery M D (N₁ × N₂)) (st : SlotIntCtxtState C D N₁ N₂ K')
    (nextSlots : List (N₁ × Option K')) (k' : K') :
    Option C × SlotIntCtxtState C D N₁ N₂ K' :=
  let c := E.encrypt k' q.msg q.ad q.nonce.2
  (some c, ⟨true, (q.nonce.1, q.nonce.2) :: st.seen,
    ⟨c, q.ad, (q.nonce.1, q.nonce.2)⟩ :: st.log, nextSlots⟩)

private theorem isOraclePPTOn_slotIntCtxtHandler [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcOut : PolyCodec (NonceCipher.EncQuery M D N₂) (Option C)
      (NonceCipher.encEncQuery encM encD encN₂) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hSample : IsPPTOn encUnit encK' fun _ => sampleKey') :
    IsOraclePPTOn
      (encProd encUnit
        (encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂))
          (encSlotIntCtxtState encC encD encN₁ encN₂ encK')))
      (encProd (encSilentOption encC) (encSlotIntCtxtState encC encD encN₁ encN₂ encK'))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j p.2.1 p.2.2) := by
  let QSt := NonceCipher.EncQuery M D (N₁ × N₂) × SlotIntCtxtState C D N₁ N₂ K'
  let encQSt := encProd (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂))
    (encSlotIntCtxtState encC encD encN₁ encN₂ encK')
  let encSlots := encList (encProd encN₁ (encSilentOption encK'))
  let encOut := encProd (encSilentOption encC) (encSlotIntCtxtState encC encD encN₁ encN₂ encK')
  have hGuard := computableInPolyTime_intCtxtGuard (encD := encD)
    (encSt := encSlotIntCtxtState encC encD encN₁ encN₂ encK')
    SlotIntCtxtState.ok SlotIntCtxtState.seen hValidMsg hValidN₁ hValidN₂
    (by realize_ppt) (by realize_ppt)
  have hUpd : ComputableInPolyTime
      (fun p : QSt × List (N₁ × Option K') × Option C =>
        slotIntCtxtReplyUpdate p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encQSt (encProd encSlots (encSilentOption encC))) encOut := by
    unfold slotIntCtxtReplyUpdate
    realize_ppt
  have hEncStep : ComputableInPolyTime
      (fun p : QSt × List (N₁ × Option K') × K' =>
        slotIntCtxtEncryptStep E p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encQSt (encProd encSlots encK')) encOut := by
    unfold slotIntCtxtEncryptStep
    realize_ppt
  refine (isOraclePPTOn_slotHandler_step pcOut sampleKey' j
    (guard := fun p : Unit × QSt =>
      p.2.2.ok && validMsg p.2.1.msg && validN₁ p.2.1.nonce.1 && validN₂ p.2.1.nonce.2 &&
        decide ((p.2.1.nonce.1, p.2.1.nonce.2) ∉ p.2.2.seen))
    (slotsOf := fun p => p.2.2.slots) (prefixOf := fun p => p.2.1.nonce.1)
    (queryOf := fun p => ⟨p.2.1.msg, p.2.1.ad, p.2.1.nonce.2⟩)
    (onHit := fun p _ k' => slotIntCtxtEncryptStep E p.2.1 p.2.2 p.2.2.slots k')
    (onSlotQuery := fun p reply => slotIntCtxtReplyUpdate p.2.1 p.2.2 p.2.2.slots reply)
    (onNewQuery := fun p reply =>
      slotIntCtxtReplyUpdate p.2.1 p.2.2 ((p.2.1.nonce.1, none) :: p.2.2.slots) reply)
    (onNewSample := fun p k' =>
      slotIntCtxtEncryptStep E p.2.1 p.2.2 ((p.2.1.nonce.1, some k') :: p.2.2.slots) k')
    (onFail := fun p => (none, ⟨false, p.2.2.seen, p.2.2.log, p.2.2.slots⟩))
    hGuard (by realize_ppt) (by realize_ppt) (by realize_ppt) hSample
    (hEncStep.comp
      (g := fun r : (Unit × QSt) × ℕ × K' => ((r.1.2.1, r.1.2.2), r.1.2.2.slots, r.2.2))
      (by realize_ppt))
    (hUpd.comp
      (g := fun r : (Unit × QSt) × Option C => ((r.1.2.1, r.1.2.2), r.1.2.2.slots, r.2))
      (by realize_ppt))
    (hUpd.comp
      (g := fun r : (Unit × QSt) × Option C =>
        ((r.1.2.1, r.1.2.2), (r.1.2.1.nonce.1, none) :: r.1.2.2.slots, r.2))
      (by realize_ppt))
    (hEncStep.comp
      (g := fun r : (Unit × QSt) × K' =>
        ((r.1.2.1, r.1.2.2), (r.1.2.1.nonce.1, some r.2) :: r.1.2.2.slots, r.2))
      (by realize_ppt))
    (by realize_ppt)).of_eq ?_
  rintro ⟨_, q, st⟩
  rfl

private theorem computableInPolyTime_slotIntCtxtFinish [DecidableEq C] [DecidableEq D]
    [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encD : D ↪ List Bool} {encC : C ↪ List Bool}
    {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (j : ℕ)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool) :
    ComputableInPolyTime
      (fun p : Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K' =>
        slotIntCtxtFinish validN₁ validN₂ j p.1 p.2)
      (encProd (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂)))
        (encSlotIntCtxtState encC encD encN₁ encN₂ encK'))
      (encSilentOption (NonceCipher.encForgery encC encD encN₂)) := by
  have hLookup := computableInPolyTime_lookupSlot (encN₁ := encN₁) (encV := encSilentOption encK')
  let encPP := encProd (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂)))
    (encSlotIntCtxtState encC encD encN₁ encN₂ encK')
  let encPS := encProd encPP (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))
  have hPLook : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) => lookupSlot q.1.2.slots q.2.nonce.1)
      encPS (encSilentOption (encProd encUnary (encSilentOption encK'))) :=
    hLookup.comp
      (g := fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) ×
        SlotIntCtxtState C D N₁ N₂ K') × NonceCipher.Forgery C D (N₁ × N₂) =>
        (q.1.2.slots, q.2.nonce.1))
      (by realize_ppt)
  have hPTidx : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) =>
        (lookupSlot q.1.2.slots q.2.nonce.1).elim q.1.2.slots.length Prod.fst)
      encPS encUnary :=
    ComputableInPolyTime.optionElimWithInput hPLook (by realize_ppt) (by realize_ppt)
  have hPCond : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) =>
        q.1.2.ok && validN₁ q.2.nonce.1 && validN₂ q.2.nonce.2 && decide (q.2 ∉ q.1.2.log) &&
          decide ((lookupSlot q.1.2.slots q.2.nonce.1).elim q.1.2.slots.length Prod.fst = j))
      encPS encBool := by
    realize_ppt
  have hPSome := hPCond.ite
    (by realize_ppt : ComputableInPolyTime
      (fun q : (Option (NonceCipher.Forgery C D (N₁ × N₂)) × SlotIntCtxtState C D N₁ N₂ K') ×
        NonceCipher.Forgery C D (N₁ × N₂) =>
        (some ⟨q.2.ct, q.2.ad, q.2.nonce.2⟩ : Option (NonceCipher.Forgery C D N₂)))
      encPS (encSilentOption (NonceCipher.encForgery encC encD encN₂)))
    (by realize_ppt : ComputableInPolyTime
      (fun _ => (none : Option (NonceCipher.Forgery C D N₂)))
      encPS (encSilentOption (NonceCipher.encForgery encC encD encN₂)))
  refine (ComputableInPolyTime.optionElimWithInput
    (value := fun p : Option (NonceCipher.Forgery C D (N₁ × N₂)) ×
      SlotIntCtxtState C D N₁ N₂ K' => p.1)
    (fallback := fun _ => (none : Option (NonceCipher.Forgery C D N₂)))
    (body := fun p f =>
      if p.2.ok && validN₁ f.nonce.1 && validN₂ f.nonce.2 && decide (f ∉ p.2.log) &&
          decide ((lookupSlot p.2.slots f.nonce.1).elim p.2.slots.length Prod.fst = j) then
        some ⟨f.ct, f.ad, f.nonce.2⟩
      else none)
    (by realize_ppt)
    (by realize_ppt : ComputableInPolyTime
      (fun _ => (none : Option (NonceCipher.Forgery C D N₂)))
      encPP (encSilentOption (NonceCipher.encForgery encC encD encN₂)))
    hPSome).of_enc_eq fun ⟨out, st⟩ => ?_
  cases out with
  | none => rfl
  | some f =>
    dsimp only [slotIntCtxtFinish, Option.elim]
    cases lookupSlot st.slots f.nonce.1 <;> rfl

private theorem slotIntCtxt_reply_growth {encK' : K' ↪ List Bool} {encM : M ↪ List Bool}
    {encD : D ↪ List Bool} {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    {pcOut : PolyCodec (NonceCipher.EncQuery M D N₂) (Option C)
      (NonceCipher.encEncQuery encM encD encN₂) (encSilentOption encC)}
    {cr dr B KMax CMax : ℕ}
    (hrLen : ∀ (q : NonceCipher.EncQuery M D N₂) (w : List Bool),
      (encSilentOption encC (pcOut.decodeReply q (List.take (pcOut.replyCap q) w))).length ≤
        cr * ((NonceCipher.encEncQuery encM encD encN₂ q).length + 1) ^ dr)
    {q : NonceCipher.EncQuery M D (N₁ × N₂)} {st : SlotIntCtxtState C D N₁ N₂ K'}
    (hQ : (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂) q).length ≤ B)
    (hinv : ∀ p ∈ st.slots, ∀ k', p.2 = some k' → (encK' k').length ≤ KMax)
    (pushNone : Bool) (w : List Bool) :
    let nextSlots := if pushNone then (q.nonce.1, none) :: st.slots else st.slots
    let res := slotIntCtxtReplyUpdate q st nextSlots
      (pcOut.decodeReply ⟨q.msg, q.ad, q.nonce.2⟩
        (List.take (pcOut.replyCap ⟨q.msg, q.ad, q.nonce.2⟩) w))
    (∀ p ∈ res.2.slots, ∀ k', p.2 = some k' → (encK' k').length ≤ KMax) ∧
    (encSlotIntCtxtState encC encD encN₁ encN₂ encK' res.2).length ≤
      (encSlotIntCtxtState encC encD encN₁ encN₂ encK' st).length +
        (64 * B + 16 * KMax + 32 * CMax + 32 * (cr * (6 * B + 8) ^ dr) + 256) := by
  obtain ⟨hM, hD, hN₁, hN₂⟩ := encQuery_component_len_le hQ
  dsimp only [slotIntCtxtReplyUpdate]
  cases hdec : pcOut.decodeReply ⟨q.msg, q.ad, q.nonce.2⟩
      (List.take (pcOut.replyCap ⟨q.msg, q.ad, q.nonce.2⟩) w) with
  | none =>
    refine ⟨hinv, ?_⟩
    enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs]
  | some c =>
    have hr := hrLen ⟨q.msg, q.ad, q.nonce.2⟩ w
    rw [hdec] at hr
    have hC : (encC c).length ≤ cr * (6 * B + 8) ^ dr := by
      refine (Nat.le_of_lt (Nat.lt_succ_self _)).trans (hr.trans
        (Nat.mul_le_mul_left cr (Nat.pow_le_pow_left ?_ dr)))
      enc_len [NonceCipher.encEncQuery_apply]
    cases pushNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hinv, ?_⟩
      enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply]
    · simp only [↓reduceIte]
      refine ⟨fun p hp k' hk' => ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | htail
        · cases hk'
        · exact hinv p htail k' hk'
      · enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply]

private theorem slotIntCtxt_step_growth [DecidableEq N₁] [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (NonceCipher.EncQuery M D (N₁ × N₂)) (Option C)
      (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂)) (encSilentOption encC))
    (pcOut : PolyCodec (NonceCipher.EncQuery M D N₂) (Option C)
      (NonceCipher.encEncQuery encM encD encN₂) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    {cq dq cr dr ce de kMax : ℕ}
    (hqLen : ∀ q, (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂) q).length ≤
      cq * ((pcIn.codec.encodeQuery q).2.length + 1) ^ dq)
    (hrLen : ∀ (q : NonceCipher.EncQuery M D N₂) (w : List Bool),
      (encSilentOption encC (pcOut.decodeReply q (List.take (pcOut.replyCap q) w))).length ≤
        cr * ((NonceCipher.encEncQuery encM encD encN₂ q).length + 1) ^ dr)
    (heLen : ∀ p : K' × M × D × N₂,
      (encC (E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)).length ≤
        ce * ((encNonceCipherInput encK' encM encD encN₂ p).length + 1) ^ de)
    (hSampLen : ∀ k' ∈ (ProbComp.eval sampleKey').support, (encK' k').length ≤ kMax)
    (q : NonceCipher.EncQuery M D (N₁ × N₂)) (st : SlotIntCtxtState C D N₁ N₂ K')
    (hinv : ∀ p ∈ st.slots, ∀ k', p.2 = some k' → (encK' k').length ≤ kMax)
    {res : Option C × SlotIntCtxtState C D N₁ N₂ K'}
    (hres : res ∈ OracleComp.support (pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (slotIntCtxtHandler E validMsg validN₁ validN₂ sampleKey' j q st))) :
    let Qw := cq * ((pcIn.codec.encodeQuery q).2.length + 1) ^ dq
    let CLw := ce * (2 * kMax + 6 * Qw + 8) ^ de
    let RLw := cr * (6 * Qw + 8) ^ dr
    (∀ p ∈ res.2.slots, ∀ k', p.2 = some k' → (encK' k').length ≤ kMax) ∧
    (encSlotIntCtxtState encC encD encN₁ encN₂ encK' res.2).length ≤
      (encSlotIntCtxtState encC encD encN₁ encN₂ encK' st).length +
        (64 * Qw + 16 * kMax + 32 * CLw + 32 * RLw + 256) := by
  obtain ⟨_, hD, hN₁, hN₂⟩ := encQuery_component_len_le (hqLen q)
  dsimp only [slotIntCtxtHandler] at hres
  by_cases hcond : (st.ok && validMsg q.msg && validN₁ q.nonce.1 && validN₂ q.nonce.2 &&
      decide ((q.nonce.1, q.nonce.2) ∉ st.seen)) = true
  · simp only [hcond, ↓reduceIte] at hres
    cases hlook : lookupSlot st.slots q.nonce.1 with
    | some val =>
      rcases val with ⟨_, _ | k'⟩
      · simp only [hlook, OracleCodec.toWord_map, OracleCodec.toWord_query,
          OracleCodec.queryWord, Functor.map_map] at hres
        obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
        exact slotIntCtxt_reply_growth hrLen (hqLen q) hinv false w
      · simp only [hlook, OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        have hl : st.slots.lookup q.nonce.1 = some (some k') := by
          rw [← lookupSlot_snd_eq_lookup, hlook]
          rfl
        obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hl
        have hk := hinv (q.nonce.1, some k') (by simp [hlist]) k' rfl
        have hC := enc_encrypt_len_le heLen (hqLen q) hk
        refine ⟨hinv, ?_⟩
        enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply]
    | none =>
      simp only [hlook] at hres
      by_cases hj : st.slots.length = j
      · simp only [hj, ↓reduceIte, OracleCodec.toWord_map, OracleCodec.toWord_query,
          OracleCodec.queryWord, Functor.map_map] at hres
        obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
        exact slotIntCtxt_reply_growth hrLen (hqLen q) hinv true w
      · simp only [hj, ↓reduceIte, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
          OracleCodec.toWord_pure] at hres
        obtain ⟨k', hk', heq⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure heq
        have hk : (encK' k').length ≤ kMax :=
          hSampLen k' ((ProbOracleComp.support_sample sampleKey').subset hk')
        have hC := enc_encrypt_len_le heLen (hqLen q) hk
        refine ⟨fun p hp k'' hk'' => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | htail
          · cases hk''
            exact hk
          · exact hinv p htail k'' hk''
        · enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs, NonceCipher.encForgery_apply]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    refine ⟨hinv, ?_⟩
    enc_len [encSlotIntCtxtState_apply, encSeenNoncePairs]

/-- **Fixed-parameter strict oracle-PPT certificate for `slotIntCtxtReduction`**: given
polynomial-time encryption/validity checks, an `IsPPTOn` subkey sampler `sampleKey'`, and word
codecs for the extended-nonce (`pcIn`) and single-user (`pcOut`) encryption oracles,
`slotIntCtxtReduction` preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_slotIntCtxtReduction [DecidableEq C] [DecidableEq D] [DecidableEq N₁]
    [DecidableEq N₂]
    {encK' : K' ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN₁ : N₁ ↪ List Bool} {encN₂ : N₂ ↪ List Bool}
    (pcIn : PolyCodec (NonceCipher.EncQuery M D (N₁ × N₂)) (Option C)
      (NonceCipher.encEncQuery encM encD (encProd encN₁ encN₂)) (encSilentOption encC))
    (pcOut : PolyCodec (NonceCipher.EncQuery M D N₂) (Option C)
      (NonceCipher.encEncQuery encM encD encN₂) (encSilentOption encC))
    (E : NonceCipher K' M D C N₂) (validMsg : M → Bool) (validN₁ : N₁ → Bool)
    (validN₂ : N₂ → Bool) (sampleKey' : ProbComp K') (j : ℕ)
    (hEnc : ComputableInPolyTime (fun p : K' × M × D × N₂ => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK' encM encD encN₂) encC)
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN₁ : ComputableInPolyTime validN₁ encN₁ encBool)
    (hValidN₂ : ComputableInPolyTime validN₂ encN₂ encBool)
    (hSample : IsPPTOn encUnit encK' fun _ => sampleKey')
    (AWord : FunctionOracleComp Unit (Option (NonceCipher.Forgery C D (N₁ × N₂))))
    (hA : IsOraclePPTOn encUnit
      (encSilentOption (NonceCipher.encForgery encC encD (encProd encN₁ encN₂))) fun _ => AWord) :
    IsOraclePPTOn encUnit (encSilentOption (NonceCipher.encForgery encC encD encN₂)) fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (slotIntCtxtReduction E validMsg validN₁ validN₂ sampleKey' j
          (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_slotIntCtxtHandler pcOut E validMsg validN₁ validN₂ sampleKey' j
    hEnc hValidMsg hValidN₁ hValidN₂ hSample
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  obtain ⟨cr, dr, hrLen⟩ := polyCodec_reply_len_le pcOut
  obtain ⟨ck, dk, hSampLen⟩ := hSample.length_le
  obtain ⟨ce, de, heLen⟩ := hEnc.polyBounded_length.exists_le
  let kMax : ℕ := ck * ((encUnit ()).length + 1) ^ dk
  let inv (st : SlotIntCtxtState C D N₁ N₂ K') : Prop :=
    ∀ p ∈ st.slots, ∀ k', p.2 = some k' → (encK' k').length ≤ kMax
  let Q (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let CLen (w : List Bool) : ℕ := ce * (2 * kMax + 6 * Q w + 8) ^ de
  let RLen (w : List Bool) : ℕ := cr * (6 * Q w + 8) ^ dr
  let growth (w : List Bool) : ℕ := 64 * Q w + 16 * kMax + 32 * CLen w + 32 * RLen w + 256
  have hRun := run_functionOracle_bounded_growth pcIn hA hTyped
    (⟨true, [], [], []⟩ : SlotIntCtxtState C D N₁ N₂ K') inv
    (by simp [inv]) (growth := growth) (by dsimp only [growth, CLen, RLen, Q]; growth_poly)
    fun q st hinv res hres =>
      slotIntCtxt_step_growth pcIn pcOut E validMsg validN₁ validN₂ sampleKey' j
        hqLen hrLen heLen (hSampLen ()) q st hinv hres
  have hPost := computableInPolyTime_slotIntCtxtFinish (encK' := encK') (encD := encD)
    (encC := encC) (encN₁ := encN₁) (encN₂ := encN₂) validN₁ validN₂ j hValidN₁ hValidN₂
  refine (hRun.map hPost).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [slotIntCtxtReduction, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, simulate_run_interpret, OracleCodec.interpret_adapt,
    map_eq_bind_pure_comp, Function.comp_def]
  simp_rw [simulate_functionOracle]

end ReductionPPT

section SharedWordAdapters

variable {C D N : Type}

/-- Polynomial-time encoding of `NonceCipher.IntCtxtState`. -/
private enc_structure encNonceCipherIntCtxtState (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encN : N ↪ List Bool) : NonceCipher.IntCtxtState C D N where
  ok : encBool, seen : (encList encN), log : (encList (NonceCipher.encForgery encC encD encN))

/-- `ProbOracleComp.simulate` commutes past a stateless `OracleCodec.functionOracle`. -/
theorem simulate_stateless_functionOracle {Q₁ Q₂ Q₃ R₁ : Type}
    {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (c : OracleCodec Unit Q₁ fun _ => R₁)
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (h : Q₁ → ProbOracleComp spec₂ R₁) (req : Unit × List Bool) :
    ProbOracleComp.simulate sim (c.functionOracle (m := ProbOracleComp spec₂) h req) =
      c.functionOracle (m := ProbOracleComp spec₃) (fun q => ProbOracleComp.simulate sim (h q))
        req := by
  unfold OracleCodec.functionOracle
  cases c.decodeQuery req with
  | none => rfl
  | some q => exact ProbOracleComp.simulate_map sim (c.encodeReply q) (h q)

/-- Stateless word-level oracle adapter preservation: preprocessing input `a` with `prepare` and
simulating a typed oracle `typed a` lowered via `pcIn`/`pcOut` preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_toWord_simulate_adapt
    {Q₁ R₁ Q₂ R₂ α β Caller : Type}
    {encQ₁ : Q₁ ↪ List Bool} {encR₁ : R₁ ↪ List Bool}
    {encQ₂ : Q₂ ↪ List Bool} {encR₂ : R₂ ↪ List Bool}
    {encSrc : α ↪ List Bool} {encCaller : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    (pcIn : PolyCodec Q₁ R₁ encQ₁ encR₁)
    (pcOut : PolyCodec Q₂ R₂ encQ₂ encR₂)
    {AWord : α → FunctionOracleComp Unit β}
    (hA : IsOraclePPTOn encSrc encOut AWord)
    {prepare : Caller → α}
    (hPrepare : ComputableInPolyTime prepare encCaller encSrc)
    {typed : Caller → Q₁ → ProbOracleComp (fun _ : Q₂ => R₂) R₁}
    (hTyped : IsOraclePPTOn (encProd encCaller encQ₁) encR₁
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (typed p.1 p.2)) :
    IsOraclePPTOn encCaller encOut fun a =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (ProbOracleComp.simulate (typed a) (pcIn.codec.adapt (AWord (prepare a)))) := by
  have hDecQ := pcIn.hDecodeQuery
  have hEncR := pcIn.hEncodeReply
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encCaller (encFinEnum Unit)) encBits
      (fun p => pcIn.codec.functionOracle
        (fun q => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (typed p.1 q)) p.2) := by
    refine (by realize_ppt [encStatelessHandlerCall] :
      IsOraclePPTOn (encStatelessHandlerCall encCaller (encFinEnum Unit)) encBits
        (fun p =>
          if (pcIn.codec.decodeQuery p.2).isSome then
            let q := (pcIn.codec.decodeQuery p.2).getD pcIn.defaultQuery
            pcIn.codec.encodeReply q <$>
              pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (typed p.1 q)
          else pure [])).of_eq fun ⟨a, req⟩ => ?_
    unfold OracleCodec.functionOracle
    cases pcIn.codec.decodeQuery req <;> simp
  refine (hA.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit)
    (handler := fun a req => pcIn.codec.functionOracle
      (fun q => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (typed a q)) req)
    hPrepare hHandler).of_eq fun a => ?_
  simp only [OracleCodec.toWord, OracleCodec.adapt, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h (AWord (prepare a))) (funext fun req => ?_)
  rw [simulate_stateless_functionOracle]
  simp only [OracleCodec.functionOracle]
  cases pcIn.codec.decodeQuery req with
  | none => rfl
  | some q => simp only [ProbOracleComp.simulate_query]

/-- Closed stateful word-oracle handler certificate: wrapping a PPT stateful typed oracle `typed`
with `PolyCodec.codec.functionOracle` yields an `IsPPTOn` closed handler. -/
theorem isPPTOn_functionOracle_closed
    {Q R Caller State : Type}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    {encCaller : Caller ↪ List Bool} {encSt : State ↪ List Bool}
    (pc : PolyCodec Q R encQ encR)
    {typed : Caller → Q → StateT State ProbComp R}
    (hTyped : IsPPTOn (encProd encCaller (encProd encQ encSt)) (encProd encR encSt)
      fun p => typed p.1 p.2.1 p.2.2) :
    IsPPTOn (encHandlerCall encCaller (encFinEnum Unit) encSt) (encProd encBits encSt)
      (fun ⟨a, req, st⟩ => pc.codec.functionOracle (typed a) req st) := by
  have hLift : IsOraclePPTOn (Operation := Empty)
      (encProd encCaller (encProd encQ encSt)) (encProd encR encSt)
      (fun p => ProbOracleComp.sample (typed p.1 p.2.1 p.2.2)) :=
    hTyped.isOraclePPTOn
  have hOpen := IsOraclePPTOn.functionOracle_state (External := Empty)
    (opEncoding := encFinEnum Unit)
    (typed := fun a q st => ProbOracleComp.sample (typed a q st))
    pc.codec pc.defaultQuery pc.hDecodeQuery pc.hEncodeReply hLift
  refine (hOpen.congr fun ⟨a, req, st⟩ _ _ _ => ?_).isPPTOn
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  dsimp only [OracleCodec.functionOracle]
  cases pc.codec.decodeQuery req with
  | none =>
    change (pure ([], st) : FunctionOracleComp Empty (List Bool × State)) =
      ProbOracleComp.sample (pure ([], st))
    exact (ProbOracleComp.sample_pure ([], st)).symm
  | some q =>
    let hEmpty : StateT State (FunctionOracleComp Empty) R :=
      fun s => ProbOracleComp.sample (typed a q s)
    change (pc.codec.encodeReply q <$> hEmpty).run st =
      ProbOracleComp.sample ((pc.codec.encodeReply q <$> typed a q).run st)
    rw [StateT.run_map, StateT.run_map, ProbOracleComp.sample_map]
    rfl

/-- Strict-PPT certificate for running a single-user `NonceCipher.cpaExperiment` with a key derived
from `a : Caller` against a `PolyCodec`-adapted `IsOraclePPTOn` adversary. -/
theorem isPPTOn_nonceCipher_cpaExperiment
    {K M D C N α Caller : Type} [DecidableEq N]
    {encK : K ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN : N ↪ List Bool}
    {encSrc : α ↪ List Bool} {encCaller : Caller ↪ List Bool}
    (pc : PolyCodec (MessagePair M × D × N) (Option C)
      (encSingleCPAQuery encM encD encN) (encSilentOption encC))
    (E : NonceCipher K M D C N) (valid : M → M → Bool) (validN : N → Bool) (bit : Bool)
    (hEnc : ComputableInPolyTime (fun p : K × M × D × N => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK encM encD encN) encC)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN : ComputableInPolyTime validN encN encBool)
    {keyOf : Caller → K} (hKey : ComputableInPolyTime keyOf encCaller encK)
    {prepare : Caller → α} (hPrepare : ComputableInPolyTime prepare encCaller encSrc)
    {AWord : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn encSrc encBool AWord) :
    IsPPTOn encCaller encBool fun a =>
      E.cpaExperiment (pure (keyOf a)) valid validN (pc.codec.adapt (AWord (prepare a))) bit := by
  have hTyped : IsPPTOn
      (encProd encCaller
        (encProd (encSingleCPAQuery encM encD encN) (encProd encBool (encList encN))))
      (encProd (encSilentOption encC) (encProd encBool (encList encN)))
      (fun p => E.cpaOracle valid validN (keyOf p.1) bit p.2.1 p.2.2) := by
    cases bit <;>
    · unfold NonceCipher.cpaOracle MessagePair.select
      dsimp only [cond]
      realize_ppt
  have hHandler := isPPTOn_functionOracle_closed
    (typed := fun a => E.cpaOracle valid validN (keyOf a) bit) pc hTyped
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pc
  let Q (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let growth (_ : Caller) (w : List Bool) : ℕ := 2 * Q w + 8
  have hRun := hA.run_interpret_preprocess_of_bounded_growth
    (input := encCaller) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encProd encBool (encList encN))
    (handler := fun a req st => pc.codec.functionOracle (E.cpaOracle valid validN (keyOf a) bit)
      req st)
    hPrepare hHandler (.const (true, [])) (fun _ _ => True) (fun _ => trivial)
    (growth := growth) (by dsimp only [growth, Q]; growth_poly)
    fun a req st _ res hres => by
      refine ⟨trivial, ?_⟩
      unfold OracleCodec.functionOracle at hres
      cases hd : pc.codec.decodeQuery req with
      | none =>
        simp only [hd] at hres
        change res ∈ (ProbComp.eval (pure ([], st))).support at hres
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        subst hres
        exact Nat.le_add_right _ _
      | some q =>
        simp only [hd] at hres
        change res ∈ (ProbComp.eval ((pc.codec.encodeReply q <$>
          E.cpaOracle valid validN (keyOf a) bit q).run st)).support at hres
        rw [StateT.run_map, ProbComp.eval_map] at hres
        obtain ⟨raw, hraw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres
        have hreq := (pc.codec.decodeQuery_eq_some_iff req q).mp hd
        rcases q with ⟨pair, d, nonce⟩
        have hQ : (encSingleCPAQuery encM encD encN (pair, d, nonce)).length ≤ Q req.2 :=
          hreq ▸ hqLen (pair, d, nonce)
        have hN : (encN nonce).length ≤ Q req.2 := by enc_len [encSingleCPAQuery] at hQ ⊢
        rcases st with ⟨ok, seen⟩
        dsimp only [StateT.run, NonceCipher.cpaOracle] at hraw
        split_ifs at hraw <;>
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hraw
          subst hraw
          enc_len [growth]
  refine (hRun.map (f := fun p : Bool × Bool × List N => p.2.1 && p.1) (by realize_ppt)).congr
    fun a => ?_
  simp only [NonceCipher.cpaExperiment, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    ProbComp.eval_map, OracleCodec.interpret_adapt]
  rfl

private theorem nonceCipher_intCtxt_step_growth
    {K M D C N Caller : Type} [DecidableEq N]
    {encK : K ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN : N ↪ List Bool} {encCaller : Caller ↪ List Bool}
    (pc : PolyCodec (NonceCipher.EncQuery M D N) (Option C)
      (NonceCipher.encEncQuery encM encD encN) (encSilentOption encC))
    (E : NonceCipher K M D C N) (validMsg : M → Bool) (validN : N → Bool)
    {keyOf : Caller → K} {cq dq ck dk ce de : ℕ}
    (hqLen : ∀ q, (NonceCipher.encEncQuery encM encD encN q).length ≤
      cq * ((pc.codec.encodeQuery q).2.length + 1) ^ dq)
    (hkLen : ∀ a, (encK (keyOf a)).length ≤ ck * ((encCaller a).length + 1) ^ dk)
    (heLen : ∀ p : K × M × D × N, (encC (E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)).length ≤
      ce * ((encNonceCipherInput encK encM encD encN p).length + 1) ^ de)
    (a : Caller) (req : Unit × List Bool) (st : NonceCipher.IntCtxtState C D N)
    (res : List Bool × NonceCipher.IntCtxtState C D N)
    (hres : res ∈ (ProbComp.eval (pc.codec.functionOracle
      (E.intCtxtOracle validMsg validN (keyOf a)) req st)).support) :
    let Q := cq * (req.2.length + 1) ^ dq
    let KLen := ck * ((encCaller a).length + 1) ^ dk
    let CLen := ce * (2 * KLen + 6 * Q + 8) ^ de
    (encNonceCipherIntCtxtState encC encD encN res.2).length ≤
      (encNonceCipherIntCtxtState encC encD encN st).length + (64 * Q + 16 * CLen + 64) := by
  intro Q KLen CLen
  unfold OracleCodec.functionOracle at hres
  cases hd : pc.codec.decodeQuery req with
  | none =>
    simp only [hd] at hres
    change res ∈ (ProbComp.eval (pure ([], st))).support at hres
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    exact Nat.le_add_right _ _
  | some q =>
    simp only [hd] at hres
    change res ∈ (ProbComp.eval ((pc.codec.encodeReply q <$>
      E.intCtxtOracle validMsg validN (keyOf a) q).run st)).support at hres
    rw [StateT.run_map, ProbComp.eval_map] at hres
    obtain ⟨raw, hraw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres
    have hreq := (pc.codec.decodeQuery_eq_some_iff req q).mp hd
    have hQ : (NonceCipher.encEncQuery encM encD encN q).length ≤ Q := by
      dsimp only [Q]
      rw [← hreq]
      exact hqLen q
    have hM : (encM q.msg).length ≤ Q := by enc_len [NonceCipher.encEncQuery_apply] at hQ ⊢
    have hD : (encD q.ad).length ≤ Q := by enc_len [NonceCipher.encEncQuery_apply] at hQ ⊢
    have hN : (encN q.nonce).length ≤ Q := by enc_len [NonceCipher.encEncQuery_apply] at hQ ⊢
    have hK : (encK (keyOf a)).length ≤ KLen := hkLen a
    have hC : (encC (E.encrypt (keyOf a) q.msg q.ad q.nonce)).length ≤ CLen :=
      (heLen (keyOf a, q.msg, q.ad, q.nonce)).trans
        (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by enc_len) de))
    dsimp only [StateT.run, NonceCipher.intCtxtOracle] at hraw
    split_ifs at hraw <;>
    · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hraw
      subst hraw
      enc_len [encNonceCipherIntCtxtState_apply, NonceCipher.encForgery_apply]

/-- Strict-PPT certificate for running a single-user `NonceCipher.intCtxtExperiment` with a key
derived from `a : Caller` against a `PolyCodec`-adapted `IsOraclePPTOn` adversary. -/
theorem isPPTOn_nonceCipher_intCtxtExperiment
    {K M D C N α Caller : Type} [DecidableEq C] [DecidableEq D] [DecidableEq N]
    {encK : K ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN : N ↪ List Bool}
    {encSrc : α ↪ List Bool} {encCaller : Caller ↪ List Bool}
    (pc : PolyCodec (NonceCipher.EncQuery M D N) (Option C)
      (NonceCipher.encEncQuery encM encD encN) (encSilentOption encC))
    (E : NonceCipher K M D C N) (validMsg : M → Bool) (validN : N → Bool)
    (hEnc : ComputableInPolyTime (fun p : K × M × D × N => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK encM encD encN) encC)
    (hDec : ComputableInPolyTime (fun p : K × C × D × N => E.decrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK encC encD encN) (encSilentOption encM))
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN : ComputableInPolyTime validN encN encBool)
    {keyOf : Caller → K} (hKey : ComputableInPolyTime keyOf encCaller encK)
    {prepare : Caller → α} (hPrepare : ComputableInPolyTime prepare encCaller encSrc)
    {AWord : α → FunctionOracleComp Unit (Option (NonceCipher.Forgery C D N))}
    (hA : IsOraclePPTOn encSrc (encOptForgery encC encD encN) AWord) :
    IsPPTOn encCaller encBool fun a =>
      E.intCtxtExperiment (pure (keyOf a)) validMsg validN
        (pc.codec.adapt (AWord (prepare a))) := by
  have hTyped : IsPPTOn
      (encProd encCaller
        (encProd (NonceCipher.encEncQuery encM encD encN)
          (encNonceCipherIntCtxtState encC encD encN)))
      (encProd (encSilentOption encC) (encNonceCipherIntCtxtState encC encD encN))
      (fun p => E.intCtxtOracle validMsg validN (keyOf p.1) p.2.1 p.2.2) := by
    unfold NonceCipher.intCtxtOracle
    realize_ppt
  have hHandler := isPPTOn_functionOracle_closed
    (typed := fun a => E.intCtxtOracle validMsg validN (keyOf a)) pc hTyped
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pc
  obtain ⟨ck, dk, hkLen⟩ := hKey.polyBounded_length.exists_le
  obtain ⟨ce, de, heLen⟩ := hEnc.polyBounded_length.exists_le
  let Q (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let KLen (a : Caller) : ℕ := ck * ((encCaller a).length + 1) ^ dk
  let CLen (a : Caller) (w : List Bool) : ℕ := ce * (2 * KLen a + 6 * Q w + 8) ^ de
  let growth (a : Caller) (w : List Bool) : ℕ := 64 * Q w + 16 * CLen a w + 64
  have hRun := hA.run_interpret_preprocess_of_bounded_growth
    (input := encCaller) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encNonceCipherIntCtxtState encC encD encN)
    (handler := fun a req st => pc.codec.functionOracle
      (E.intCtxtOracle validMsg validN (keyOf a)) req st)
    hPrepare hHandler (.const ⟨true, [], []⟩) (fun _ _ => True) (fun _ => trivial)
    (growth := growth) (by dsimp only [growth, CLen, KLen, Q]; growth_poly)
    fun a req st _ res hres =>
      ⟨trivial, nonceCipher_intCtxt_step_growth pc E validMsg validN hqLen hkLen heLen a req st
        res hres⟩
  have hWins : ComputableInPolyTime
      (fun p : Caller × Option (NonceCipher.Forgery C D N) × NonceCipher.IntCtxtState C D N =>
        E.intCtxtWins validN (keyOf p.1) p.2.1 p.2.2)
      (encProd encCaller
        (encProd (encOptForgery encC encD encN) (encNonceCipherIntCtxtState encC encD encN)))
      encBool := by
    unfold NonceCipher.intCtxtWins
    realize_ppt
  refine (hRun.map_with (f := fun a p => E.intCtxtWins validN (keyOf a) p.1 p.2) hWins).congr
    fun a => ?_
  simp only [NonceCipher.intCtxtExperiment, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    ProbComp.eval_map, OracleCodec.interpret_adapt]
  rfl

end SharedWordAdapters

end Protocols.AEAD

end Cslib.Crypto
