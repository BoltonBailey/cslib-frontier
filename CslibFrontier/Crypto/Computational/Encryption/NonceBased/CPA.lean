/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.Codec

/-!
# Nonce-based chosen-plaintext security, canonical codecs, and length bounds

This module builds chosen-plaintext security, canonical word encodings/codecs, and length-bound
predicates on top of the zero-dependency typed core `NonceBased.Basic`:

* Unlike `symmetricCPAGameOn` / `SymmetricINDCPAOn` (`SymmetricCPA.lean`) and
  `SymmetricCipher.cpaGame` / `SymmetricCipher.INDCPA` (`Authenticated.lean`), which model
  randomized encryption without nonces (where multi-query CPA security requires ciphertext
  expansion, `SymmetricCipher.not_indcpa_of_ciphertext_length_eq`), a `NonceCipher` is
  deterministic and relies on nonce uniqueness across encryption queries to achieve CPA security
  with zero ciphertext expansion.
* Attack Game 5.3 ([BonehShoup2023], Section 5.5, printed p. 202) and its associated-data
  extension (Section 9.5, Definition 9.7, printed p. 378) restrict encryption queries to
  equal-length message pairs in `M` and pairwise distinct nonces `N_i ∈ N \ {N_1, …, N_{i-1}}`. To
  totalize this game for arbitrary adversaries without partial oracles or `[Inhabited C]`, the
  typed left-or-right CPA experiment `NonceCipher.cpaExperiment` maintains
  `(ok, seen) : Bool × List N`, starting from `(true, [])`:
  - While `ok = true`, on a query `(pair, d, nonce)` whose message pair satisfies
    `valid pair.msg₀ pair.msg₁ = true` and whose nonce satisfies `validNonce nonce = true` and
    `nonce ∉ seen`, the challenger records `nonce :: seen` and returns
    `some (E.encrypt k (pair.select b) d nonce)`.
  - On any query with an inadmissible message pair, an invalid nonce, or a repeated nonce (or once
    `ok = false`), the challenger sets `ok := false` and returns `none` without invoking
    `E.encrypt`.
  - When the adversary halts with `guess : Bool`, the experiment outputs `ok && guess`.
* `NonceCipher.INDCPA` defines asymptotic uniform chosen-plaintext security at `D = Unit` over bit
  words (`List Bool`), adapting `IsOraclePPT encBool` distinguishers through the fixed canonical
  word codec `NonceCipher.unitCPACodec`, which encodes `(pair, (), nonce)` as
  `delimit pair.msg₀ ++ delimit pair.msg₁ ++ nonce` and encodes optional ciphertext replies via
  `encSilentOption encBits`. `NonceCipher.INDCPAAD` extends this to arbitrary associated data
  `D = List Bool` via `NonceCipher.adCPACodec`. Fixing all word codecs avoids free codec parameters
  whose padding could make runtime budgets vacuous.

## Main definitions

* `Cslib.Crypto.NonceCipher.cpaOracle`, `Cslib.Crypto.NonceCipher.cpaExperiment`: stateful
  left-or-right CPA challenger and experiment.
* `Cslib.Crypto.NonceCipher.decodeFramed`, `Cslib.Crypto.NonceCipher.encEncQuery`,
  `Cslib.Crypto.NonceCipher.encForgery`, `Cslib.Crypto.NonceCipher.decodeEncQuery`,
  `Cslib.Crypto.NonceCipher.decodeDecQuery`, `Cslib.Crypto.NonceCipher.encValidPairInput`:
  canonical word encodings and total parsers for structured AEAD queries.
* `Cslib.Crypto.NonceCipher.unitCPACodec`, `Cslib.Crypto.NonceCipher.adCPACodec`,
  `Cslib.Crypto.NonceCipher.encQueryCodec`, `Cslib.Crypto.NonceCipher.intCtxtTwoChannelCodec`,
  `Cslib.Crypto.NonceCipher.aeadTwoChannelCodec`: parameter-free canonical word codecs for
  single- and two-channel nonce-based AEAD games.
* `Cslib.Crypto.NonceCipher.CiphertextLengthLE`, `Cslib.Crypto.NonceCipher.DecryptionLengthLE`:
  ciphertext- and decryption-length bounds on supported keys.
* `Cslib.Crypto.NonceCipher.INDCPA`, `Cslib.Crypto.NonceCipher.INDCPAAD`: asymptotic uniform CPA
  security without and with associated data.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (Attack Game 5.3, Definition 5.3, and equation (5.30), printed pp. 201–202) and
  Section 9.5 (Definition 9.7, printed p. 378).
-/

public section

namespace Cslib.Crypto.NonceCipher

open Probability Turing.MultiTapeTM

section Typed

variable {K M D C N : Type}

/-- Stateful left-or-right challenge oracle for `NonceCipher.cpaExperiment`, totalizing the
equal-length and unique-nonce query rules of [BonehShoup2023], Section 5.5, Attack Game 5.3
(printed p. 202) and Section 9.5, Definition 9.7 (printed p. 378). On state `(ok, seen)`:
* if `ok`, `valid pair.msg₀ pair.msg₁`, `validNonce nonce`, and `decide (nonce ∉ seen)` hold,
  record `nonce :: seen` and return `some (E.encrypt k (pair.select b) d nonce)`;
* otherwise set `ok := false` and return `none` without invoking `E.encrypt`. -/
@[expose]
def cpaOracle [DecidableEq N] (E : NonceCipher K M D C N)
    (valid : M → M → Bool) (validNonce : N → Bool) (k : K) (b : Bool)
    (query : MessagePair M × D × N) : StateT (Bool × List N) ProbComp (Option C)
  | (ok, seen) =>
    let (pair, d, nonce) := query
    if ok && valid pair.msg₀ pair.msg₁ && validNonce nonce && decide (nonce ∉ seen) then
      pure (some (E.encrypt k (pair.select b) d nonce), (true, nonce :: seen))
    else
      pure (none, (false, seen))

/-- Typed left-or-right chosen-plaintext experiment for a nonce-based cipher, totalizing
[BonehShoup2023], Section 5.5, Attack Game 5.3 (printed p. 202) and Section 9.5, Definition 9.7
(printed p. 378). Sample `k ← sampleKey`, run `adversary` from initial state `(true, [])` against
`E.cpaOracle valid validNonce k b`, and output `ok && guess` from the final `(guess, ok, seen)`.

For admissible, nonce-respecting executions, `ok` remains `true` and every query returns
`some (E.encrypt k (pair.select b) d nonce)`. Any execution submitting an inadmissible pair, an
invalid nonce, or a repeated nonce sets `ok := false` independently of `b`, never calls
`E.encrypt` outside its valid domain, requires no `[Inhabited C]`, and outputs `false` for both
challenge bits `b = false` and `b = true`, contributing zero distinguishing advantage. -/
@[expose]
noncomputable def cpaExperiment [DecidableEq N] (E : NonceCipher K M D C N)
    (sampleKey : ProbComp K) (valid : M → M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : MessagePair M × D × N => Option C) Bool)
    (b : Bool) : ProbComp Bool := do
  let k ← sampleKey
  let (guess, ok, _) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.cpaOracle valid validNonce k b))
      adversary).run (true, [])
  return (ok && guess)

/-- Output distribution of `NonceCipher.cpaExperiment` via `ProbOracleComp.runWith`. -/
theorem eval_cpaExperiment [DecidableEq N] (E : NonceCipher K M D C N)
    (sampleKey : ProbComp K) (valid : M → M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : MessagePair M × D × N => Option C) Bool)
    (b : Bool) :
    ProbComp.eval (E.cpaExperiment sampleKey valid validNonce adversary b) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q state => ProbComp.eval (E.cpaOracle valid validNonce k b q state))
          adversary (true, [])).map fun (guess, ok, _) => ok && guess := by
  simp only [cpaExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

end Typed

/-! ### Canonical word encodings, codecs, and length bounds -/

/-- Parse one framed prefix `delimit w` from `v`, returning `some (w, u)` when `delimit w ++ u = v`
and `none` when `v` does not begin with a complete frame. -/
@[expose]
def decodeFramed (v : List Bool) : Option (List Bool × List Bool) :=
  let w := undelimit v
  let u := dropDelimited v
  if delimit w ++ u == v then some (w, u) else none

/-- `decodeFramed` succeeds with `(w, u)` if and only if `delimit w ++ u = v`. -/
@[simp, scoped grind =]
theorem decodeFramed_eq_some_iff (v w u : List Bool) :
    decodeFramed v = some (w, u) ↔ delimit w ++ u = v := by
  simp only [decodeFramed, Option.ite_none_right_eq_some, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨hv, rfl, rfl⟩
    exact hv
  · rintro rfl
    simp

/-- `decodeFramed` on a framed prefix `delimit w ++ u` recovers `some (w, u)`. -/
@[simp, scoped grind =]
theorem decodeFramed_delimit_append (w u : List Bool) :
    decodeFramed (delimit w ++ u) = some (w, u) :=
  (decodeFramed_eq_some_iff _ _ _).mpr rfl

/-- Truncating `encSilentOption encBits (some w)` to `k + 1` bits is a no-op whenever
`w.length ≤ k`. -/
theorem take_encSilentOption_some_of_le {w : List Bool} {k : ℕ} (h : w.length ≤ k) :
    List.take (k + 1) (encSilentOption encBits (some w)) = encSilentOption encBits (some w) :=
  List.take_of_length_le (by simp [encSilentOption_some]; omega)

/-- Total parser for two framed prefixes followed by a raw suffix: returns `some (a, b, c)` iff
`delimit a ++ delimit b ++ c = word`. -/
private def decodeFramedTriple (word : List Bool) :
    Option (List Bool × List Bool × List Bool) :=
  match decodeFramed word with
  | some (a, rest) =>
    match decodeFramed rest with
    | some (b, c) => some (a, b, c)
    | none => none
  | none => none

private theorem decodeFramedTriple_eq_some_iff (word a b c : List Bool) :
    decodeFramedTriple word = some (a, b, c) ↔ delimit a ++ delimit b ++ c = word := by
  constructor
  · intro h
    unfold decodeFramedTriple at h
    rcases h₁ : decodeFramed word with _ | ⟨w₀, rest⟩
    · simp [h₁] at h
    · rcases h₂ : decodeFramed rest with _ | ⟨w₁, rem⟩
      · simp [h₁, h₂] at h
      · simp only [h₁, h₂, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        rw [decodeFramed_eq_some_iff] at h₁ h₂
        simp [← h₁, ← h₂, List.append_assoc]
  · rintro rfl
    simp [decodeFramedTriple, List.append_assoc]

private theorem decodeFramedTriple_eq_ite (word : List Bool) :
    decodeFramedTriple word =
      let a := undelimit word
      let rest := dropDelimited word
      let b := undelimit rest
      let c := dropDelimited rest
      if delimit a ++ delimit b ++ c == word then some (a, b, c) else none := by
  dsimp only
  cases hdec : decodeFramedTriple word with
  | none =>
    have hfalse : (delimit (undelimit word) ++ delimit (undelimit (dropDelimited word)) ++
        dropDelimited (dropDelimited word) == word) = false :=
      beq_eq_false_iff_ne.mpr fun heq => nomatch hdec.symm.trans
        ((decodeFramedTriple_eq_some_iff word _ _ _).mpr heq)
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  | some p =>
    rcases p with ⟨a, b, c⟩
    have hword : delimit a ++ (delimit b ++ c) = word := by
      simpa [List.append_assoc] using (decodeFramedTriple_eq_some_iff word a b c).mp hdec
    rw [← hword]
    simp only [undelimit_delimit_append, dropDelimited_delimit_append, List.append_assoc,
      beq_self_eq_true, ↓reduceIte]

section Encodings

variable {M D C N : Type}

/-- Framed tuple encoding of `NonceCipher.EncQuery M D N`. -/
enc_structure encEncQuery (encM : M ↪ List Bool) (encD : D ↪ List Bool) (encN : N ↪ List Bool) :
    EncQuery M D N where
  msg : encM, ad : encD, nonce : encN

/-- Framed tuple encoding of `NonceCipher.Forgery C D N`. -/
enc_structure encForgery (encC : C ↪ List Bool) (encD : D ↪ List Bool) (encN : N ↪ List Bool) :
    Forgery C D N where
  ct : encC, ad : encD, nonce : encN

end Encodings

/-- Input `(1ⁿ, m₀, m₁)` of a challenge message-pair admissibility predicate: the unary security
parameter `n` (framed), the left message `m₀` (framed), and the right message `m₁` as bit words. -/
abbrev encValidPairInput : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- Total canonical parser for `encEncQuery`, decoding two framed prefixes (`msg`, `ad`) followed
by the raw `nonce` suffix via `decodeFramed`. -/
@[expose]
def decodeEncQuery (word : List Bool) :
    Option (EncQuery (List Bool) (List Bool) (List Bool)) :=
  match decodeFramed word with
  | some (msg, rest) =>
    match decodeFramed rest with
    | some (ad, nonce) => some ⟨msg, ad, nonce⟩
    | none => none
  | none => none

private theorem decodeEncQuery_eq_map (word : List Bool) :
    decodeEncQuery word =
      (decodeFramedTriple word).map fun (msg, ad, nonce) => ⟨msg, ad, nonce⟩ := by
  unfold decodeEncQuery decodeFramedTriple
  rcases decodeFramed word with _ | ⟨_, rest⟩
  · rfl
  · dsimp only
    cases decodeFramed rest <;> rfl

/-- `decodeEncQuery` succeeds with `q` if and only if
`encEncQuery encBits encBits encBits q = word`. -/
@[simp, scoped grind =]
theorem decodeEncQuery_eq_some_iff (word : List Bool)
    (q : EncQuery (List Bool) (List Bool) (List Bool)) :
    decodeEncQuery word = some q ↔ encEncQuery encBits encBits encBits q = word := by
  rcases q with ⟨msg, ad, nonce⟩
  simp only [decodeEncQuery_eq_map, Option.map_eq_some_iff, Prod.exists, EncQuery.mk.injEq]
  constructor
  · rintro ⟨a, b, c, h, rfl, rfl, rfl⟩
    simpa [encEncQuery_apply, encBits_apply] using (decodeFramedTriple_eq_some_iff word a b c).mp h
  · intro h
    exact ⟨msg, ad, nonce, (decodeFramedTriple_eq_some_iff word msg ad nonce).mpr
      (by simpa [encEncQuery_apply, encBits_apply] using h), rfl, rfl, rfl⟩

/-- Round-trip of `decodeEncQuery` after `encEncQuery encBits encBits encBits`. -/
@[scoped grind =]
theorem decodeEncQuery_encEncQuery (q : EncQuery (List Bool) (List Bool) (List Bool)) :
    decodeEncQuery (encEncQuery encBits encBits encBits q) = some q :=
  (decodeEncQuery_eq_some_iff _ _).mpr rfl

/-- Branch-free `if`-expression form of `decodeEncQuery` for `realize_ppt` certificates. -/
theorem decodeEncQuery_eq_ite (word : List Bool) :
    decodeEncQuery word =
      let msg := undelimit word
      let rest := dropDelimited word
      let ad := undelimit rest
      let nonce := dropDelimited rest
      if delimit msg ++ delimit ad ++ nonce == word then some ⟨msg, ad, nonce⟩ else none := by
  simp only [decodeEncQuery_eq_map, decodeFramedTriple_eq_ite]
  split_ifs <;> rfl

/-- Total canonical parser for `encForgery encBits encBits encBits`, decoding two framed prefixes
(`ct`, `ad`) followed by the raw `nonce` suffix via `decodeFramed`. -/
@[expose]
def decodeDecQuery (word : List Bool) :
    Option (DecQuery (List Bool) (List Bool) (List Bool)) :=
  match decodeFramed word with
  | some (ct, rest) =>
    match decodeFramed rest with
    | some (ad, nonce) => some ⟨ct, ad, nonce⟩
    | none => none
  | none => none

private theorem decodeDecQuery_eq_map (word : List Bool) :
    decodeDecQuery word =
      (decodeFramedTriple word).map fun (ct, ad, nonce) => ⟨ct, ad, nonce⟩ := by
  unfold decodeDecQuery decodeFramedTriple
  rcases decodeFramed word with _ | ⟨_, rest⟩
  · rfl
  · dsimp only
    cases decodeFramed rest <;> rfl

/-- `decodeDecQuery` succeeds with `q` if and only if
`encForgery encBits encBits encBits q = word`. -/
@[simp, scoped grind =]
theorem decodeDecQuery_eq_some_iff (word : List Bool)
    (q : DecQuery (List Bool) (List Bool) (List Bool)) :
    decodeDecQuery word = some q ↔ encForgery encBits encBits encBits q = word := by
  rcases q with ⟨ct, ad, nonce⟩
  simp only [decodeDecQuery_eq_map, Option.map_eq_some_iff, Prod.exists, Forgery.mk.injEq]
  constructor
  · rintro ⟨a, b, c, h, rfl, rfl, rfl⟩
    simpa [encForgery_apply, encBits_apply] using (decodeFramedTriple_eq_some_iff word a b c).mp h
  · intro h
    exact ⟨ct, ad, nonce, (decodeFramedTriple_eq_some_iff word ct ad nonce).mpr
      (by simpa [encForgery_apply, encBits_apply] using h), rfl, rfl, rfl⟩

/-- Round-trip of `decodeDecQuery` after `encForgery encBits encBits encBits`. -/
@[scoped grind =]
theorem decodeDecQuery_encForgery (q : DecQuery (List Bool) (List Bool) (List Bool)) :
    decodeDecQuery (encForgery encBits encBits encBits q) = some q :=
  (decodeDecQuery_eq_some_iff _ _).mpr rfl

/-- Branch-free `if`-expression form of `decodeDecQuery` for `realize_ppt` certificates. -/
theorem decodeDecQuery_eq_ite (word : List Bool) :
    decodeDecQuery word =
      let ct := undelimit word
      let rest := dropDelimited word
      let ad := undelimit rest
      let nonce := dropDelimited rest
      if delimit ct ++ delimit ad ++ nonce == word then some ⟨ct, ad, nonce⟩ else none := by
  simp only [decodeDecQuery_eq_map, decodeFramedTriple_eq_ite]
  split_ifs <;> rfl

/-- Canonical parameter-free word codec for `D = Unit` nonce-based CPA queries:
encodes `(pair, (), nonce)` on the single word channel as
`delimit pair.msg₀ ++ delimit pair.msg₁ ++ nonce`, decodes two framed message prefixes followed by
the raw `nonce` suffix via `decodeFramed`, and encodes `Option (List Bool)` replies with
`encSilentOption encBits` (`none ↦ []`, `some ct ↦ true :: ct`). -/
@[expose]
def unitCPACodec :
    OracleCodec Unit (MessagePair (List Bool) × Unit × List Bool)
      (fun _ => Option (List Bool)) where
  encodeQuery
    | (pair, _, nonce) => ((), delimit pair.msg₀ ++ delimit pair.msg₁ ++ nonce)
  decodeQuery request :=
    match decodeFramed request.2 with
    | some (m₀, rest) =>
      match decodeFramed rest with
      | some (m₁, nonce) => some (⟨m₀, m₁⟩, (), nonce)
      | none => none
    | none => none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, word⟩ ⟨⟨m₀, m₁⟩, ⟨⟩, nonce⟩
    constructor
    · intro h
      rcases h₁ : decodeFramed word with _ | ⟨w₀, rest⟩
      · simp [h₁] at h
      · rcases h₂ : decodeFramed rest with _ | ⟨w₁, rem⟩
        · simp [h₁, h₂] at h
        · simp only [h₁, h₂, Option.some.injEq, Prod.mk.injEq, MessagePair.mk.injEq,
            true_and] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          rw [decodeFramed_eq_some_iff] at h₁ h₂
          simp [← h₁, ← h₂, List.append_assoc]
    · rintro ⟨_, rfl⟩
      simp [List.append_assoc]
  encodeReply _ := encSilentOption encBits

/-- Canonical parameter-free word codec for associated-data (`D = List Bool`) nonce-based CPA
queries: encodes `(pair, ad, nonce)` on the single word channel as
`delimit pair.msg₀ ++ delimit pair.msg₁ ++ delimit ad ++ nonce`, decodes three framed prefixes
followed by the raw `nonce` suffix via `decodeFramed`, and encodes `Option (List Bool)` replies
with `encSilentOption encBits`. -/
@[expose]
def adCPACodec :
    OracleCodec Unit (MessagePair (List Bool) × List Bool × List Bool)
      (fun _ => Option (List Bool)) where
  encodeQuery
    | (pair, ad, nonce) => ((), delimit pair.msg₀ ++ delimit pair.msg₁ ++ delimit ad ++ nonce)
  decodeQuery request :=
    match decodeFramed request.2 with
    | some (m₀, rest₁) =>
      match decodeFramed rest₁ with
      | some (m₁, rest₂) =>
        match decodeFramed rest₂ with
        | some (ad, nonce) => some (⟨m₀, m₁⟩, ad, nonce)
        | none => none
      | none => none
    | none => none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, word⟩ ⟨⟨m₀, m₁⟩, ad, nonce⟩
    constructor
    · intro h
      rcases h₁ : decodeFramed word with _ | ⟨w₀, rest₁⟩
      · simp [h₁] at h
      · rcases h₂ : decodeFramed rest₁ with _ | ⟨w₁, rest₂⟩
        · simp [h₁, h₂] at h
        · rcases h₃ : decodeFramed rest₂ with _ | ⟨w₂, rem⟩
          · simp [h₁, h₂, h₃] at h
          · simp only [h₁, h₂, h₃, Option.some.injEq, Prod.mk.injEq, MessagePair.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            rw [decodeFramed_eq_some_iff] at h₁ h₂ h₃
            simp [← h₁, ← h₂, ← h₃, List.append_assoc]
    · rintro ⟨_, rfl⟩
      simp [List.append_assoc]
  encodeReply _ := encSilentOption encBits

/-- Branch-free `if`-expression form of `adCPACodec.decodeQuery` for `realize_ppt` certificates. -/
theorem adCPACodec_decodeQuery_eq_ite (request : Unit × List Bool) :
    adCPACodec.decodeQuery request =
      let m₀ := undelimit request.2
      let rest₁ := dropDelimited request.2
      let m₁ := undelimit rest₁
      let rest₂ := dropDelimited rest₁
      let ad := undelimit rest₂
      let nonce := dropDelimited rest₂
      if delimit m₀ ++ delimit m₁ ++ delimit ad ++ nonce == request.2 then
        some (⟨m₀, m₁⟩, ad, nonce)
      else
        none := by
  rcases request with ⟨⟨⟩, word⟩
  dsimp only
  cases hdec : adCPACodec.decodeQuery ((), word) with
  | none =>
    have hfalse : (delimit (undelimit word) ++ delimit (undelimit (dropDelimited word)) ++
        delimit (undelimit (dropDelimited (dropDelimited word))) ++
        dropDelimited (dropDelimited (dropDelimited word)) == word) = false :=
      beq_eq_false_iff_ne.mpr fun heq => nomatch hdec.symm.trans
        ((adCPACodec.decodeQuery_eq_some_iff ((), word)
          (⟨undelimit word, undelimit (dropDelimited word)⟩,
            undelimit (dropDelimited (dropDelimited word)),
            dropDelimited (dropDelimited (dropDelimited word)))).mpr
          (Prod.ext rfl (by simpa [adCPACodec, List.append_assoc] using heq)))
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  | some q =>
    rcases q with ⟨⟨m₀, m₁⟩, ad, nonce⟩
    have hword : delimit m₀ ++ (delimit m₁ ++ (delimit ad ++ nonce)) = word := by
      simpa [adCPACodec, List.append_assoc] using congrArg Prod.snd
        ((adCPACodec.decodeQuery_eq_some_iff ((), word) (⟨m₀, m₁⟩, ad, nonce)).mp hdec)
    rw [← hword]
    simp only [undelimit_delimit_append, dropDelimited_delimit_append, List.append_assoc,
      beq_self_eq_true, ↓reduceIte]

/-- Canonical single-channel word codec for encryption-only queries `EncQuery` (used by
single-forgery `CiphertextIntegrity`): encodes `q` as `((), encEncQuery encBits encBits encBits q)`
and encodes `Option (List Bool)` ciphertext replies with `encSilentOption encBits`. -/
@[expose]
def encQueryCodec :
    OracleCodec Unit (EncQuery (List Bool) (List Bool) (List Bool))
      (fun _ => Option (List Bool)) where
  encodeQuery q := ((), encEncQuery encBits encBits encBits q)
  decodeQuery request := decodeEncQuery request.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, word⟩ q
    simp [decodeEncQuery_eq_some_iff]
  encodeReply _ := encSilentOption encBits

/-- `encQueryCodec` encodes optional ciphertext replies via `encSilentOption encBits`. -/
@[simp, scoped grind =]
theorem encQueryCodec_encodeReply (q : EncQuery (List Bool) (List Bool) (List Bool))
    (o : Option (List Bool)) :
    encQueryCodec.encodeReply q o = encSilentOption encBits o := rfl

/-- Canonical two-channel word codec for `INT-CTXT` with encryption channel `false`
(`EncQuery ↦ Option (List Bool)` via `encSilentOption encBits`) and verification channel `true`
(`DecQuery ↦ Bool` via `encBool`). -/
@[expose]
def intCtxtTwoChannelCodec :
    OracleCodec Bool
      (EncQuery (List Bool) (List Bool) (List Bool) ⊕
        DecQuery (List Bool) (List Bool) (List Bool))
      (Sum.elim (fun _ => Option (List Bool)) (fun _ => Bool)) where
  encodeQuery
    | Sum.inl q => (false, encEncQuery encBits encBits encBits q)
    | Sum.inr q => (true, encForgery encBits encBits encBits q)
  decodeQuery request :=
    if request.1 then
      Option.map Sum.inr (decodeDecQuery request.2)
    else
      Option.map Sum.inl (decodeEncQuery request.2)
  decodeQuery_eq_some_iff := by
    rintro ⟨ch, word⟩ q
    cases ch <;> cases q <;> simp
  encodeReply
    | Sum.inl _ => encSilentOption encBits
    | Sum.inr _ => encBool

/-- `intCtxtTwoChannelCodec` encodes encryption-channel replies via `encSilentOption encBits`. -/
@[scoped grind =]
theorem intCtxtTwoChannelCodec_encodeReply_inl (q : EncQuery (List Bool) (List Bool) (List Bool))
    (o : Option (List Bool)) :
    intCtxtTwoChannelCodec.encodeReply (Sum.inl q) o = encSilentOption encBits o := rfl

/-- `intCtxtTwoChannelCodec` encodes verification-channel replies via `encBool`. -/
@[scoped grind =]
theorem intCtxtTwoChannelCodec_encodeReply_inr (q : DecQuery (List Bool) (List Bool) (List Bool))
    (b : Bool) :
    intCtxtTwoChannelCodec.encodeReply (Sum.inr q) b = encBool b := rfl

/-- Evaluate `intCtxtTwoChannelCodec.functionOracle` on a decodable encryption request
`(false, word)`. -/
theorem intCtxtTwoChannelCodec_functionOracle_inl {State : Type}
    (o : (q : EncQuery (List Bool) (List Bool) (List Bool) ⊕
        DecQuery (List Bool) (List Bool) (List Bool)) →
      StateT State PMF (Sum.elim (fun _ => Option (List Bool)) (fun _ => Bool) q))
    {word : List Bool} {q : EncQuery (List Bool) (List Bool) (List Bool)}
    (h : decodeEncQuery word = some q) (st : State) :
    intCtxtTwoChannelCodec.functionOracle o (false, word) st =
      (o (Sum.inl q) st).map fun (a, st') => (encSilentOption encBits a, st') := by
  simp only [OracleCodec.functionOracle, intCtxtTwoChannelCodec, h, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, Functor.map, StateT.map, PMF.map]
  rfl

/-- Evaluate `intCtxtTwoChannelCodec.functionOracle` on a decodable verification request
`(true, word)`. -/
theorem intCtxtTwoChannelCodec_functionOracle_inr {State : Type}
    (o : (q : EncQuery (List Bool) (List Bool) (List Bool) ⊕
        DecQuery (List Bool) (List Bool) (List Bool)) →
      StateT State PMF (Sum.elim (fun _ => Option (List Bool)) (fun _ => Bool) q))
    {word : List Bool} {q : DecQuery (List Bool) (List Bool) (List Bool)}
    (h : decodeDecQuery word = some q) (st : State) :
    intCtxtTwoChannelCodec.functionOracle o (true, word) st =
      (o (Sum.inr q) st).map fun (b, st') => (encBool b, st') := by
  simp only [OracleCodec.functionOracle, intCtxtTwoChannelCodec, h, ↓reduceIte, Option.map_some,
    Functor.map, StateT.map, PMF.map]
  rfl

/-- Canonical two-channel word codec for `AE` and `MRAE` with encryption channel `false`
(`EncQuery ↦ Option (List Bool)`) and decryption channel `true`
(`DecQuery ↦ Option (List Bool)`), both encoding optional word replies with
`encSilentOption encBits`. -/
@[expose]
def aeadTwoChannelCodec :
    OracleCodec Bool
      (EncQuery (List Bool) (List Bool) (List Bool) ⊕
        DecQuery (List Bool) (List Bool) (List Bool))
      (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool))) where
  encodeQuery
    | Sum.inl q => (false, encEncQuery encBits encBits encBits q)
    | Sum.inr q => (true, encForgery encBits encBits encBits q)
  decodeQuery request :=
    if request.1 then
      Option.map Sum.inr (decodeDecQuery request.2)
    else
      Option.map Sum.inl (decodeEncQuery request.2)
  decodeQuery_eq_some_iff := by
    rintro ⟨ch, word⟩ q
    cases ch <;> cases q <;> simp
  encodeReply
    | Sum.inl _ => encSilentOption encBits
    | Sum.inr _ => encSilentOption encBits

/-- `aeadTwoChannelCodec` encodes encryption-channel replies via `encSilentOption encBits`. -/
@[scoped grind =]
theorem aeadTwoChannelCodec_encodeReply_inl (q : EncQuery (List Bool) (List Bool) (List Bool))
    (o : Option (List Bool)) :
    aeadTwoChannelCodec.encodeReply (Sum.inl q) o = encSilentOption encBits o := rfl

/-- `aeadTwoChannelCodec` encodes decryption-channel replies via `encSilentOption encBits`. -/
@[scoped grind =]
theorem aeadTwoChannelCodec_encodeReply_inr (q : DecQuery (List Bool) (List Bool) (List Bool))
    (o : Option (List Bool)) :
    aeadTwoChannelCodec.encodeReply (Sum.inr q) o = encSilentOption encBits o := rfl

/-- Evaluate `aeadTwoChannelCodec.functionOracle` on a decodable encryption request
`(false, word)`. -/
theorem aeadTwoChannelCodec_functionOracle_inl {State : Type}
    (o : (q : EncQuery (List Bool) (List Bool) (List Bool) ⊕
        DecQuery (List Bool) (List Bool) (List Bool)) →
      StateT State PMF (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool)) q))
    {word : List Bool} {q : EncQuery (List Bool) (List Bool) (List Bool)}
    (h : decodeEncQuery word = some q) (st : State) :
    aeadTwoChannelCodec.functionOracle o (false, word) st =
      (o (Sum.inl q) st).map fun (a, st') => (encSilentOption encBits a, st') := by
  simp only [OracleCodec.functionOracle, aeadTwoChannelCodec, h, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, Functor.map, StateT.map, PMF.map]
  rfl

/-- Evaluate `aeadTwoChannelCodec.functionOracle` on a decodable decryption request
`(true, word)`. -/
theorem aeadTwoChannelCodec_functionOracle_inr {State : Type}
    (o : (q : EncQuery (List Bool) (List Bool) (List Bool) ⊕
        DecQuery (List Bool) (List Bool) (List Bool)) →
      StateT State PMF (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool)) q))
    {word : List Bool} {q : DecQuery (List Bool) (List Bool) (List Bool)}
    (h : decodeDecQuery word = some q) (st : State) :
    aeadTwoChannelCodec.functionOracle o (true, word) st =
      (o (Sum.inr q) st).map fun (a, st') => (encSilentOption encBits a, st') := by
  simp only [OracleCodec.functionOracle, aeadTwoChannelCodec, h, ↓reduceIte, Option.map_some,
    Functor.map, StateT.map, PMF.map]
  rfl

/-- Ciphertext length bound at one security parameter: on every key in `sampleKey.support` and
every admissible message and nonce, `E.encrypt k m d nonce` has length at most
`ctBound m.length`. -/
@[expose]
def CiphertextLengthLE
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (ctBound : ℕ → ℕ) : Prop :=
  ∀ k ∈ (ProbComp.eval sampleKey).support, ∀ m d nonce,
    validMsg m = true → validNonce nonce = true →
      (E.encrypt k m d nonce).length ≤ ctBound m.length

/-- Decryption output length bound at one security parameter: on every key in `sampleKey.support`
and every valid nonce, any accepted decryption `E.decrypt k c d nonce = some m` satisfies
`m.length ≤ decBound c.length`. -/
@[expose]
def DecryptionLengthLE
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validNonce : List Bool → Bool)
    (decBound : ℕ → ℕ) : Prop :=
  ∀ k ∈ (ProbComp.eval sampleKey).support, ∀ c d nonce m,
    validNonce nonce = true → E.decrypt k c d nonce = some m → m.length ≤ decBound c.length

/-! ### Asymptotic uniform CPA security -/

/-- Adaptive chosen-plaintext security for a family of word-level nonce-based ciphers without
associated data ([BonehShoup2023], Section 5.5, Attack Game 5.3 and Definition 5.3, printed p. 202),
against uniform strict `IsOraclePPT encBool` distinguishers adapted via `unitCPACodec`. -/
@[expose]
def INDCPA (E : ℕ → NonceCipher (List Bool) (List Bool) Unit (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → Bool)
    (validNonce : ℕ → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun W n => ProbComp.eval
      ((E n).cpaExperiment (sampleKey n) (valid n) (validNonce n)
        (unitCPACodec.adapt (W n [])) false))
    (fun W n => ProbComp.eval
      ((E n).cpaExperiment (sampleKey n) (valid n) (validNonce n)
        (unitCPACodec.adapt (W n [])) true))
    (IsOraclePPT encBool)

/-- Adaptive chosen-plaintext security with associated data for a family of word-level nonce-based
ciphers ([BonehShoup2023], Section 9.5, Definition 9.7, printed p. 378), against uniform strict
`IsOraclePPT encBool` distinguishers adapted via `adCPACodec`. -/
@[expose]
def INDCPAAD (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → Bool)
    (validNonce : ℕ → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun W n => ProbComp.eval
      ((E n).cpaExperiment (sampleKey n) (valid n) (validNonce n)
        (adCPACodec.adapt (W n [])) false))
    (fun W n => ProbComp.eval
      ((E n).cpaExperiment (sampleKey n) (valid n) (validNonce n)
        (adCPACodec.adapt (W n [])) true))
    (IsOraclePPT encBool)

end Cslib.Crypto.NonceCipher
