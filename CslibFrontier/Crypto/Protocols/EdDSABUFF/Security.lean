/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
public import CslibFrontier.Crypto.Primitives.Curves.Ed25519
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.SinglePoint
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# EdDSA EUF-CMA, SUF-CMA, and BUFF (MBS, CEO, DEO, NR) Security Reductions

This module formalizes the computational and random-oracle security properties of RFC 8032-style
public-key-binding EdDSA signatures (hashing `(R, pk, msg)` rather than plain Schnorr's `(msg, R)`):

1. **Certified Uniform Strict-PPT EUF-CMA under `PrimeOrderGroupFamily.DiscreteLog`**:
   `eddsaNativeROMScheme` defines the native word-level EdDSA scheme over any
   `PrimeOrderGroupFamily` with challenge hash `encEdDSAHashQuery (R, pk, msg)`.
   An explicit polynomial-time injective query remapping `eddsaToSchnorrQuery` lifts any native
   word forger `A` (with unary reply cap `cap`) to a certified strict oracle-PPT Schnorr forger
   `eddsaToSchnorrForger cap A` (`isOraclePPT_eddsaToSchnorrForger`), yielding exact game equality
   with `PrimeOrderGroupFamily.schnorrNativeROMScheme` (`wordEufCmaGame_eddsaNativeROMScheme_eq`)
   and full uniform strict-PPT `ROMSignature.EUFCMA` (`eufCma_eddsaNativeROMScheme`) under
   `F.DiscreteLog`.
2. **Canonical Typed EdDSA Scheme**:
   For canonical typed EdDSA `eddsaTypedROMScheme` over any prime-order group `G` (including
   `Ed25519Subgroup`), `eddsaTypedROMScheme_correct` proves honest completeness. The certified
   uniform strict-PPT `ROMSignature.SUFCMA` reduction under `F.DiscreteLog` is proved in the
   companion module `CslibFrontier.Crypto.Protocols.EdDSABUFF.Strong`.
3. **BUFF Security (`MBS`, `CEO`, `DEO`, `NR`) in the Random-Oracle Model**:
   Over any prime-order group `G` with nonzero-key check `pk ≠ 0` and public-key-binding hash
   `H(R, pk, m)`, every pair of distinct hash queries with nonzero public keys produces matching
   challenge terms `c₁ • pk₁ = c₂ • pk₂` with probability at most `N.choose 2 / |C|`. This yields
   unconditional ROM bounds for:
   * **MBS** (Message-Bound Signatures, even under maliciously chosen nonzero `pk`):
     `eddsa_mbs_rom_le` (`≤ (Q + 2).choose 2 / |C|`);
   * **CEO** (Conservative Exclusive Ownership, even under maliciously chosen nonzero `pk₁ ≠ pk₂`):
     `eddsa_ceo_rom_le` (`≤ (Q + 2).choose 2 / |C|`);
   * **DEO** (Destructive Exclusive Ownership, enforcing `pk₁ ≠ pk₂` and `m₁ ≠ m₂`):
     `eddsa_deo_rom_le` (`≤ (Q + 2).choose 2 / |C|`);
   * **NR** (Non-Resignability for `δ`-min-entropy hidden messages, sampling an honest keypair
     `(pk₁, sk₁)` and honest signature `σ₁ ← Sign(sk₁, m)` in the shared ROM cache and passing
     `(pk₁, σ₁)` to `A`, which must forge under `pk₂ ≠ 0`, `pk₂ ≠ pk₁`):
     `eddsa_nr_rom_le` (`≤ 2 * Q * δ + 1 / |C|`), proved via exact Schnorr HVZK simulation and
     single-point ROM programming (`Cslib.RandomOracle.programmed_bounds_prob`).
4. **Defensive Counterexample (Missing `pk` in Challenge Hash Breaks DEO)**:
   `plainSchnorr_deo_break` proves that omitting `pk` from the challenge hash (`H(R, m)`) lets an
   adversary deterministically construct `pk₂ = (c₂⁻¹ * c₁) • pk₁ ≠ pk₁` verifying the exact same
   signature `(R, S)` on a distinct message `m₂ ≠ m₁`.

## Main definitions

* `Cslib.Crypto.Protocols.EdDSABUFF.EdDSAHashQuery`,
  `Cslib.Crypto.Protocols.EdDSABUFF.encEdDSAHashQuery`: RFC 8032-order `(R, pk, msg)` hash input.
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaToSchnorrQuery`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsaToSchnorrForger`: polynomial-time injective query map and
  explicit EUF-CMA reduction to `PrimeOrderGroupFamily.schnorrNativeROMScheme`.
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaNativeROMScheme`: native word-level EdDSA ROM scheme over
  a `PrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaTypedROMScheme`: canonical prime-order typed EdDSA ROM
  scheme (instantiated at `ed25519SubgroupROMScheme`).
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaBuffCollisionGame`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsaMBSGame`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsaCEOGame`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsaDEOGame`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsaNRGame`: canonical ROM BUFF security games.

## Main results

* `Cslib.Crypto.Protocols.EdDSABUFF.isOraclePPT_eddsaToSchnorrForger`,
  `Cslib.Crypto.Protocols.EdDSABUFF.wordEufCmaGame_eddsaNativeROMScheme_eq`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eufCma_eddsaNativeROMScheme`: certified uniform strict-PPT
  EUF-CMA security of `eddsaNativeROMScheme` under `PrimeOrderGroupFamily.DiscreteLog`.
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaTypedROMScheme_correct`: completeness of
  `eddsaTypedROMScheme`.
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsa_mbs_rom_le`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsa_ceo_rom_le`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsa_deo_rom_le`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsa_nr_rom_le`: ROM BUFF bounds for MBS, CEO, DEO, and NR.
* `Cslib.Crypto.Protocols.EdDSABUFF.plainSchnorr_deo_break`: defensive counterexample showing DEO
  fails deterministically when `pk` is omitted from the challenge hash.

## References

* [S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032,
  January 2017][JosefssonLiusvaara2017], Sections 5.1.6–5.1.7.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2 and 19.6.1, Exercises 19.14, 19.15, and 19.17(a).
* C. Cremers, S. Drijvers, L. Garratt, M. Fischlin, and B. Warinschi, *BUFFing Signature Schemes
  Beyond Unforgeability and the Case of Post-Quantum Signatures*, IEEE S&P 2021 (locator not
  verified).
* J. Brendel, C. Cremers, D. Jackson, and M. Zhao, *The Provable Security of Ed25519: Theory and
  Practice*, IEEE S&P 2021 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.EdDSABUFF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability Cslib.Encoding
open _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Certified Uniform Strict-PPT EUF-CMA Reduction to Schnorr (`DiscreteLog`) -/

/-- Domain-separated EdDSA challenge-hash query in RFC 8032 order `(R, pk, msg)`. -/
structure EdDSAHashQuery where
  /-- Encoded commitment `R`. -/
  commitment : List Bool
  /-- Encoded public key `pk`. -/
  publicKey : List Bool
  /-- Signed message `msg`. -/
  message : List Bool
  deriving DecidableEq

/-- Encoding of `EdDSAHashQuery`: framed `commitment`, framed `publicKey`, then `message`. -/
enc_structure encEdDSAHashQuery : EdDSAHashQuery where
  commitment : encBits, publicKey : encBits, message : encBits

/-- Escape a bit list into a word with `true` at every even index (never a valid `encProd`). -/
private def escapeEven (w : List Bool) : List Bool :=
  (delimit w).take (2 * w.length)

private theorem escapeEven_eq_flatMap (w : List Bool) :
    escapeEven w = w.flatMap (fun b => [true, b]) := by
  have hlen : (w.flatMap (fun b => [true, b])).length = 2 * w.length := by
    induction w with
    | nil => rfl
    | cons b bs ih => simp [List.flatMap_cons]; omega
  rw [escapeEven, delimit, ← hlen, List.take_left]

private theorem escapeEven_injective : Function.Injective escapeEven := by
  intro w₁ w₂ h
  rw [escapeEven_eq_flatMap, escapeEven_eq_flatMap] at h
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons b bs => simp [List.flatMap_cons] at h
  | cons b₁ bs₁ ih =>
    cases w₂ with
    | nil => simp [List.flatMap_cons] at h
    | cons b₂ bs₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨-, rfl, hrest⟩ := h
      exact congrArg (b₁ :: ·) (ih hrest)

private theorem escapeEven_ne_delimit_append (w u v : List Bool) :
    escapeEven w ≠ delimit u ++ v := by
  rw [escapeEven_eq_flatMap]
  intro h
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => simp [delimit] at h
    | cons b bs => simp [delimit, List.flatMap_cons] at h
  | cons a as ih =>
    cases w with
    | nil => simp [delimit] at h
    | cons b bs =>
      simp only [List.flatMap_cons, delimit_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      exact ih bs h.2.2

/-- Polynomial-time check whether a word has a valid leading `delimit` frame. -/
private def isDelimitedWord (w : List Bool) : Bool :=
  let pair := (Decoder.bits.pair Decoder.bits).decode w
  encProd encBits encBits pair == w

private theorem isDelimitedWord_eq_true_iff (w : List Bool) :
    isDelimitedWord w = true ↔
      w = encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode w) := by
  simp only [isDelimitedWord, beq_iff_eq]
  exact eq_comm

private theorem isDelimitedWord_encProd (u v : List Bool) :
    isDelimitedWord (encProd encBits encBits (u, v)) = true := by
  simp [isDelimitedWord, Decoder.pair, Decoder.bits, encProd, undelimit_delimit_append,
    dropDelimited_delimit_append]

/-- Polynomial-time injective query remapping sending EdDSA challenge queries `(R, pk, msg)` for a
fixed public key `pk` to Schnorr challenge queries `(msg, R)`, and all other words injectively into
`escapeEven`. -/
def eddsaToSchnorrQuery (pk q : List Bool) : List Bool :=
  if isDelimitedWord q then
    let outer := (Decoder.bits.pair Decoder.bits).decode q
    if isDelimitedWord outer.2 then
      let inner := (Decoder.bits.pair Decoder.bits).decode outer.2
      if inner.1 == pk then encProd encBits encBits (inner.2, outer.1)
      else escapeEven q
    else escapeEven q
  else escapeEven q

/-- On every RFC 8032 EdDSA hash point `(R, pk, msg)`, `eddsaToSchnorrQuery pk` produces the exact
Schnorr hash point `encProd encBits encBits (msg, R)`. -/
@[scoped grind =] theorem eddsaToSchnorrQuery_encEdDSAHashQuery (R pk msg : List Bool) :
    eddsaToSchnorrQuery pk (encEdDSAHashQuery ⟨R, pk, msg⟩) =
      encProd encBits encBits (msg, R) := by
  have henc : encEdDSAHashQuery ⟨R, pk, msg⟩ =
      encProd encBits encBits (R, encProd encBits encBits (pk, msg)) := by
    rw [encEdDSAHashQuery_apply]; rfl
  have hdec1 : (Decoder.bits.pair Decoder.bits).decode
      (encProd encBits encBits (R, encProd encBits encBits (pk, msg))) =
      (R, encProd encBits encBits (pk, msg)) := by
    simp [Decoder.pair, Decoder.bits, encProd, undelimit_delimit_append,
      dropDelimited_delimit_append]
  have hdec2 : (Decoder.bits.pair Decoder.bits).decode (encProd encBits encBits (pk, msg)) =
      (pk, msg) := by
    simp [Decoder.pair, Decoder.bits, encProd, undelimit_delimit_append,
      dropDelimited_delimit_append]
  rw [henc, eddsaToSchnorrQuery, isDelimitedWord_encProd]
  simp only [↓reduceIte, hdec1, isDelimitedWord_encProd, hdec2, beq_self_eq_true]

/-- For every fixed `pk`, `eddsaToSchnorrQuery pk` is injective on all bit words. -/
theorem eddsaToSchnorrQuery_injective (pk : List Bool) :
    Function.Injective (eddsaToSchnorrQuery pk) := by
  intro q₁ q₂ h
  have hcase : ∀ q,
      (∃ R msg, q = encEdDSAHashQuery ⟨R, pk, msg⟩ ∧
        eddsaToSchnorrQuery pk q = encProd encBits encBits (msg, R)) ∨
      eddsaToSchnorrQuery pk q = escapeEven q := by
    intro q
    unfold eddsaToSchnorrQuery
    by_cases h1 : isDelimitedWord q = true
    · simp only [h1, ↓reduceIte]
      set outer := (Decoder.bits.pair Decoder.bits).decode q
      by_cases h2 : isDelimitedWord outer.2 = true
      · simp only [h2, ↓reduceIte]
        set inner := (Decoder.bits.pair Decoder.bits).decode outer.2
        by_cases h3 : (inner.1 == pk) = true
        · simp only [h3, ↓reduceIte]
          left
          have hpk : inner.1 = pk := beq_iff_eq.mp h3
          have hq1 : q = encProd encBits encBits (outer.1, outer.2) :=
            (isDelimitedWord_eq_true_iff q).mp h1
          have hq2 : outer.2 = encProd encBits encBits (inner.1, inner.2) :=
            (isDelimitedWord_eq_true_iff outer.2).mp h2
          refine ⟨outer.1, inner.2, ?_, rfl⟩
          rw [encEdDSAHashQuery_apply, hq1, hq2, hpk]; rfl
        · exact Or.inr (by simp [h3])
      · exact Or.inr (by simp [h2])
    · exact Or.inr (by simp [h1])
  rcases hcase q₁ with ⟨R₁, m₁, rfl, h1⟩ | h1 <;>
    rcases hcase q₂ with ⟨R₂, m₂, rfl, h2⟩ | h2
  · rw [h1, h2] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((encProd encBits encBits).injective h)
    rfl
  · rw [h1, h2] at h
    exact absurd h.symm (escapeEven_ne_delimit_append q₂ m₁ R₁)
  · rw [h1, h2] at h
    exact absurd h (escapeEven_ne_delimit_append q₁ m₂ R₂)
  · rw [h1, h2] at h
    exact escapeEven_injective h

private theorem computableInPolyTime_isDelimitedWord :
    ComputableInPolyTime isDelimitedWord encBits encBool := by
  have hre : ComputableInPolyTime
      (fun w => encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode w))
      encBits encBits :=
    (Decoder.bits.pair Decoder.bits).computableInPolyTime.encoding_comp
  realize_ppt [isDelimitedWord]

/-- `eddsaToSchnorrQuery` is computable in plain polynomial time. -/
theorem computableInPolyTime_eddsaToSchnorrQuery :
    ComputableInPolyTime (fun p : List Bool × List Bool => eddsaToSchnorrQuery p.1 p.2)
      (encProd encBits encBits) encBits := by
  have hdel := computableInPolyTime_isDelimitedWord
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have henc : ComputableInPolyTime (fun p : List Bool × List Bool => encProd encBits encBits p)
      (encProd encBits encBits) encBits :=
    (by fun_prop : ComputableInPolyTime (id : List Bool × List Bool → _)
      (encProd encBits encBits) (encProd encBits encBits)).encoding_comp
  realize_ppt [eddsaToSchnorrQuery, escapeEven]

/-- Native word-level EdDSA signature scheme in the random-oracle model over a
`PrimeOrderGroupFamily`, using the actual key generator `schnorrSigKeyGen` and nonce sampler
`sampleExp` with RFC 8032-order public-key-binding challenge hashing `encEdDSAHashQuery (R, pk, m)`.
-/
noncomputable def eddsaNativeROMScheme (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) :
    Scheme (List Bool) (List Bool × List Bool) (List Bool) (List Bool) (List Bool) (BitString m)
    where
  keyGen := (ProbComp.eval (F.schnorrSigKeyGen n d)).map fun keys => (keys.1, keys)
  SignCoins := ZMod (F.order d)
  signCoins _ _ := (ProbComp.eval (F.sampleExp n d)).map Nat.cast
  sign keys msg r :=
    let R := F.schnorrCommitBits (d, F.encScalar d r)
    (fun c => encProd encBits encBits
      (F.schnorrSignCoins (d, keys.2, msg, F.encScalar d r, List.ofFn c))) <$>
      OracleComp.query (encEdDSAHashQuery ⟨R, keys.1, msg⟩)
  verify pk msg sig :=
    let tz := (Decoder.bits.pair Decoder.bits).decode sig
    (fun c => F.schnorrSigVerifyBits (d, pk, msg, tz, List.ofFn c)) <$>
      OracleComp.query (encEdDSAHashQuery ⟨tz.1, pk, msg⟩)

/-- Explicit uniform strict oracle-PPT reduction turning any native EdDSA word forger into a
native Schnorr word forger by forwarding signing calls unchanged and remapping hash queries via
`eddsaToSchnorrQuery pk`, with unary reply-length cap `cap n`. -/
@[expose] def eddsaToSchnorrForger (cap : ℕ → ℕ)
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun n pk =>
    ProbOracleComp.simulate
      (fun req : Bool × List Bool =>
        if req.1 then
          List.take (cap n) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
              (true, eddsaToSchnorrQuery pk req.2)
        else
          List.take (cap n) <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, req.2))
      (forger n pk)

/-- Uniform strict oracle-PPT certificate for `eddsaToSchnorrForger`. -/
theorem isOraclePPT_eddsaToSchnorrForger {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    IsOraclePPT (encProd encBits encBits) (eddsaToSchnorrForger cap forger) := by
  have hq := computableInPolyTime_eddsaToSchnorrQuery
  have hsim := hforger.isOraclePPTOn_simulate
    (input := encProd encUnary encBits) (operationEncoding := encBool)
    (prepare := id) (by fun_prop)
    (handler := fun (caller : ℕ × List Bool) (req : Bool × List Bool) =>
      if req.1 then
        List.take (cap caller.1) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
            (true, eddsaToSchnorrQuery caller.2 req.2)
      else
        List.take (cap caller.1) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, req.2))
    (by
      refine IsOraclePPTOn.ite (by realize_ppt) ?_ ?_
      · exact IsOraclePPTOn.query_take true (by realize_ppt) (by realize_ppt)
      · exact IsOraclePPTOn.query_take false (by realize_ppt) (by realize_ppt))
  exact hsim.isOraclePPT

/-- Pushing a memoized ROM oracle cache through an injective query map commutes with sampling. -/
theorem oracle_map_cache {α β Digest : Type} [DecidableEq α] [DecidableEq β]
    [Fintype Digest] [Nonempty Digest] (φ : α ↪ β) (a : α) (cache : List (α × Digest)) :
    (ROMSignature.oracle Digest a cache).map (Prod.map id (List.map (Prod.map φ id))) =
      ROMSignature.oracle Digest (φ a) (cache.map (Prod.map φ id)) := by
  have h := Cslib.memoize_map φ id (fun _ => PMF.uniformOfFintype Digest)
    (fun _ => PMF.uniformOfFintype Digest) (fun _ => by simp [PMF.monad_map_eq_map, PMF.map_id])
    a cache
  simpa only [ROMSignature.oracle, PMF.monad_map_eq_map, Prod.map_def, id_eq] using h

private lemma eddsaNative_step_comm (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ)
    (cap : ℕ) (hm : m ≤ cap) {pk sk : List Bool}
    (hsigCap : ∀ msg (r : ZMod (F.order d)) (c : BitString m),
      (encProd encBits encBits
        (F.schnorrSignCoins (d, sk, msg, F.encScalar d r, List.ofFn c))).length ≤ cap)
    (req : Bool × List Bool)
    (st : List (List Bool × BitString m) × List (List Bool)) :
    let φ : List Bool ↪ List Bool := ⟨eddsaToSchnorrQuery pk, eddsaToSchnorrQuery_injective pk⟩
    let mapSt : List (List Bool × BitString m) × List (List Bool) →
        List (List Bool × BitString m) × List (List Bool) :=
      Prod.map (List.map (Prod.map φ id)) id
    ((OracleComp.interpret (ROMSignature.handler (eddsaNativeROMScheme F n d m) (pk, sk))
        (wordQuery (encBitString m) req.1 req.2)).run st).map (Prod.map id mapSt) =
      ProbOracleComp.runWith
        (fun r => OracleComp.interpret (ROMSignature.handler (F.schnorrNativeROMScheme n d m) sk)
          (wordQuery (encBitString m) r.1 r.2))
        (if req.1 then List.take cap <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, φ req.2)
         else List.take cap <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, req.2))
        (mapSt st) := by
  intro φ mapSt
  rcases req with ⟨op, word⟩
  rcases st with ⟨cache, signed⟩
  cases op with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, wordQuery, OracleComp.interpret_query, ROMSignature.handler,
      eddsaNativeROMScheme, PrimeOrderGroupFamily.schnorrNativeROMScheme,
      PrimeOrderGroupFamily.schnorrEncodedROMScheme, OracleComp.interpret_map, StateT.run_map,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.monad_map_eq_map,
      PMF.map_bind, PMF.bind_map, mapSt, Function.comp_def, Prod.map_apply, id_eq]
    dsimp only [StateT.run]
    simp only [PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    have hcomm := oracle_map_cache φ
      (encEdDSAHashQuery ⟨F.schnorrCommitBits (d, F.encScalar d (r : ZMod (F.order d))), pk, word⟩)
      cache
    have hq : φ (encEdDSAHashQuery
          ⟨F.schnorrCommitBits (d, F.encScalar d (r : ZMod (F.order d))), pk, word⟩) =
        encProd encBits encBits
          (word, F.schnorrCommitBits (d, F.encScalar d (r : ZMod (F.order d)))) :=
      eddsaToSchnorrQuery_encEdDSAHashQuery _ _ _
    rw [hq] at hcomm
    rw [← hcomm, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨c, cache'⟩ => ?_)
    simp only [Function.comp_def, Prod.map_apply, id_eq,
      List.take_of_length_le (hsigCap word (r : ZMod (F.order d)) c)]
  | true =>
    simp only [↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, wordQuery,
      OracleComp.interpret_map, OracleComp.interpret_query, ROMSignature.handler,
      mapSt, Prod.map_apply, id_eq]
    simp only [Functor.map, StateT.map, StateT.run, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq]
    rw [← oracle_map_cache φ word cache, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨c, cache'⟩ => ?_)
    have hclen : (encBitString m c).length ≤ cap := by
      simpa only [encBitString, Function.Embedding.coeFn_mk, List.length_ofFn] using hm
    simp only [Function.comp_def, Prod.map_apply, id_eq, List.take_of_length_le hclen]

/-- Exact game equality between `wordEufCmaGame` of `eddsaNativeROMScheme` on `forger` and
`wordEufCmaGame` of `schnorrNativeROMScheme` on `eddsaToSchnorrForger cap forger`, whenever `cap n`
bounds the digest width `m` and every supported signing reply length. -/
theorem wordEufCmaGame_eddsaNativeROMScheme_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (m : ℕ) (cap : ℕ → ℕ) (hm : m ≤ cap n)
    (hsigCap : ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support,
      ∀ msg (r : ZMod (F.order d)) (c : BitString m),
        (encProd encBits encBits
          (F.schnorrSignCoins (d, keys.2, msg, F.encScalar d r, List.ofFn c))).length ≤ cap n)
    (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    wordEufCmaGame (encBitString m) (eddsaNativeROMScheme F n d m) forger =
      wordEufCmaGame (encBitString m) (F.schnorrNativeROMScheme n d m)
        (fun pk => eddsaToSchnorrForger cap (fun _ => forger) n pk) := by
  rw [wordEufCmaGame_eq_handler_bind, wordEufCmaGame_eq_handler_bind]
  change ((ProbComp.eval (F.schnorrSigKeyGen n d)).map fun keys => (keys.1, keys)).bind _ =
    (ProbComp.eval (F.schnorrSigKeyGen n d)).bind _
  rw [PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  let φ : List Bool ↪ List Bool := ⟨eddsaToSchnorrQuery pk, eddsaToSchnorrQuery_injective pk⟩
  let mapSt : List (List Bool × BitString m) × List (List Bool) →
      List (List Bool × BitString m) × List (List Bool) :=
    Prod.map (List.map (Prod.map φ id)) id
  dsimp only [Function.comp_def]
  rw [run_interpret_routeWordProgram, run_interpret_routeWordProgram]
  simp only [eddsaToSchnorrForger, ProbOracleComp.runWith_simulate]
  have hrun := ProbOracleComp.runWith_map_state
    (fun r => OracleComp.interpret
      (ROMSignature.handler (eddsaNativeROMScheme F n d m) (pk, sk))
      (wordQuery (encBitString m) r.1 r.2))
    (fun req => ProbOracleComp.runWith
      (fun r => OracleComp.interpret
        (ROMSignature.handler (F.schnorrNativeROMScheme n d m) sk)
        (wordQuery (encBitString m) r.1 r.2))
      (if req.1 then List.take (cap n) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
            (true, eddsaToSchnorrQuery pk req.2)
       else List.take (cap n) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, req.2)))
    mapSt (eddsaNative_step_comm F n d m (cap n) hm (hsigCap (pk, sk) hkeys)) (forger pk) ([], [])
  change (ProbOracleComp.runWith _ (forger pk) ([], [])).bind _ =
    (ProbOracleComp.runWith _ (forger pk) (mapSt ([], []))).bind _
  rw [← hrun, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨msg, sig⟩, cache, signed⟩ => ?_)
  simp only [Function.comp_def, Prod.map_apply, id_eq, mapSt, eddsaNativeROMScheme,
    PrimeOrderGroupFamily.schnorrNativeROMScheme, PrimeOrderGroupFamily.schnorrEncodedROMScheme,
    OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map, PMF.monad_map_eq_map,
    PMF.monad_bind_eq_bind, PMF.bind_map]
  dsimp only [StateT.run]
  have hver := oracle_map_cache φ
    (encEdDSAHashQuery ⟨((Decoder.bits.pair Decoder.bits).decode sig).1, pk, msg⟩) cache
  have hq : φ (encEdDSAHashQuery ⟨((Decoder.bits.pair Decoder.bits).decode sig).1, pk, msg⟩) =
      encProd encBits encBits (msg, ((Decoder.bits.pair Decoder.bits).decode sig).1) :=
    eddsaToSchnorrQuery_encEdDSAHashQuery _ _ _
  rw [hq] at hver
  rw [← hver, PMF.bind_map]
  rfl

private lemma length_bits_mono {a b : ℕ} (hab : a ≤ b) : a.bits.length ≤ b.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size hab

/-- Every polynomial-length group description schedule admits a polynomial reply-length cap
dominating both `width n`-bit challenges and encoded native Schnorr/EdDSA signatures. -/
theorem exists_poly_replyCap {F : PrimeOrderGroupFamily} {description : ℕ → F.Desc}
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ (c e : ℕ), ∀ n,
      ∀ keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n (description n))).support,
      ∀ msg (r : ZMod (F.order (description n))) (cBit : BitString (width n)),
        (encProd encBits encBits
          (F.schnorrSignCoins (description n, keys.2, msg, F.encScalar (description n) r,
            List.ofFn cBit))).length ≤ width n + c * (n + 1) ^ e := by
  obtain ⟨genC, genD, hgenLen⟩ := F.isPPTOn_schnorrSigKeyGen.length_le
  obtain ⟨ordC, ordD, hordLen⟩ := F.computableInPolyTime_order.isPPTOn.length_le
  obtain ⟨sigC, sigD, hsigLen⟩ := F.computableInPolyTime_schnorrSignCoins.isPPTOn.length_le
  obtain ⟨wC, wD, hwLen⟩ := hwidth.isPPTOn.length_le
  let bSk (n : ℕ) := genC * (2 * n + 2 + (F.encDesc (description n)).length + 1) ^ genD
  let bR (n : ℕ) := ordC * ((F.encDesc (description n)).length + 1) ^ ordD
  let bW (n : ℕ) := wC * (n + 1) ^ wD
  let bArg (n : ℕ) :=
    2 * (F.encDesc (description n)).length + 2 + (2 * bSk n + 2 + (2 + (2 * bR n + 2 + bW n)))
  have hpoly : PolynomiallyBounded fun n => sigC * (bArg n + 1) ^ sigD := by
    have : PolynomiallyBounded bSk := by
      dsimp only [bSk]
      fun_prop
    have : PolynomiallyBounded bR := by
      dsimp only [bR]
      fun_prop
    have : PolynomiallyBounded bW := by
      dsimp only [bW]
      fun_prop
    have : PolynomiallyBounded fun n => bArg n + 1 := by
      dsimp only [bArg]
      fun_prop
    exact (PolynomiallyBounded.const sigC).mul (this.pow sigD)
  obtain ⟨c, e, hce⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨c, e, fun n keys hkeys msg r cBit => ?_⟩
  have hignore :
      F.schnorrSignCoins (description n, keys.2, msg, F.encScalar (description n) r,
        List.ofFn cBit) =
      F.schnorrSignCoins (description n, keys.2, [], F.encScalar (description n) r,
        List.ofFn cBit) := rfl
  rw [hignore]
  have hlenOut := hsigLen (description n, keys.2, [], F.encScalar (description n) r, List.ofFn cBit)
    (F.schnorrSignCoins (description n, keys.2, [], F.encScalar (description n) r, List.ofFn cBit))
    (by simp)
  have hsk : keys.2.length ≤ bSk n := by
    refine (length_le_encProd_right encBits encBits keys).trans
      ((hgenLen (n, description n) keys hkeys).trans ?_)
    simp only [bSk, length_encProd, encUnary_apply, List.length_replicate]
    gcongr
    omega
  have hr : (F.encScalar (description n) r).length ≤ bR n := by
    have : NeZero (F.order (description n)) := ⟨(F.prime_order (description n)).ne_zero⟩
    exact (length_bits_mono (ZMod.val_lt r).le).trans
      (hordLen (description n) (F.order (description n)) (by simp))
  have hw : width n ≤ bW n := by
    simpa only [bW, encUnary_apply, List.length_replicate] using hwLen n (width n) (by simp)
  have harg : (encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits encBits)))
      (description n, keys.2, [], F.encScalar (description n) r, List.ofFn cBit)).length ≤
      bArg n := by
    simp only [bArg, length_encProd, coe_encBits, id_eq, List.length_nil, List.length_ofFn]
    omega
  exact ((hlenOut.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right harg 1) _))).trans (hce n)).trans (Nat.le_add_left _ _)

/-- **Certified Uniform Strict-PPT EUF-CMA Security of EdDSA under `DiscreteLog`**:
under the same group-family and challenge-width assumptions as
`PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme`, `eddsaNativeROMScheme`
(with RFC 8032 public-key-binding `H(R ∥ pk ∥ msg)`) is EUF-CMA secure in the random-oracle model
against every uniform strict oracle-PPT word forger via the explicit certified reduction
`eddsaToSchnorrForger`. -/
theorem eufCma_eddsaNativeROMScheme {F : PrimeOrderGroupFamily} {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => eddsaNativeROMScheme F n (description n) (width n)) := by
  obtain ⟨c, e, hcapBound⟩ := exists_poly_replyCap hdescription hwidth
  let cap : ℕ → ℕ := fun n => width n + c * (n + 1) ^ e
  have hcap : ComputableInPolyTime cap encUnary encUnary := by
    dsimp only [cap]
    realize_ppt
  have hschnorr := PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme
    hDL hdescription hwidth hwq hchallenge
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  have hred := hschnorr.negligible (eddsaToSchnorrForger cap program)
    (isOraclePPT_eddsaToSchnorrForger hcap hprogram)
  refine hred.congr fun n => ?_
  rw [wordEufCmaGame_eddsaNativeROMScheme_eq F n (description n) (width n) cap
    (Nat.le_add_right _ _) (hcapBound n)]
  rfl

/-! ### 2. Canonical Typed EdDSA Scheme -/

section TypedEdDSA

variable {q : ℕ} [Fact q.Prime] {G C M : Type} [AddCommGroup G] [Module (ZMod q) G]
  [DecidableEq G] [DecidableEq M] [Fintype C] [Nonempty C]

/-- Canonical prime-order typed EdDSA signature scheme in the random-oracle model:
keys lie in the prime-order group `G` (`pk = sk • g`), responses are canonical scalars
`S : ZMod q` (enforcing `S < q`), and the random oracle hashes `(R, pk, m)` in RFC 8032 order. -/
noncomputable def eddsaTypedROMScheme (ι : C ↪ ZMod q) (g : G) :
    Scheme G (ZMod q × G) M (G × ZMod q) (G × G × M) C where
  keyGen := (schnorrKeyGen (q := q) g).map fun key => (key.2, key)
  SignCoins := G × (schnorr ι g).State
  signCoins sk _ := (schnorr ι g).commit sk.1 sk.2
  sign sk m coins :=
    (fun c => (coins.1, (schnorr ι g).respond sk.1 sk.2 coins.2 c)) <$>
      OracleComp.query (spec := fun _ : G × G × M => C) (coins.1, sk.2, m)
  verify pk m σ :=
    (fun c => (schnorr ι g).verify pk σ.1 c σ.2) <$>
      OracleComp.query (spec := fun _ : G × G × M => C) (σ.1, pk, m)

/-- Completeness of `eddsaTypedROMScheme`: every honest signature verifies. -/
theorem eddsaTypedROMScheme_correct (ι : C ↪ ZMod q) (g : G) :
    (eddsaTypedROMScheme (M := M) ι g).Correct := by
  intro _ hkeys m coins hcoins _ _ hsigned _ hverified
  simp only [eddsaTypedROMScheme, PMF.mem_support_map_iff] at hkeys
  obtain ⟨⟨sk, pk⟩, hsk, hEq⟩ := hkeys
  have hpk : pk = sk • g := (mem_support_schnorrKeyGen hsk).symm
  cases hEq
  simp only [eddsaTypedROMScheme, OracleComp.interpret_map, OracleComp.interpret_query,
    StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hsigned hverified
  obtain ⟨⟨c, cache₁⟩, hr, hsigEq⟩ := hsigned
  obtain ⟨r', hr', hverEq⟩ := hverified
  cases hsigEq
  cases hverEq
  have hlk := (RandomOracle.mem_support_memoize_lookup _ _
    (by simpa only [ROMSignature.oracle, StateT.run] using hr)).1
  have hr'Eq : r' = (c, cache₁) := by
    change r' ∈ (ROMSignature.oracle C (coins.1, pk, m) cache₁).support at hr'
    rw [ROMSignature.oracle, memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hr'
    exact hr'
  subst hr'Eq
  exact schnorr_complete.accepts_of_mem_support_commit hpk.symm hcoins c

/-- Instantiation of `eddsaTypedROMScheme` on the prime-order subgroup `Ed25519Subgroup` of
`Ed25519` (`q = ell25519`, base point `Ed25519.basePoint`). -/
noncomputable abbrev ed25519SubgroupROMScheme {C M : Type}
    (ι : C ↪ ZMod Ed25519.ell25519) :
    Scheme Ed25519.Ed25519Subgroup (ZMod Ed25519.ell25519 × Ed25519.Ed25519Subgroup) M
      (Ed25519.Ed25519Subgroup × ZMod Ed25519.ell25519)
      (Ed25519.Ed25519Subgroup × Ed25519.Ed25519Subgroup × M) C :=
  eddsaTypedROMScheme ι ⟨Ed25519.basePoint, AddSubgroup.mem_zmultiples Ed25519.basePoint⟩

end TypedEdDSA

/-! ### 3. BUFF Security (`MBS`, `CEO`, `DEO`, `NR`) and Missing-PK-Binding Counterexample -/

section BUFF

variable {q : ℕ} [Fact q.Prime] {G C M : Type} [AddCommGroup G] [Module (ZMod q) G]
  [DecidableEq G] [DecidableEq M] [Fintype C] [Nonempty C]

/-- Bad cache event underlying EdDSA BUFF security (`MBS`, `CEO`, `DEO`): two distinct random-oracle
queries `(R₁, pk₁, m₁) ≠ (R₂, pk₂, m₂)` with nonzero public keys `pk₁ ≠ 0` and `pk₂ ≠ 0` yield
equal challenge terms `ι c₁ • pk₁ = ι c₂ • pk₂`. -/
private def EdDSABuffBad (ι : C ↪ ZMod q) (cache : List ((G × G × M) × C)) : Prop :=
  ∃ e₁ ∈ cache, ∃ e₂ ∈ cache,
    e₁.1 ≠ e₂.1 ∧ e₁.1.2.1 ≠ 0 ∧ e₂.1.2.1 ≠ 0 ∧ ι e₁.2 • e₁.1.2.1 = ι e₂.2 • e₂.1.2.1

omit [DecidableEq G] [Fintype C] [Nonempty C] in
/-- For a nonzero element `pk` of a prime-order `ZMod q`-module, `c ↦ ι c • pk` is injective. -/
private lemma smul_embedding_injective (ι : C ↪ ZMod q) {pk : G} (hpk : pk ≠ 0) :
    Function.Injective fun c : C => ι c • pk := fun _ _ h =>
  ι.injective (smul_left_injective (ZMod q) hpk h)

/-- Single-step bad-event probability for `EdDSABuffBad`: from a good cache, one query to
`memoize (fun _ => PMF.uniformOfFintype C)` triggers `EdDSABuffBad` with probability at most
`cache.length / |C|`. -/
private theorem step_eddsaBuffBad_le (ι : C ↪ ZMod q) (key : G × G × M)
    (cache : List ((G × G × M) × C)) (hgood : ¬EdDSABuffBad ι cache) :
    (memoize (fun _ => PMF.uniformOfFintype C) key cache).toOuterMeasure
      {x | EdDSABuffBad ι x.2} ≤ cache.length * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  cases hlk : cache.lookup key with
  | some c =>
    simp [memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure, hgood]
  | none =>
    have hmap : (PMF.uniformOfFintype C >>= fun c => pure (c, (key, c) :: cache)) =
        (PMF.uniformOfFintype C).map fun c => (c, (key, c) :: cache) := PMF.bind_pure_comp _ _
    rw [memoize_of_none _ _ _ hlk, hmap, PMF.toOuterMeasure_map_apply]
    by_cases hpk : key.2.1 = 0
    · have hempty : (fun c => (c, (key, c) :: cache)) ⁻¹' {x | EdDSABuffBad ι x.2} = ∅ := by
        ext c
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨e₁, he₁, e₂, he₂, hne, h1, h2, heq⟩
        rcases List.mem_cons.mp he₁ with rfl | he₁' <;>
          rcases List.mem_cons.mp he₂ with rfl | he₂'
        · exact hne rfl
        · exact h1 hpk
        · exact h2 hpk
        · exact hgood ⟨e₁, he₁', e₂, he₂', hne, h1, h2, heq⟩
      simp [hempty]
    · have hsub : (fun c => (c, (key, c) :: cache)) ⁻¹' {x | EdDSABuffBad ι x.2} ⊆
          {c : C | ι c • key.2.1 ∈ cache.map fun e => ι e.2 • e.1.2.1} := by
        intro c ⟨e₁, he₁, e₂, he₂, hne, h1, h2, heq⟩
        simp only [Set.mem_ofPred_eq, List.mem_map]
        rcases List.mem_cons.mp he₁ with rfl | he₁' <;>
          rcases List.mem_cons.mp he₂ with rfl | he₂'
        · exact absurd rfl hne
        · exact ⟨e₂, he₂', heq.symm⟩
        · exact ⟨e₁, he₁', heq⟩
        · exact absurd ⟨e₁, he₁', e₂, he₂', hne, h1, h2, heq⟩ hgood
      refine (MeasureTheory.measure_mono hsub).trans ?_
      have hpoint (y : G) :
          (PMF.uniformOfFintype C).toOuterMeasure {c : C | ι c • key.2.1 = y} ≤
            (Fintype.card C : ℝ≥0∞)⁻¹ := by
        classical
        have hcard : (Finset.univ.filter fun c : C => ι c • key.2.1 = y).card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha b hb =>
            smul_embedding_injective ι hpk
              ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        rw [Probability.PMF.toOuterMeasure_uniformOfFintype]
        calc ((Finset.univ.filter fun c : C => c ∈ {c : C | ι c • key.2.1 = y}).card : ℝ≥0∞) *
              (Fintype.card C : ℝ≥0∞)⁻¹
            ≤ 1 * (Fintype.card C : ℝ≥0∞)⁻¹ := by
              gcongr
              exact_mod_cast hcard
          _ = (Fintype.card C : ℝ≥0∞)⁻¹ := one_mul _
      simpa only [List.length_map] using
        Probability.PMF.toOuterMeasure_mem_list_le (PMF.uniformOfFintype C)
          (fun c : C => ι c • key.2.1) hpoint (cache.map fun e => ι e.2 • e.1.2.1)

/-- General `q`-query triangular union bound for `EdDSABuffBad`: any adaptive randomized program
making at most `Q` random-oracle queries starting from an empty cache triggers `EdDSABuffBad` with
probability at most `Q.choose 2 / |C|`. -/
private theorem toOuterMeasure_eddsaBuffBad_le (ι : C ↪ ZMod q) {α : Type}
    {prog : ProbOracleComp (fun _ : G × G × M => C) α} {Q : ℕ}
    (hQ : prog.IsQueryBounded Q) :
    (ProbOracleComp.runWith (memoize (fun _ => PMF.uniformOfFintype C)) prog []).toOuterMeasure
      {x | EdDSABuffBad ι x.2} ≤ (Q.choose 2 : ℝ≥0∞) / Fintype.card C := by
  have h := ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (handler := memoize (fun _ : G × G × M => PMF.uniformOfFintype C))
    (bad := EdDSABuffBad ι) List.length (Fintype.card C : ℝ≥0∞)⁻¹
    (step_eddsaBuffBad_le ι)
    (fun key c _ _ hx _ => RandomOracle.length_le_of_mem_support_memoize _ key c hx)
    hQ (by rintro ⟨e, he, _⟩; exact List.not_mem_nil he)
  simpa only [List.length_nil, mul_zero, zero_add, div_eq_mul_inv] using h

/-- Unified BUFF collision experiment (covering malicious-key MBS, CEO, and DEO simultaneously):
the adversary `A` queries the random oracle `H : G × G × M → C` and outputs
`(pk₁, pk₂, m₁, m₂, (R, S))`, winning if `pk₁ ≠ 0`, `pk₂ ≠ 0`, `(pk₁, m₁) ≠ (pk₂, m₂)`, and
`(R, S)` verifies under both `(pk₁, m₁)` and `(pk₂, m₂)`. -/
noncomputable def eddsaBuffCollisionGame (ι : C ↪ ZMod q) (g : G)
    (A : ProbOracleComp (fun _ : G × G × M => C) (G × G × M × M × (G × ZMod q))) : Game :=
  (ProbOracleComp.runWith (ROMSignature.oracle C) (do
    let (pk₁, pk₂, m₁, m₂, (R, S)) ← A
    let c₁ ← ProbOracleComp.query (R, pk₁, m₁)
    let c₂ ← ProbOracleComp.query (R, pk₂, m₂)
    return decide (pk₁ ≠ 0 ∧ pk₂ ≠ 0 ∧ (pk₁, m₁) ≠ (pk₂, m₂)) &&
      (schnorr ι g).verify pk₁ R c₁ S && (schnorr ι g).verify pk₂ R c₂ S) []).map Prod.fst

/-- **Unified BUFF ROM Bound (covers malicious-key MBS, CEO, and DEO):** any `Qro`-query randomized
adversary wins `eddsaBuffCollisionGame` with probability at most `(Qro + 2).choose 2 / |C|`. -/
theorem eddsa_buffCollision_rom_le (ι : C ↪ ZMod q) (g : G)
    {A : ProbOracleComp (fun _ : G × G × M => C) (G × G × M × M × (G × ZMod q))} {Qro : ℕ}
    (hQ : A.IsQueryBounded Qro) :
    (Game.succProbability (eddsaBuffCollisionGame ι g A) : ℝ) ≤
      ((Qro + 2).choose 2 : ℝ) / Fintype.card C := by
  let prog : ProbOracleComp (fun _ : G × G × M => C) Bool := do
    let (pk₁, pk₂, m₁, m₂, (R, S)) ← A
    let c₁ ← ProbOracleComp.query (R, pk₁, m₁)
    let c₂ ← ProbOracleComp.query (R, pk₂, m₂)
    return decide (pk₁ ≠ 0 ∧ pk₂ ≠ 0 ∧ (pk₁, m₁) ≠ (pk₂, m₂)) &&
      (schnorr ι g).verify pk₁ R c₁ S && (schnorr ι g).verify pk₂ R c₂ S
  have hprogQ : prog.IsQueryBounded (Qro + 2) := by
    refine hQ.bind fun ⟨pk₁, pk₂, m₁, m₂, R, S⟩ => ?_
    change OracleComp.IsCostBounded _ _ (1 + (1 + 0))
    exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
  have hbad := toOuterMeasure_eddsaBuffBad_le ι hprogQ
  have hwin_le :
      (eddsaBuffCollisionGame ι g A) true ≤
        (ProbOracleComp.runWith (ROMSignature.oracle C) prog []).toOuterMeasure
          {x | EdDSABuffBad ι x.2} := by
    change ((ProbOracleComp.runWith (ROMSignature.oracle C) prog []).map Prod.fst) true ≤ _
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun ⟨b, cache⟩ => ?_
    by_cases hmem : (b, cache) ∈ (ProbOracleComp.runWith (ROMSignature.oracle C) prog []).support
    · by_cases hb : (b, cache) ∈ Prod.fst ⁻¹' {true}
      · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hb
        subst hb
        have hbadMem : EdDSABuffBad ι cache := by
          simp only [prog, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
          obtain ⟨⟨⟨pk₁, pk₂, m₁, m₂, R, S⟩, cache₀⟩, -,
            ⟨c₁, cache₁⟩, hc₁, ⟨c₂, cache₂⟩, hc₂, hEq⟩ := hmem
          obtain ⟨hres, rfl⟩ := Prod.mk.inj hEq
          have hlk1 := RandomOracle.mem_support_memoize_lookup _ _ hc₁
          have hlk2 := RandomOracle.mem_support_memoize_lookup _ _ hc₂
          have hmem1 : ((R, pk₁, m₁), c₁) ∈ cache :=
            List.mem_of_lookup_eq_some (hlk2.2.1 _ _ hlk1.1)
          have hmem2 : ((R, pk₂, m₂), c₂) ∈ cache := List.mem_of_lookup_eq_some hlk2.1
          have hres' : (pk₁ ≠ 0 ∧ pk₂ ≠ 0 ∧ (pk₁, m₁) ≠ (pk₂, m₂)) ∧
              (schnorr ι g).verify pk₁ R c₁ S = true ∧
              (schnorr ι g).verify pk₂ R c₂ S = true := by
            simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hres.symm
          obtain ⟨⟨hpk1, hpk2, hdiff⟩, hacc1, hacc2⟩ := hres'
          have h1 := schnorr_accepts_iff.mp hacc1
          have h2 := schnorr_accepts_iff.mp hacc2
          have hqne : (R, pk₁, m₁) ≠ (R, pk₂, m₂) := fun h => hdiff (Prod.mk.inj h).2
          exact ⟨((R, pk₁, m₁), c₁), hmem1, ((R, pk₂, m₂), c₂), hmem2, hqne, hpk1, hpk2,
            add_left_cancel (h1.symm.trans h2)⟩
        simp [Set.indicator, hbadMem]
      · simp [Set.indicator, hb]
    · have hz : (ProbOracleComp.runWith (ROMSignature.oracle C) prog []) (b, cache) = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr hmem
      simp [Set.indicator, hz]
  have hle : (eddsaBuffCollisionGame ι g A) true ≤
      ((Qro + 2).choose 2 : ℝ≥0∞) / Fintype.card C := hwin_le.trans hbad
  rw [Game.coe_succProbability]
  have hreal := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).mpr hle
  ennreal_to_real at hreal
  exact hreal

/-- **MBS (Message-Bound Signatures) game**: adversary chooses a nonzero `pk`, distinct messages
`m₁ ≠ m₂`, and a single signature `(R, S)` verifying under both `(pk, m₁)` and `(pk, m₂)`. -/
noncomputable def eddsaMBSGame (ι : C ↪ ZMod q) (g : G)
    (A : ProbOracleComp (fun _ : G × G × M => C) (G × M × M × (G × ZMod q))) : Game :=
  eddsaBuffCollisionGame ι g
    (A.map fun (pk, m₁, m₂, σ) => (pk, pk, m₁, m₂, σ))

/-- **CEO (Conservative Exclusive Ownership) game**: adversary chooses distinct nonzero keys
`pk₁ ≠ pk₂`, a message `m`, and a signature `(R, S)` verifying under both `(pk₁, m)` and `(pk₂, m)`.
-/
noncomputable def eddsaCEOGame (ι : C ↪ ZMod q) (g : G)
    (A : ProbOracleComp (fun _ : G × G × M => C) (G × G × M × (G × ZMod q))) : Game :=
  eddsaBuffCollisionGame ι g
    (A.map fun (pk₁, pk₂, m, σ) => (pk₁, pk₂, m, m, σ))

/-- **DEO (Destructive Exclusive Ownership) game**: adversary chooses distinct nonzero keys
`pk₁ ≠ pk₂`, distinct messages `m₁ ≠ m₂`, and a single signature `(R, S)` verifying under both
`(pk₁, m₁)` and `(pk₂, m₂)`. -/
noncomputable def eddsaDEOGame (ι : C ↪ ZMod q) (g : G)
    (A : ProbOracleComp (fun _ : G × G × M => C) (G × G × M × M × (G × ZMod q))) : Game :=
  (ProbOracleComp.runWith (ROMSignature.oracle C) (do
    let (pk₁, pk₂, m₁, m₂, (R, S)) ← A
    let c₁ ← ProbOracleComp.query (R, pk₁, m₁)
    let c₂ ← ProbOracleComp.query (R, pk₂, m₂)
    return decide (pk₁ ≠ 0 ∧ pk₂ ≠ 0 ∧ pk₁ ≠ pk₂ ∧ m₁ ≠ m₂) &&
      (schnorr ι g).verify pk₁ R c₁ S && (schnorr ι g).verify pk₂ R c₂ S) []).map Prod.fst

/-- **EdDSA MBS ROM Bound**: any `Qro`-query adversary breaks Message-Bound Signatures (even for a
maliciously chosen nonzero `pk`) with probability at most `(Qro + 2).choose 2 / |C|`. -/
theorem eddsa_mbs_rom_le (ι : C ↪ ZMod q) (g : G)
    {A : ProbOracleComp (fun _ : G × G × M => C) (G × M × M × (G × ZMod q))} {Qro : ℕ}
    (hQ : A.IsQueryBounded Qro) :
    (Game.succProbability (eddsaMBSGame ι g A) : ℝ) ≤
      ((Qro + 2).choose 2 : ℝ) / Fintype.card C :=
  eddsa_buffCollision_rom_le ι g ((OracleComp.isCostBounded_map_iff _ _ _).mpr hQ)

/-- **EdDSA CEO ROM Bound**: any `Qro`-query adversary breaks Conservative Exclusive Ownership
(even for maliciously chosen nonzero keys `pk₁ ≠ pk₂`) with probability at most
`(Qro + 2).choose 2 / |C|`. -/
theorem eddsa_ceo_rom_le (ι : C ↪ ZMod q) (g : G)
    {A : ProbOracleComp (fun _ : G × G × M => C) (G × G × M × (G × ZMod q))} {Qro : ℕ}
    (hQ : A.IsQueryBounded Qro) :
    (Game.succProbability (eddsaCEOGame ι g A) : ℝ) ≤
      ((Qro + 2).choose 2 : ℝ) / Fintype.card C :=
  eddsa_buffCollision_rom_le ι g ((OracleComp.isCostBounded_map_iff _ _ _).mpr hQ)

/-- **EdDSA DEO ROM Bound**: any `Qro`-query adversary breaks Destructive Exclusive Ownership
(`pk₁ ≠ pk₂` and `m₁ ≠ m₂`, even for maliciously chosen nonzero keys) with probability at most
`(Qro + 2).choose 2 / |C|`. -/
theorem eddsa_deo_rom_le (ι : C ↪ ZMod q) (g : G)
    {A : ProbOracleComp (fun _ : G × G × M => C) (G × G × M × M × (G × ZMod q))} {Qro : ℕ}
    (hQ : A.IsQueryBounded Qro) :
    (Game.succProbability (eddsaDEOGame ι g A) : ℝ) ≤
      ((Qro + 2).choose 2 : ℝ) / Fintype.card C := by
  have hle : (eddsaDEOGame ι g A) true ≤ (eddsaBuffCollisionGame ι g A) true := by
    simp only [eddsaDEOGame, eddsaBuffCollisionGame, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_apply, PMF.pure_apply]
    gcongr with x y z
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      simp only [eq_comm (a := true), Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      exact h2 ⟨⟨⟨h1.1.1.1, h1.1.1.2.1, fun hp => h1.1.1.2.2.1 (Prod.mk.inj hp).1⟩, h1.1.2⟩, h1.2⟩
    · exact zero_le
    · exact le_rfl
  have hreal : (Game.succProbability (eddsaDEOGame ι g A) : ℝ) ≤
      (Game.succProbability (eddsaBuffCollisionGame ι g A) : ℝ) := by
    rw [Game.coe_succProbability, Game.coe_succProbability]
    exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mpr hle
  exact hreal.trans (eddsa_buffCollision_rom_le ι g hQ)

/-- Post-adversary verification step of the Non-Resignability ROM game on an adversary output
`(pk₂, (R₂, S₂))`: rejects if `pk₂ = 0` or `pk₂ = pk₁`, otherwise queries `H(R₂, pk₂, m)` and
checks `(schnorr ι g).verify pk₂ R₂ c₂ S₂`. -/
private noncomputable def eddsaNRStep (ι : C ↪ ZMod q) (g : G) (pk₁ : G) (m : M)
    (out : G × (G × ZMod q)) : ProbOracleComp (fun _ : G × G × M => C) Bool :=
  if out.1 ≠ 0 ∧ out.1 ≠ pk₁ then do
    let c₂ ← ProbOracleComp.query (out.2.1, out.1, m)
    return (schnorr ι g).verify out.1 out.2.1 c₂ out.2.2
  else
    return false

/-- Post-adversary verification wrapper of the Non-Resignability ROM game. -/
private noncomputable def eddsaNRCheck (ι : C ↪ ZMod q) (g : G) (pk₁ : G) (m : M)
    (B : ProbOracleComp (fun _ : G × G × M => C) (G × (G × ZMod q))) :
    ProbOracleComp (fun _ : G × G × M => C) Bool :=
  B >>= eddsaNRStep ι g pk₁ m

/-- **NR (Non-Resignability) ROM game** (Cremers et al., IEEE S&P 2021): samples a hidden message
`m ← μ`, generates an honest keypair `(pk₁, sk₁) ← (eddsaTypedROMScheme ι g).keyGen`, produces an
honest signature `σ₁ ← Sign(sk₁, m)` in the shared random-oracle cache, and gives `(pk₁, σ₁)` to
the adversary `A`. The adversary queries the shared random oracle and outputs `(pk₂, (R₂, S₂))`,
winning if `pk₂ ≠ 0`, `pk₂ ≠ pk₁`, and `(R₂, S₂)` verifies on the hidden message `m` under `pk₂`.
-/
noncomputable def eddsaNRGame (ι : C ↪ ZMod q) (g : G) (μ : PMF M)
    (A : G → (G × ZMod q) → ProbOracleComp (fun _ : G × G × M => C) (G × (G × ZMod q))) : Game :=
  μ.bind fun m =>
    (eddsaTypedROMScheme (M := M) ι g).keyGen.bind fun (pk₁, sk₁) =>
      ((eddsaTypedROMScheme (M := M) ι g).signCoins sk₁ m).bind fun coins =>
        ((OracleComp.interpret (ROMSignature.oracle C)
            ((eddsaTypedROMScheme (M := M) ι g).sign sk₁ m coins)).run []).bind fun (σ₁, cache₁) =>
          (ProbOracleComp.runWith (ROMSignature.oracle C)
            (eddsaNRCheck ι g pk₁ m (A pk₁ σ₁)) cache₁).map Prod.fst

/-- Exact Schnorr HVZK simulation of the honest signing prefix in `eddsaNRGame`: sampling
`(pk₁, sk₁)` and signing `m` produces the same joint distribution on `(pk₁, σ₁, cache₁)` as
sampling `(x, c₁, S₁)` independently of `m` and programming `((S₁ • g - ι c₁ • pk₁, pk₁, m), c₁)`.
-/
private lemma eddsaNRGame_eq_hvzk (ι : C ↪ ZMod q) (g : G) (μ : PMF M)
    (A : G → (G × ZMod q) → ProbOracleComp (fun _ : G × G × M => C) (G × (G × ZMod q))) :
    eddsaNRGame ι g μ A =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype C).bind fun c₁ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun S₁ =>
            let pk₁ := x • g
            let R₁ := S₁ • g - ι c₁ • pk₁
            μ.bind fun m =>
              (ProbOracleComp.runWith (ROMSignature.oracle C)
                (eddsaNRCheck ι g pk₁ m (A pk₁ (R₁, S₁))) [((R₁, pk₁, m), c₁)]).map Prod.fst := by
  have hinner (m : M) :
      ((eddsaTypedROMScheme (M := M) ι g).keyGen.bind fun (pk₁, sk₁) =>
        ((eddsaTypedROMScheme (M := M) ι g).signCoins sk₁ m).bind fun coins =>
          ((OracleComp.interpret (ROMSignature.oracle C)
              ((eddsaTypedROMScheme (M := M) ι g).sign sk₁ m coins)).run []).bind
            fun (σ₁, cache₁) =>
              (ProbOracleComp.runWith (ROMSignature.oracle C)
                (eddsaNRCheck ι g pk₁ m (A pk₁ σ₁)) cache₁).map Prod.fst) =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype C).bind fun c₁ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun S₁ =>
            let pk₁ := x • g
            let R₁ := S₁ • g - ι c₁ • pk₁
            (ProbOracleComp.runWith (ROMSignature.oracle C)
              (eddsaNRCheck ι g pk₁ m (A pk₁ (R₁, S₁))) [((R₁, pk₁, m), c₁)]).map Prod.fst := by
    simp only [eddsaTypedROMScheme, schnorrKeyGen, schnorr, SigmaProtocol.linear,
      OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map, PMF.monad_map_eq_map,
      PMF.bind_map, id_eq]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    dsimp only [Function.comp_def, StateT.run]
    simp only [ROMSignature.oracle, memoize_of_none _ _ [] rfl, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun c₁ => ?_)
    refine (Probability.PMF.uniformOfFintype_bind_equiv (Equiv.subRight (ι c₁ * x)) _).symm.trans
      (congrArg (PMF.bind _) (funext fun S₁ => ?_))
    have hR : (S₁ - ι c₁ * x) • g = S₁ • g - ι c₁ • (x • g) := by
      rw [sub_smul, mul_smul]
    simp only [Equiv.subRight_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      sub_add_cancel, hR]
  rw [eddsaNRGame]
  simp_rw [hinner]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun c₁ => ?_)
  exact PMF.bind_comm _ _ _

/-- Pointwise single-message bound for the HVZK-programmed NR check: via single-point ROM
programming (`RandomOracle.programmed_bounds_prob`), starting from `[((R₁, pk₁, m), c₁)]` adds at
most the probability that `B` queries `m`, and in the unprogrammed game `B` wins with probability at
most `Pr[B queries m] + 1 / |C|`. -/
private lemma eddsa_nr_programmed_le (ι : C ↪ ZMod q) (g : G) (pk₁ R₁ : G) (c₁ : C) (m : M)
    (B : ProbOracleComp (fun _ : G × G × M => C) (G × (G × ZMod q))) :
    ((ProbOracleComp.runWith (ROMSignature.oracle C)
        (eddsaNRCheck ι g pk₁ m B) [((R₁, pk₁, m), c₁)]).map Prod.fst) true ≤
      2 * (ProbOracleComp.runWith (ROMSignature.oracle C) B []).toOuterMeasure
        {x | ∃ e ∈ x.2, e.1.2.2 = m} + (Fintype.card C : ℝ≥0∞)⁻¹ := by
  let law := PMF.uniformOfFintype C
  let q₀ : G × G × M := (R₁, pk₁, m)
  unfold ROMSignature.oracle
  rw [RandomOracle.runWith_memoize_map_fst_eq_answer,
    RandomOracle.ofList_cons, RandomOracle.ofList_nil]
  refine (RandomOracle.programmed_bounds_prob law (eddsaNRCheck ι g pk₁ m B) q₀ c₁ true).1.trans ?_
  rw [← RandomOracle.ofList_nil, ← RandomOracle.runWith_memoize_map_fst_eq_answer]
  let hit := (ProbOracleComp.runWith (memoize fun _ => law) B []).toOuterMeasure
    {x | ∃ e ∈ x.2, e.1.2.2 = m}
  refine (add_le_add (b := hit + (Fintype.card C : ℝ≥0∞)⁻¹) (d := hit) ?_ ?_).trans_eq
    (by rw [two_mul, add_right_comm])
  · rw [eddsaNRCheck, ProbOracleComp.runWith_bind, PMF.map_bind, PMF.bind_apply]
    refine (tsum_le_tsum (g := fun x => (ProbOracleComp.runWith (memoize fun _ => law) B []) x *
        ((if ∃ e ∈ x.2, e.1.2.2 = m then 1 else 0) + (Fintype.card C : ℝ≥0∞)⁻¹))
      fun ⟨⟨pk₂, R₂, S₂⟩, cache⟩ => mul_le_mul_of_nonneg_left ?_ zero_le).trans ?_
    · by_cases hhit : ∃ e ∈ cache, e.1.2.2 = m
      · exact (PMF.coe_le_one _ _).trans (by simp [hhit])
      · unfold eddsaNRStep
        split_ifs with hne
        · have hnone : cache.lookup (R₂, pk₂, m) = none := List.lookup_eq_none_iff.mpr fun e he =>
            bne_iff_ne.mpr fun heq => hhit ⟨e, he, (congrArg (fun p => p.2.2) heq).symm⟩
          simp only [zero_add, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, memoize_of_none _ _ _ hnone, pmf_norm]
          classical
          rw [show (law.bind fun c₂ => PMF.pure ((schnorr ι g).verify pk₂ R₂ c₂ S₂)) =
              law.map fun c₂ => (schnorr ι g).verify pk₂ R₂ c₂ S₂ from PMF.bind_pure_comp _ _,
            ← PMF.toOuterMeasure_apply_singleton,
            PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype]
          have hcard : (Finset.univ.filter fun c : C =>
              c ∈ (fun c => (schnorr ι g).verify pk₂ R₂ c S₂) ⁻¹' {true}).card ≤ 1 :=
            Finset.card_le_one.mpr fun a ha b hb => smul_embedding_injective ι hne.1
              (add_left_cancel ((schnorr_accepts_iff.mp (Finset.mem_filter.mp ha).2).symm.trans
                (schnorr_accepts_iff.mp (Finset.mem_filter.mp hb).2)))
          simpa only [Nat.cast_one, one_mul] using
            mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ≥0∞).mpr hcard) zero_le
        · simp [ProbOracleComp.runWith_pure]
    · simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      gcongr
      dsimp only [hit]
      rw [PMF.toOuterMeasure_apply]
      exact le_of_eq (tsum_congr fun x => by
        by_cases hx : ∃ e ∈ x.2, e.1.2.2 = m <;> simp [Set.indicator, hx])
  · refine (?_ : _ ≤ (ProbOracleComp.runWith (RandomOracle.answer fun _ => law) B
        (fun _ => none)).toOuterMeasure {r | r.2 q₀ ≠ none}).trans ?_
    · rw [eddsaNRCheck, ProbOracleComp.runWith_bind, PMF.toOuterMeasure_bind_apply,
        PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun ⟨⟨pk₂, R₂, S₂⟩, c⟩ => ?_
      by_cases hc : c q₀ = none
      · have hz : (ProbOracleComp.runWith (RandomOracle.answer fun _ => law)
            (eddsaNRStep ι g pk₁ m (pk₂, R₂, S₂)) c).toOuterMeasure {r | r.2 q₀ ≠ none} = 0 := by
          refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr
            (Set.disjoint_left.mpr fun r hr hne => hne ?_)
          unfold eddsaNRStep at hr
          split_ifs at hr with hok
          · supp_cases hr [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              ProbOracleComp.runWith_pure] with ⟨⟨c₂, c'⟩, hc', -, rfl⟩
            exact RandomOracle.answer_none_of_ne _ hc'
              (fun h => hok.2 (Prod.mk.inj (Prod.mk.inj h).2).1.symm) hc
          · supp_cases hr [ProbOracleComp.runWith_pure] with ⟨-, rfl⟩
            exact hc
        simp [Set.indicator, hc, hz]
      · have hle1 : (ProbOracleComp.runWith (RandomOracle.answer fun _ => law)
            (eddsaNRStep ι g pk₁ m (pk₂, R₂, S₂)) c).toOuterMeasure {r | r.2 q₀ ≠ none} ≤ 1 :=
          (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
            (by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe])
        simpa [Set.indicator, hc] using mul_le_mul_of_nonneg_left hle1 zero_le
    · rw [← RandomOracle.ofList_nil, ← RandomOracle.run_interpret_memoize_prob,
        PMF.toOuterMeasure_map_apply]
      refine MeasureTheory.measure_mono fun x hx => ?_
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hx
      exact ⟨(q₀, v), List.mem_of_lookup_eq_some hv, rfl⟩

/-- **EdDSA Non-Resignability ROM Bound** (Cremers et al., IEEE S&P 2021): for any message law `μ`
with min-entropy bound `∀ m, (μ m).toNNReal ≤ δ` and any `Qro`-query ROM adversary `A` receiving an
honest key `pk₁` and honest signature `σ₁ ← Sign(sk₁, m)` on the hidden message `m`, `A` produces a
verifying signature `(R₂, S₂)` on `m` under any key `pk₂ ≠ 0`, `pk₂ ≠ pk₁` with probability at most
`2 * Qro * δ + 1 / |C|`. -/
theorem eddsa_nr_rom_le (ι : C ↪ ZMod q) (g : G) (μ : PMF M) {δ : ℝ≥0}
    (hμ : ∀ m, (μ m).toNNReal ≤ δ)
    {A : G → (G × ZMod q) → ProbOracleComp (fun _ : G × G × M => C) (G × (G × ZMod q))} {Qro : ℕ}
    (hQ : ∀ pk₁ σ₁, (A pk₁ σ₁).IsQueryBounded Qro) :
    (Game.succProbability (eddsaNRGame ι g μ A) : ℝ) ≤
      2 * (Qro : ℝ) * (δ : ℝ) + 1 / Fintype.card C := by
  have hμ' : ∀ m, μ m ≤ (δ : ℝ≥0∞) := fun m => by
    rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top μ m)]
    exact_mod_cast hμ m
  have havg : (eddsaNRGame ι g μ A) true ≤
      2 * (Qro : ℝ≥0∞) * (δ : ℝ≥0∞) + (Fintype.card C : ℝ≥0∞)⁻¹ := by
    rw [eddsaNRGame_eq_hvzk]
    simp only [PMF.bind_apply]
    refine (tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (tsum_le_tsum fun c₁ =>
      mul_le_mul_of_nonneg_left (tsum_le_tsum fun S₁ =>
        mul_le_mul_of_nonneg_left (c := 2 * (Qro : ℝ≥0∞) * (δ : ℝ≥0∞) + (Fintype.card C : ℝ≥0∞)⁻¹)
          ?_ zero_le) zero_le) zero_le).trans_eq
      (by simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    let pk₁ := x • g
    let R₁ := S₁ • g - ι c₁ • pk₁
    let B := A pk₁ (R₁, S₁)
    have hlen : ∀ y ∈ (ProbOracleComp.runWith (ROMSignature.oracle C) B []).support,
        y.2.length ≤ Qro := fun ⟨res, cache⟩ hy => Nat.le_of_add_right_le <|
      (hQ pk₁ (R₁, S₁)).run_interpret_invariant (ROMSignature.oracle C)
        (fun r s => s.length + r ≤ Qro) (fun _ _ h => by omega)
        (fun _ q s hs _ _ hstep => by
          have hle := RandomOracle.length_le_of_mem_support_memoize _ q s hstep
          dsimp only at hle
          omega)
        (s := []) (by simp) res cache (by rwa [← ProbOracleComp.runWith_eq_run_interpret])
    calc ∑' m, μ m * _
        ≤ ∑' m, μ m * (2 * (ProbOracleComp.runWith (ROMSignature.oracle C) B []).toOuterMeasure
            {y | ∃ e ∈ y.2, e.1.2.2 = m} + (Fintype.card C : ℝ≥0∞)⁻¹) :=
          tsum_le_tsum fun m => mul_le_mul_of_nonneg_left
            (eddsa_nr_programmed_le ι g pk₁ R₁ c₁ m B) zero_le
      _ = 2 * (∑' m, μ m * (ProbOracleComp.runWith (ROMSignature.oracle C) B []).toOuterMeasure
            {y | ∃ e ∈ y.2, e.1.2.2 = m}) + (Fintype.card C : ℝ≥0∞)⁻¹ := by
          simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ← mul_assoc,
            mul_comm _ (2 : ℝ≥0∞), mul_assoc, ENNReal.tsum_mul_left]
      _ ≤ 2 * ((Qro : ℝ≥0∞) * (δ : ℝ≥0∞)) + (Fintype.card C : ℝ≥0∞)⁻¹ := by
          gcongr
          simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          refine (tsum_le_tsum (g := fun y =>
            (ProbOracleComp.runWith (ROMSignature.oracle C) B []) y *
              ((Qro : ℝ≥0∞) * (δ : ℝ≥0∞))) fun y => ?_).trans
            (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
          by_cases hy : y ∈ (ProbOracleComp.runWith (ROMSignature.oracle C) B []).support
          · let S : Finset M := (y.2.map fun e => e.1.2.2).toFinset
            have hS : ∀ m, μ m * ({z : (G × (G × ZMod q)) × List ((G × G × M) × C) |
                ∃ e ∈ z.2, e.1.2.2 = m}.indicator
                  (ProbOracleComp.runWith (ROMSignature.oracle C) B []) y) =
                (ProbOracleComp.runWith (ROMSignature.oracle C) B []) y *
                  (S : Set M).indicator μ m := fun m => by
              have hiff : (∃ e ∈ y.2, e.1.2.2 = m) ↔ m ∈ (S : Set M) := by simp [S]
              by_cases hm : ∃ e ∈ y.2, e.1.2.2 = m
              · simp [Set.indicator, hm, hiff.mp hm, mul_comm]
              · simp [Set.indicator, hm, mt hiff.mpr hm]
            simp_rw [hS, ENNReal.tsum_mul_left, ← PMF.toOuterMeasure_apply,
              PMF.toOuterMeasure_apply_finset]
            refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun m _ => hμ' m).trans ?_) zero_le
            simp only [Finset.sum_const, nsmul_eq_mul]
            gcongr
            exact_mod_cast ((List.toFinset_card_le _).trans
              (by simpa only [List.length_map] using hlen y hy))
          · simp [Set.indicator, (PMF.apply_eq_zero_iff _ _).mpr hy]
      _ = 2 * (Qro : ℝ≥0∞) * (δ : ℝ≥0∞) + (Fintype.card C : ℝ≥0∞)⁻¹ := by rw [mul_assoc]
  rw [Game.coe_succProbability]
  have hreal := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)) ENNReal.coe_ne_top,
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)⟩)).mpr havg
  ennreal_to_real at hreal
  simpa only [one_div] using hreal

omit [DecidableEq G] in
/-- **Defensive Counterexample (Omitting `pk` from the Challenge Hash Breaks DEO):**
in plain Schnorr (hashing `H(R, m)` without `pk`), given ANY valid signature `(R, S)` under a
nonzero public key `pk₁ ≠ 0` on message `m₁` with challenge `c₁ = H(R, m₁)`, and ANY distinct
message `m₂ ≠ m₁` whose challenge `c₂ = H(R, m₂)` satisfies `c₂ ≠ 0` and `c₁ ≠ c₂`, the
explicit key `pk₂ := (c₂⁻¹ * c₁) • pk₁` satisfies `pk₂ ≠ pk₁` and verifies the **exact same
signature** `(R, S)` on `m₂` (`S • g = R + c₂ • pk₂`). -/
theorem plainSchnorr_deo_break {g pk₁ R : G} {S c₁ c₂ : ZMod q}
    (hpk₁ : pk₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hver₁ : S • g = R + c₁ • pk₁) :
    let pk₂ : G := (c₂⁻¹ * c₁) • pk₁
    pk₂ ≠ pk₁ ∧ S • g = R + c₂ • pk₂ := by
  intro pk₂
  constructor
  · intro heq
    have hcoeff : (c₂⁻¹ * c₁ : ZMod q) = 1 :=
      smul_left_injective (ZMod q) hpk₁ (by simpa only [one_smul] using heq)
    have hmul : c₁ = c₂ := by
      calc c₁ = c₂ * (c₂⁻¹ * c₁) := by rw [mul_inv_cancel_left₀ hc₂]
        _ = c₂ * 1 := by rw [hcoeff]
        _ = c₂ := mul_one c₂
    exact hne hmul
  · simp only [pk₂, smul_smul, mul_inv_cancel_left₀ hc₂, hver₁]

end BUFF

private lemma eddsaBuffCollisionGame_unit_succProbability
    {pk₁ pk₂ : ZMod 3} {m₁ m₂ : Bool} (h1 : pk₁ ≠ 0) (h2 : pk₂ ≠ 0)
    (hne : (pk₁, m₁) ≠ (pk₂, m₂)) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ι₀ : Unit ↪ ZMod 3 := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (eddsaBuffCollisionGame ι₀ (1 : ZMod 3)
      (pure (pk₁, pk₂, m₁, m₂, ((0 : ZMod 3), (0 : ZMod 3))))) = 1 := by
  intro _ ι₀
  have hmem : ∀ (q : ZMod 3 × ZMod 3 × Bool) (cache : List ((ZMod 3 × ZMod 3 × Bool) × Unit)),
      memoize (fun _ => PMF.uniformOfFintype Unit) q cache =
        match cache.lookup q with
        | some () => PMF.pure ((), cache)
        | none => PMF.pure ((), (q, ()) :: cache) := by
    intro q cache
    cases hlk : cache.lookup q with
    | some u =>
      cases u
      simp [memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure]
    | none =>
      simp [memoize_of_none _ _ _ hlk, Probability.PMF.uniformOfFintype_unit,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  have hver : ∀ pk : ZMod 3, (schnorr ι₀ (1 : ZMod 3)).verify pk 0 () 0 = true := fun pk =>
    schnorr_accepts_iff.mpr (by
      simp only [smul_eq_mul, mul_one, zero_add, zero_eq_mul]
      left
      rfl)
  have hgame : eddsaBuffCollisionGame ι₀ (1 : ZMod 3)
      (pure (pk₁, pk₂, m₁, m₂, ((0 : ZMod 3), (0 : ZMod 3)))) = PMF.pure true := by
    unfold eddsaBuffCollisionGame ROMSignature.oracle
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_query, PMF.pure_bind, hmem, List.lookup_nil,
      PMF.map_bind, PMF.pure_map]
    split <;> simp [h1, h2, hne, hver]
  rw [hgame]
  apply NNReal.coe_injective
  simp [Game.coe_succProbability]

-- Checked negative witnesses: with a 1-element challenge space `C = Unit` (`ι₀ () = 0`), every
-- BUFF game (`eddsaBuffCollisionGame`, `eddsaMBSGame`, `eddsaCEOGame`, `eddsaDEOGame`,
-- `eddsaNRGame`) is won with probability `1`.
private example :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ι₀ : Unit ↪ ZMod 3 := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (eddsaBuffCollisionGame ι₀ (1 : ZMod 3)
      (pure ((1 : ZMod 3), (2 : ZMod 3), false, true, ((0 : ZMod 3), (0 : ZMod 3))))) = 1 :=
  eddsaBuffCollisionGame_unit_succProbability (by decide) (by decide) (by decide)

private example :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ι₀ : Unit ↪ ZMod 3 := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (eddsaMBSGame ι₀ (1 : ZMod 3)
      (pure ((1 : ZMod 3), false, true, ((0 : ZMod 3), (0 : ZMod 3))))) = 1 :=
  eddsaBuffCollisionGame_unit_succProbability (by decide) (by decide) (by decide)

private example :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ι₀ : Unit ↪ ZMod 3 := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (eddsaCEOGame ι₀ (1 : ZMod 3)
      (pure ((1 : ZMod 3), (2 : ZMod 3), false, ((0 : ZMod 3), (0 : ZMod 3))))) = 1 :=
  eddsaBuffCollisionGame_unit_succProbability (by decide) (by decide) (by decide)

private example :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ι₀ : Unit ↪ ZMod 3 := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (eddsaDEOGame ι₀ (1 : ZMod 3)
      (pure ((1 : ZMod 3), (2 : ZMod 3), false, true, ((0 : ZMod 3), (0 : ZMod 3))))) = 1 := by
  intro _ ι₀
  have hmem : ∀ (q : ZMod 3 × ZMod 3 × Bool) (cache : List ((ZMod 3 × ZMod 3 × Bool) × Unit)),
      memoize (fun _ => PMF.uniformOfFintype Unit) q cache =
        match cache.lookup q with
        | some () => PMF.pure ((), cache)
        | none => PMF.pure ((), (q, ()) :: cache) := fun q cache => by
    cases hlk : cache.lookup q with
    | some u =>
      cases u
      simp [memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure]
    | none =>
      simp [memoize_of_none _ _ _ hlk, Probability.PMF.uniformOfFintype_unit,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  have hver : ∀ pk : ZMod 3, (schnorr ι₀ (1 : ZMod 3)).verify pk 0 () 0 = true := fun pk =>
    schnorr_accepts_iff.mpr (by
      simp only [smul_eq_mul, mul_one, zero_add, zero_eq_mul]
      left
      rfl)
  have hgame : eddsaDEOGame ι₀ (1 : ZMod 3)
      (pure ((1 : ZMod 3), (2 : ZMod 3), false, true, ((0 : ZMod 3), (0 : ZMod 3)))) =
      PMF.pure true := by
    unfold eddsaDEOGame ROMSignature.oracle
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_query, PMF.pure_bind, hmem, List.lookup_nil,
      PMF.map_bind, PMF.pure_map]
    split <;> simp [hver, show (2 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide]
  rw [hgame]
  apply NNReal.coe_injective
  simp [Game.coe_succProbability]

private example :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ι₀ : Unit ↪ ZMod 3 := ⟨fun () => 0, fun _ _ _ => rfl⟩
    Game.succProbability (eddsaNRGame ι₀ (1 : ZMod 3) (PMF.pure false)
      (fun pk₁ _ => pure (if pk₁ = 1 then (2 : ZMod 3) else 1, ((0 : ZMod 3), (0 : ZMod 3))))) =
      1 := by
  intro _ ι₀
  have hver : ∀ pk : ZMod 3, (schnorr ι₀ (1 : ZMod 3)).verify pk 0 () 0 = true := fun pk =>
    schnorr_accepts_iff.mpr (by
      simp only [smul_eq_mul, mul_one, zero_add, zero_eq_mul]
      left
      rfl)
  have hgame : eddsaNRGame ι₀ (1 : ZMod 3) (PMF.pure false)
      (fun pk₁ _ => pure (if pk₁ = 1 then (2 : ZMod 3) else 1, ((0 : ZMod 3), (0 : ZMod 3)))) =
      PMF.pure true := by
    rw [eddsaNRGame_eq_hvzk]
    have hpt (pk₁ R₁ : ZMod 3) :
        (ProbOracleComp.runWith (ROMSignature.oracle Unit)
          (eddsaNRCheck ι₀ (1 : ZMod 3) pk₁ false
            (pure (if pk₁ = 1 then (2 : ZMod 3) else 1, ((0 : ZMod 3), (0 : ZMod 3)))))
          [((R₁, pk₁, false), ())]).map Prod.fst = PMF.pure true := by
      have hne : (if pk₁ = 1 then (2 : ZMod 3) else 1) ≠ 0 ∧
          (if pk₁ = 1 then (2 : ZMod 3) else 1) ≠ pk₁ := by
        split_ifs with h
        · refine ⟨by decide, ?_⟩
          rw [h]
          decide
        · exact ⟨by decide, fun heq => h heq.symm⟩
      have hqne : ((0 : ZMod 3), if pk₁ = 1 then (2 : ZMod 3) else 1, false) ≠ (R₁, pk₁, false) :=
        fun h => hne.2 (Prod.mk.inj (Prod.mk.inj h).2).1
      have hnone : ([((R₁, pk₁, false), ())] :
          List ((ZMod 3 × ZMod 3 × Bool) × Unit)).lookup
            ((0 : ZMod 3), if pk₁ = 1 then (2 : ZMod 3) else 1, false) = none := by
        simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hqne]
      rw [eddsaNRCheck, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
      dsimp only [eddsaNRStep]
      rw [ite_eq_left hne]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, ROMSignature.oracle, memoize_of_none _ _ _ hnone,
        Probability.PMF.uniformOfFintype_unit, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.pure_bind, PMF.pure_map, hver]
    simp only [PMF.pure_bind, hpt, PMF.bind_const]
  rw [hgame]
  apply NNReal.coe_injective
  simp [Game.coe_succProbability]

end Cslib.Crypto.Protocols.EdDSABUFF
