/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MAC.CarterWegman.Nonce
import CslibFrontier.Crypto.Protocols.MAC.GHASH
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Encrypted
import CslibFrontier.Crypto.Computational.PseudorandomFunction.EncryptedCBC
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.Tactic.NormNum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Computational.EnhancedTargetCollisionResistant
import CslibFrontier.Crypto.Computational.SecondPreimageResistant.Relations
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontierTests.Crypto.KeyedHashFixture

/-!
# GHASH, Hash-then-PRF, and eTCR Tests

Consolidated ordinary-import concrete, boundary, and security regression tests for universal
hashing, hash-then-PRF, and enhanced target collision resistance.
-/

set_option linter.privateModule false

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.GHASH

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.PolynomialEvaluation
open scoped ENNReal

variable {F : Type*} [Field F]

/- ### (9.18) and XOR -/

-- (9.18) for three blocks, through the public equations `ghash_cons` and `ghash_nil`.
example (k z₀ z₁ z₂ : F) : ghash k [z₀, z₁, z₂] = z₀ * k ^ 3 + z₁ * k ^ 2 + z₂ * k := by
  simp only [ghash_cons, ghash_nil, List.length_cons, List.length_nil]
  ring

-- On `BitString n` the difference of `IsDeltaUniversalHash` is XOR (Remark 7.3).
example {n : ℕ} (x y : BitString n) : x - y = fun i => xor (x i) (y i) := by
  funext i
  rw [Pi.sub_apply]
  cases x i <;> cases y i <;> decide

-- "Almost the same as `H_xpoly`": GHASH is `H_xpoly` of (7.23) without its leading term
-- `k ^ (v + 1)`, the term that separates inputs of different lengths in `H_xpoly`.
example (k : F) (z : List F) : xpolyHash k z = k ^ (z.length + 1) + ghash k z := by
  induction z using List.reverseRecOn with
  | nil => simp [xpolyHash, polyHash]
  | append_singleton z a ih =>
    have h : polyHash k (z ++ [a]) = polyHash k z * k + a := by
      simp [polyHash, List.foldl_append]
    rw [xpolyHash] at ih
    rw [xpolyHash, h, ghash_concat, List.length_append, List.length_singleton]
    linear_combination k * ih

-- The GHASH criterion contains Katz–Lindell's Theorem 4.17: their hash is GHASH of the message
-- followed by its length code (`hash_eq_ghash`), whose last block is that code.
example [Fintype F] {ℓ : ℕ} {encodeLength : Fin ℓ → F} (hencode : Function.Injective encodeLength) :
    IsDeltaUniversalHash (PMF.uniformOfFintype F) (hash encodeLength) (ℓ / Fintype.card F) := by
  have h := isDeltaUniversalHash_ghash (ℓ := ℓ) (coefficients encodeLength)
    (fun m m' h => Subtype.ext (List.append_inj_left' h rfl))
    (fun m m' h => by
      simp only [coefficients, List.getLastD_concat] at h
      have h2 : m.val.length = m'.val.length := congrArg Fin.val (hencode h)
      simp [coefficients, h2])
    (fun m => by
      simp only [coefficients, List.length_append, List.length_singleton]; exact m.property)
  have heq : hash encodeLength = fun k m => ghash k (coefficients encodeLength m) := by
    funext k m; exact hash_eq_ghash encodeLength k m
  rwa [heq]

-- Remark 7.4: `H_xpoly` over the `2 ^ n`-element field is an `(ℓ + 1) / 2 ^ n`-XOR-DUF.
example {n : ℕ} (hn : n ≠ 0) (ℓ : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BinaryField n))
      (fun k (m : {m : List (BinaryField n) // m.length ≤ ℓ}) => xpolyHash k m)
      ((ℓ + 1) / 2 ^ n) := by
  have h := isDeltaUniversalHash_xpolyHash (F := BinaryField n) ℓ
  have hcard : (Fintype.card (BinaryField n) : ℝ≥0∞) = 2 ^ n := by
    rw [BinaryField.card hn]; norm_cast
  rwa [hcard] at h

/- ### The XOR-DUF theorems on fixed-length inputs and on `BinaryField w` -/

-- Inputs of one length `v` over any finite field: `v / |F|`.
example [Fintype F] (v : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype F)
      (fun k (z : {z : List F // z.length = v}) => ghash k z) (v / Fintype.card F) :=
  isDeltaUniversalHash_ghash Subtype.val Subtype.val_injective
    (fun x x' _ => x.property.trans x'.property.symm) (fun x => x.property.le)

-- Inputs of one length `v` on 128-bit strings: `v / 2 ^ 128`.
example (e : F ≃+ BitString 128) (v : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString 128))
      (fun k (z : {z : List (BitString 128) // z.length = v}) => ghashBits e k z)
      (v / 2 ^ 128) :=
  isDeltaUniversalHash_ghashBits e Subtype.val Subtype.val_injective
    (fun x x' _ => x.property.trans x'.property.symm) (fun x => x.property.le)

-- The bit-string theorem at `BinaryField w` with its bit encoding, any `w ≠ 0`.
example {w ℓ : ℕ} (hw : w ≠ 0) {X : Type*} (enc : X → List (BitString w))
    (hinj : Function.Injective enc)
    (hlast : ∀ x x', (enc x).getLastD 0 = (enc x').getLastD 0 →
      (enc x).length = (enc x').length)
    (hlen : ∀ x, (enc x).length ≤ ℓ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString w))
      (fun k x => ghashBits (BinaryField.equivBits hw) k (enc x)) (ℓ / 2 ^ w) :=
  isDeltaUniversalHash_ghashBits (BinaryField.equivBits hw) enc hinj hlast hlen

-- The headline at `BinaryField 128` with its bit encoding.
example {X : Type*} {ℓ : ℕ} (d c : X → List Bool)
    (hinj : ∀ x x', d x = d x' → c x = c x' → x = x')
    (hd : ∀ x, (d x).length < 2 ^ 64) (hc : ∀ x, (c x).length < 2 ^ 64)
    (hlen : ∀ x, (gcmHashInput (d x) (c x)).length ≤ ℓ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString 128))
      (fun k x => ghashBits (BinaryField.equivBits (by norm_num)) k (gcmHashInput (d x) (c x)))
      (ℓ / 2 ^ 128) :=
  isDeltaUniversalHash_ghashBits_gcmHashInput _ d c hinj hd hc hlen

/- ### Failing cases of the hypotheses -/

-- `hinj`: a constant encoding of two inputs is not Δ-universal for any `ε < 1`.
example [Fintype F] {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ IsDeltaUniversalHash (PMF.uniformOfFintype F)
      (fun k (_ : Bool) => ghash k ([] : List F)) ε :=
  not_isDeltaUniversalHash_of_sub_const (x := true) (x' := false) (by decide) 0
    (fun k => sub_self _) hε

-- `hlast`: the injective encoding `true ↦ [0]`, `false ↦ []` collides under every key.
example [Fintype F] {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ IsDeltaUniversalHash (PMF.uniformOfFintype F)
      (fun k (b : Bool) => ghash k (if b then [0] else ([] : List F))) ε :=
  not_isDeltaUniversalHash_of_sub_const (x := true) (x' := false) (by decide) 0
    (fun k => by simp [ghash_cons_zero]) hε

-- The bound and `hlen`: on one-block inputs no `ε < 1 / |F|` works, in every finite field, so
-- `ℓ / |F|` is attained at `ℓ = 1` and `hlen` cannot be dropped.
example [Fintype F] {ε : ℝ≥0∞} (hε : ε < (Fintype.card F : ℝ≥0∞)⁻¹) :
    ¬ IsDeltaUniversalHash (PMF.uniformOfFintype F)
      (fun k (z : {z : List F // z.length = 1}) => ghash k z) ε := fun hh => by
  have h : (PMF.uniformOfFintype F).toOuterMeasure {k : F | ghash k [1] - ghash k [0] = 1} ≤ ε :=
    hh ⟨[1], rfl⟩ ⟨[0], rfl⟩ (by simp) 1
  have hset : {k : F | ghash k [1] - ghash k [0] = 1} = {1} := by
    ext k; simp [ghash_cons]
  rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply] at h
  exact absurd (h.trans_lt hε) (lt_irrefl _)

-- The bound at two blocks: in a two-element field `[1, 1]` and `[0, 0]` collide under both keys,
-- so `v / |F|` cannot be lowered to `(v - 1) / |F|` at `v = 2`.
example [Fintype F] (h2 : Fintype.card F = 2) (k : F) : ghash k [1, 1] = ghash k [0, 0] := by
  have hk : k ^ 2 = k := by simpa [h2] using FiniteField.pow_card k
  have h2' : (2 : F) = 0 := by simpa [h2] using Nat.cast_card_eq_zero F
  have h : ghash k [1, 1] - ghash k [0, 0] = k ^ 2 + k := by
    simp only [ghash_cons, ghash_nil, List.length_cons, List.length_nil]
    ring
  rw [← sub_eq_zero, h, hk, ← two_mul, h2', zero_mul]

/-- Every block of `gcmBlocks` of a string of zeros is zero. -/
private theorem gcmBlocks_replicate_false (n : ℕ) :
    ∀ x ∈ gcmBlocks (List.replicate n false), x = 0 := by
  intro x hx
  rw [gcmBlocks] at hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  funext j
  rw [BitString.padBlocks_getElem_apply _ _ _ i (by simpa using hi), List.getD_eq_getElem?_getD,
    List.getElem?_replicate]
  split_ifs <;> rfl

/-- The length block of two zero lengths is zero. -/
private theorem gcmLengthBlock_zero_zero : gcmLengthBlock 0 0 = 0 := by
  funext j
  have hj : gcmLengthBlock 0 0 j = false := by simp [gcmLengthBlock]
  rw [hj]; rfl

/-- A list of zero blocks hashes to zero. -/
private theorem ghashBits_eq_zero {w : ℕ} (e : F ≃+ BitString w) (k : BitString w)
    (z : List (BitString w)) (hz : ∀ x ∈ z, x = 0) : ghashBits e k z = 0 := by
  have h : ghash (e.symm k) (z.map e.symm) = 0 := by
    induction z with
    | nil => exact ghash_nil _
    | cons a z ih =>
      rw [List.map_cons, hz a (by simp), map_zero, ghash_cons_zero]
      exact ih fun x hx => hz x (List.mem_cons_of_mem _ hx)
  rw [ghashBits_def, h, map_zero]

-- `hd` (and symmetrically `hc`): the length block wraps at `2 ^ 64`, so `2 ^ 64` zero bits of
-- associated data and no associated data, each with an empty ciphertext, are different inputs
-- with the same hash under every key.
example (e : F ≃+ BitString 128) (k : BitString 128) :
    ghashBits e k (gcmHashInput (List.replicate (2 ^ 64) false) []) =
      ghashBits e k (gcmHashInput [] []) := by
  have h64 : gcmLengthBlock (2 ^ 64) 0 = gcmLengthBlock 0 0 := by
    funext j
    simp only [gcmLengthBlock]
    split_ifs with h
    · rw [Nat.testBit_two_pow, Nat.zero_testBit]
      simp only [decide_eq_false_iff_not]
      omega
    · rfl
  have key : ∀ n, gcmLengthBlock n 0 = 0 →
      ghashBits e k (gcmHashInput (List.replicate n false) []) = 0 := by
    intro n hn
    refine ghashBits_eq_zero e k _ fun x hx => ?_
    simp only [gcmHashInput, List.mem_append, List.mem_singleton, List.length_replicate,
      List.length_nil] at hx
    rcases hx with (hx | hx) | hx
    · exact gcmBlocks_replicate_false n x hx
    · exact gcmBlocks_replicate_false 0 x hx
    · rw [hx, hn]
  exact (key (2 ^ 64) (h64.trans gcmLengthBlock_zero_zero)).trans
    (key 0 gcmLengthBlock_zero_zero).symm

-- The length block of the empty input is zero, and so is its hash under every key.
example (e : F ≃+ BitString 128) (k : BitString 128) : ghashBits e k (gcmHashInput [] []) = 0 :=
  ghashBits_eq_zero e k _ fun x hx => by
    simp only [gcmHashInput, List.length_nil, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · exact gcmBlocks_replicate_false 0 x hx
    · exact gcmBlocks_replicate_false 0 x hx
    · rw [hx, gcmLengthBlock_zero_zero]

-- Lengths in bits: zero padding identifies `[false]` with `[false, false]`, so a length field that
-- does not separate them (a count of whole bytes, say) gives both the same hash input.
example : gcmBlocks [false] = gcmBlocks [false, false] := by
  have h1 : ∀ n, [false].getD n false = false := fun n => by rcases n with _ | n <;> simp
  have h2 : ∀ n, [false, false].getD n false = false := fun n => by
    rcases n with _ | _ | n <;> simp
  rw [gcmBlocks, gcmBlocks]
  refine List.ext_getElem (by simp) fun i hi hi' => funext fun j => ?_
  rw [BitString.padBlocks_getElem_apply _ _ _ i (by simpa using hi),
    BitString.padBlocks_getElem_apply _ _ _ i (by simpa using hi'), h1, h2]

/- ### The headline at the book's parameters and in its caller -/

-- The book's `ℓ = 2 ^ 32 - 1`: at most that many blocks hashed, the length block included. Both
-- fields are then shorter than `2 ^ 64` bits.
example (e : F ≃+ BitString 128) {X : Type*} (d c : X → List Bool)
    (hinj : ∀ x x', d x = d x' → c x = c x' → x = x')
    (hlen : ∀ x, (gcmHashInput (d x) (c x)).length ≤ 2 ^ 32 - 1) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString 128))
      (fun k x => ghashBits e k (gcmHashInput (d x) (c x)))
      (((2 ^ 32 - 1 : ℕ) : ℝ≥0∞) / 2 ^ 128) :=
  isDeltaUniversalHash_ghashBits_gcmHashInput e d c hinj
    (fun x => by have := hlen x; rw [length_gcmHashInput] at this; omega)
    (fun x => by have := hlen x; rw [length_gcmHashInput] at this; omega) hlen

/-- Associated data of at most `a` bits with a ciphertext of at most `b` bits. -/
abbrev Input (a b : ℕ) : Type := {d : List Bool // d.length ≤ a} × {c : List Bool // c.length ≤ b}

-- Bit bounds `a, b < 2 ^ 64` on the two fields: `ε = (⌈a / 128⌉ + ⌈b / 128⌉ + 1) / 2 ^ 128`.
example (e : F ≃+ BitString 128) {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString 128))
      (fun k (x : Input a b) => ghashBits e k (gcmHashInput x.1 x.2))
      (((a + 127) / 128 + (b + 127) / 128 + 1 : ℕ) / 2 ^ 128) :=
  isDeltaUniversalHash_ghashBits_gcmHashInput e (fun x : Input a b => (x.1 : List Bool))
    (fun x => (x.2 : List Bool)) (fun x x' h1 h2 => Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    (fun x => x.1.property.trans_lt ha) (fun x => x.2.property.trans_lt hb)
    (fun x => by
      rw [length_gcmHashInput]
      have := x.1.property
      have := x.2.property
      omega)

open Cslib.Probability Cslib.Crypto.Protocols.CarterWegman in
-- The caller: the random-function step of the proof of Theorem 7.10 for the tag layer of GCM, with
-- a truly random pad function. A forger choosing its nonces, never repeating one, wins with
-- probability at most `ε + 2 ^ (-128)`.
example (e : F ≃+ BitString 128) {X N : Type} [DecidableEq X] [Fintype N] [DecidableEq N]
    {ℓ : ℕ} (d c : X → List Bool) (hinj : ∀ x x', d x = d x' → c x = c x' → x = x')
    (hd : ∀ x, (d x).length < 2 ^ 64) (hc : ∀ x, (c x).length < 2 ^ 64)
    (hlen : ∀ x, (gcmHashInput (d x) (c x)).length ≤ ℓ)
    (forger : NonceForger X N (BitString 128)) :
    Pr[nonceStrongGame (PMF.uniformOfFintype (BitString 128))
        (fun k x => ghashBits e k (gcmHashInput (d x) (c x))) forger] ≤
      (ℓ : ℝ) / 2 ^ 128 + (Fintype.card (BitString 128) : ℝ)⁻¹ := by
  have hduf : IsDeltaUniversalHash (PMF.uniformOfFintype (BitString 128))
      (fun k x => ghashBits e k (gcmHashInput (d x) (c x)))
      (((ℓ : NNReal) / 2 ^ 128 : NNReal) : ENNReal) := by
    simpa only [ENNReal.coe_div (pow_ne_zero 128 two_ne_zero), ENNReal.coe_natCast,
      ENNReal.coe_pow, ENNReal.coe_ofNat] using
      isDeltaUniversalHash_ghashBits_gcmHashInput e d c hinj hd hc hlen
  simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] using
    nonceStrongGame_le hduf forger

end CslibFrontierTests.Crypto.GHASH

end

section

/-
# Tests for `PRF(UHF)` composition

Checks the finite and word PRF composition APIs as a `module` client:
- instantiating `PRF.advantage_hashThenPRF_le` with `coeffPolyHash`;
- equation `(6.17)` (§6.5, p. 231) on `hashThenPRF`;
- `UHF.multiQueryExperiment` on constant hashes, repeated lists, two-query lists, and
  `collisionDistinguisher`;
- tightness/necessity on constant hashes, counterexample when `m₀ = m₁` (`Z = Bool`), comparison
  with `(Q ^ 2 / 2 : ℕ) * ε`, and the query-bound hypothesis probe;
- the word reduction forwards valid queries and gives an empty reply to malformed queries;
- the real composition keeps both keys fixed across repeated queries and rejects bad words;
- the ideal collector stores a repeated valid query once and skips a rejected query of the same
  length;
- the ideal games have zero advantage when only one word is valid;
- encrypted CBC uses independent keys, accepts the empty word, and rejects an over-cap word;
- extendability preserves collisions after a common extension and can fail for a real collision;
- the generic encrypted-PRF theorem applies to CBC with n-bit blocks, including level zero.
-/

namespace Cslib.Crypto.PRF.Tests

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private def readFirstReply (msg : List Bool) : OracleDistinguisher := fun _ _ =>
  (fun reply => reply.headD false) <$> ProbOracleComp.query ((), msg)

private def oneBitHash (_ : ℕ) (_ msg : List Bool) : List Bool :=
  [msg.headD false, false]

private def oneBitReply (_ query : List Bool) : List Bool :=
  if query[1]? = some false then query.take 1 else [true, true]

example : (oneBitReply [false] [false, true]).length = 2 := rfl

/-- The reply cap is one bit on the hash image. A two-bit input outside that image can
receive a longer reply. The reduction accepts one-bit messages and rejects other lengths. -/
example (msg : List Bool) :
    ProbComp.eval (prfRealGame (fun _ => 2) oneBitReply
      (hashThenPRFWordReduction (fun _ => 2) (fun _ => 1)
        (fun _ word => word.length == 1) oneBitHash (readFirstReply msg)) 1) =
      PMF.pure (msg.length == 1 && msg.headD false) := by
  rw [eval_prfRealGame_hashThenPRFWordReduction (keyLen := fun _ => 2)
    (inLen := fun _ => 2) (outLen := fun _ => 1)
    (fun _ word => word.length == 1) oneBitHash oneBitReply
    1 (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => by simp [oneBitReply, oneBitHash])
    (readFirstReply msg)]
  simp only [hashThenPRFWordRealGame, readFirstReply, ProbOracleComp.run_map,
    ProbOracleComp.run_query,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, hashThenPRF]
  by_cases h : msg.length = 1
  · simp [oneBitReply, oneBitHash, h]
  · simp [beq_eq_false_iff_ne.mpr h]

example :
    (hashThenPRFWordReduction (fun _ => 2) (fun _ => 1) (fun _ _ => true)
      (fun _ key _ => key) (readFirstReply [true]) 1 []).QueriesSatisfy
        (fun q => q.2.length = 2) :=
  queriesSatisfy_hashThenPRFWordReduction _ _ _ _ _ _ _
    (P := fun word => word.length = 2) (fun _ _ hkey _ => hkey)

private def checkRepeatedReply : OracleDistinguisher := fun _ _ => do
  let first ← ProbOracleComp.query ((), [true])
  let malformed ← ProbOracleComp.query ((), [])
  let second ← ProbOracleComp.query ((), [true])
  return (first == second) && malformed.isEmpty

example :
    ProbComp.eval (hashThenPRFWordRealGame (fun _ => 2) (fun _ word => word == [true])
      (fun _ key _ => [key.headD false]) (fun key digest => [key.headD false ^^ digest.headD false])
      checkRepeatedReply 1) = PMF.pure true := by
  have h : (BitString.uniformList 1).map (fun _ => true) = PMF.pure true := PMF.map_const _ _
  simp [hashThenPRFWordRealGame, checkRepeatedReply, hashThenPRF, ProbComp.eval_bind,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, h]

private def repeatedWordQueries : OracleDistinguisher := fun _ _ => do
  let _ ← ProbOracleComp.query ((), [true])
  let _ ← ProbOracleComp.query ((), [false])
  let _ ← ProbOracleComp.query ((), [true])
  return true

example :
    ProbComp.eval (hashThenPRFWordIdealQueries (fun _ => 0)
      (fun _ word => word == [true]) repeatedWordQueries (1, [])) = PMF.pure [[true]] := by
  simp only [hashThenPRFWordIdealQueries, hashThenPRFWordIdealRun, repeatedWordQueries,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_pure]
  simp [StateT.run, cachedRandomFunctionOracle, cachedSamplerOracle, memoize, ProbComp.eval_map]

example (A : OracleDistinguisher) :
    let valid := fun (_ : ℕ) (word : List Bool) => word == [true]
    let H := fun (_ : ℕ) (_ _ : List Bool) => [false]
    Game.advantage (ProbComp.eval (prfIdealGame (fun _ => 1) (fun _ => 1)
      (hashThenPRFWordReduction (fun _ => 2) (fun _ => 1) valid H A) 1))
      ((ProbComp.eval (hashThenPRFWordIdealRun (fun _ => 1) valid A (1, []))).map Prod.fst) =
      0 := by
  intro valid H
  have hbound := advantage_prfIdealGame_hashThenPRFWordReduction_le
    (keyLen := fun _ => 2) (inLen := fun _ => 1) (outLen := fun _ => 1)
    valid H 1 (fun _ _ _ _ => rfl) A
  have hnoCollision (ms : List (List Bool)) (k : BitString 2) :
      ¬ ∃ m ∈ ms, ∃ m' ∈ ms, m ≠ m' ∧ valid 1 m = true ∧ valid 1 m' = true ∧
        BitString.ofList 1 (H 1 (List.ofFn k) m) = BitString.ofList 1 (H 1 (List.ofFn k) m') := by
    rintro ⟨m, _, m', _, hne, hm, hm', _⟩
    exact hne ((beq_iff_eq.mp hm).trans (beq_iff_eq.mp hm').symm)
  simp only [UHF.multiQueryGame, hashThenPRFWordHash, ProbComp.eval_pure,
    Game.withSetup_pure, ProbComp.eval_bind,
    hnoCollision, decide_false, PMF.bind_const, PMF.pure_apply_of_ne _ _ Bool.false_ne_true.symm]
    at hbound
  exact le_antisymm (by exact_mod_cast hbound) bot_le

/- ### Instantiation with `coeffPolyHash` and equation (6.17) (§6.5, p. 231) -/

example {K₂ F Z : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype K₂] [Nonempty K₂]
    [Fintype Z] [Nonempty Z] [DecidableEq Z] (n : ℕ) (f : K₂ → F → Z)
    {A : Adversary (Fin n → F) Z} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (advantage (hashThenPRF (fun k (x : Fin n → F) => coeffPolyHash k x) f) A : ℝ≥0∞) ≤
      advantage f (hashReduction (fun k (x : Fin n → F) => coeffPolyHash k x) A) +
        (Q.choose 2 : ℕ) * ((↑(n - 1) : ℝ≥0∞) / Fintype.card F) :=
  advantage_hashThenPRF_le (isUniversalHash_coeffPolyHash n) f hQ

example {K₁ K₂ M Y Z : Type} (H : K₁ → M → Y) (F : K₂ → Y → Z) (k : K₁ × K₂) (m : M) :
    hashThenPRF H F k m = F k.2 (H k.1 m) := rfl

/- ### Multi-query UHF game checks -/

/-- A constant hash wins Attack Game 7.2 on any two distinct messages. -/
private theorem eval_multiQueryExperiment_const_pair {K₁ M Y : Type} [Fintype K₁] [Nonempty K₁]
    [DecidableEq M] [DecidableEq Y] (y₀ : Y) {m₀ m₁ : M} (hm : m₀ ≠ m₁) :
    ProbComp.eval (UHF.multiQueryExperiment (fun (_ : K₁) (_ : M) => y₀) (pure [m₀, m₁])) true =
      1 := by
  have hcol : decide (∃ m ∈ [m₀, m₁], ∃ m' ∈ [m₀, m₁], m ≠ m' ∧ True) = true :=
    decide_eq_true ⟨m₀, by simp, m₁, by simp, hm, trivial⟩
  simp only [UHF.multiQueryExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.pure_bind, hcol, PMF.bind_const, PMF.pure_apply, ↓reduceIte]

example {K₁ M Y : Type} [Fintype K₁] [Nonempty K₁] [DecidableEq M] [DecidableEq Y]
    (H : K₁ → M → Y) (m : M) :
    ProbComp.eval (UHF.multiQueryExperiment H (pure [m, m])) true = 0 := by
  have hno : ∀ k : K₁,
      decide (∃ x ∈ [m, m], ∃ x' ∈ [m, m], x ≠ x' ∧ H k x = H k x') = false := fun k => by
    apply decide_eq_false
    rintro ⟨x, hx, x', hx', hne, -⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> exact hne rfl
  simp only [UHF.multiQueryExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.pure_bind, hno, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
    ↓reduceIte]

example {K₁ M Y : Type} [Fintype K₁] [Nonempty K₁] [DecidableEq M] [DecidableEq Y]
    {H : K₁ → M → Y} {ε : ℝ≥0∞} (hH : IsUniversalHash (PMF.uniformOfFintype K₁) H ε)
    (m₀ m₁ : M) :
    ProbComp.eval (UHF.multiQueryExperiment H (pure [m₀, m₁])) true ≤ ε := by
  have hle := UHF.eval_multiQueryExperiment_le (B := pure [m₀, m₁]) (Q := 2) hH fun ms hms => by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hms
    subst hms
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, le_refl]
  simpa only [Nat.choose_self, Nat.cast_one, one_mul] using hle

example {M Z : Type} [DecidableEq Z] (m₀ m₁ : M) :
    (collisionDistinguisher (Z := Z) m₀ m₁).IsQueryBounded 2 :=
  isQueryBounded_collisionDistinguisher m₀ m₁

/- ### Necessity, failure probe when `m₀ = m₁`, book comparison, and query-bound probe -/

example {K₁ K₂ M Y Z : Type} [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂] [Fintype M]
    [DecidableEq M] [Fintype Z] [Nonempty Z] [DecidableEq Z] (y₀ : Y) (F : K₂ → Y → Z)
    {m₀ m₁ : M} (hm : m₀ ≠ m₁) :
    (1 : ℝ≥0∞) ≤
      advantage (hashThenPRF (fun (_ : K₁) (_ : M) => y₀) F) (collisionDistinguisher m₀ m₁) +
        (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  have h := toOuterMeasure_collision_le_advantage_collisionDistinguisher
    (fun (_ : K₁) (_ : M) => y₀) F hm
  have huniv : (PMF.uniformOfFintype K₁).toOuterMeasure {k | y₀ = y₀} = 1 := by
    simp only [PMF.toOuterMeasure_apply, Set.mem_ofPred_eq, Set.indicator_of_mem,
      PMF.uniformOfFintype_apply, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  exact huniv ▸ h

private theorem advantage_collisionDistinguisher_self {K₁ K₂ M Y Z : Type} [Fintype K₁]
    [Nonempty K₁] [Fintype K₂] [Nonempty K₂] [Fintype M] [DecidableEq M] [Fintype Z]
    [Nonempty Z] [DecidableEq Z] (H : K₁ → M → Y) (F : K₂ → Y → Z) (m₀ : M) :
    advantage (hashThenPRF H F) (collisionDistinguisher m₀ m₀) = 0 := by
  have hreal :
      ProbComp.eval (realExperiment (hashThenPRF H F) (collisionDistinguisher m₀ m₀)) =
        PMF.pure true := by
    rw [eval_realExperiment_collisionDistinguisher]
    simp only [decide_true, PMF.bind_const]
  have hideal :
      ProbComp.eval (idealExperiment (collisionDistinguisher (Z := Z) m₀ m₀)) = PMF.pure true := by
    rw [eval_idealExperiment_collisionDistinguisher]
    simp only [decide_true, PMF.bind_const]
  rw [advantage, hreal, hideal, Game.advantage_self]

example :
    ¬ ((1 : ℝ≥0∞) ≤
      (advantage (hashThenPRF (fun (_ : Unit) (_ : Unit) => ()) (fun (_ : Unit) (_ : Unit) => true))
        (collisionDistinguisher () ()) : ℝ≥0∞) + (Fintype.card Bool : ℝ≥0∞)⁻¹) := by
  rw [advantage_collisionDistinguisher_self]
  norm_num

example {K₁ K₂ M Y Z : Type} [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂] [Fintype M]
    [DecidableEq M] [Fintype Y] [DecidableEq Y] [Fintype Z] [Nonempty Z]
    {H : K₁ → M → Y} {ε : ℝ≥0∞} (hH : IsUniversalHash (PMF.uniformOfFintype K₁) H ε)
    (F : K₂ → Y → Z) {A : Adversary M Z} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (advantage (hashThenPRF H F) A : ℝ≥0∞) ≤
      advantage F (hashReduction H A) + ((Q ^ 2 / 2 : ℕ) : ℝ≥0∞) * ε := by
  refine (advantage_hashThenPRF_le hH F hQ).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) bot_le)
  rw [Nat.choose_two_right, sq]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left Q (Nat.sub_le Q 1))

example : Nat.choose 2 2 < 2 ^ 2 / 2 := by decide

example {K₁ M Y : Type} [Fintype K₁] [Nonempty K₁] [DecidableEq M] [DecidableEq Y]
    (y₀ : Y) {m₀ m₁ : M} (hm : m₀ ≠ m₁) :
    ¬ ([m₀, m₁].length ≤ 1) ∧
      ProbComp.eval (UHF.multiQueryExperiment (fun (_ : K₁) (_ : M) => y₀) (pure [m₀, m₁])) true =
        1 :=
  ⟨by simp, eval_multiQueryExperiment_const_pair y₀ hm⟩

/-- Concrete law agreement between `hashThenPRFWordReduction` and finite `hashReduction`. -/
example (T : BitString 1 → BitString 1) (msg : List Bool) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          (fun req : Unit × List Bool => PMF.pure (randomFunctionOracle 1 T req.2)))
        (hashThenPRFWordReduction (fun _ => 2) (fun _ => 1)
          (fun _ word => word.length == 1) (fun _ _ word => word) (readFirstReply msg) 1 []) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun y => PMF.pure (T y))
        (hashReduction (hashThenPRFWordHash (fun _ => 2) (fun _ => 1) (fun _ _ word => word) 1 1)
          (ProbOracleComp.simulate (fun req : Unit × List Bool =>
            if req.2.length == 1 then List.ofFn <$> ProbOracleComp.query req.2 else pure [])
            (readFirstReply msg 1 []))) :=
  interpret_hashThenPRFWordReduction_eq_hashReduction (keyLen := fun _ => 2)
    (inLen := fun _ => 1) (outLen := fun _ => 1) (valid := fun _ word => word.length == 1)
    (H := fun _ _ word => word) 1 (fun _ _ _ hv => beq_iff_eq.mp hv) T (readFirstReply msg)

private def ecbcKeyCheck : OracleDistinguisher := fun _ _ => do
  let empty ← ProbOracleComp.query ((), [])
  let block ← ProbOracleComp.query ((), [true])
  let overCap ← ProbOracleComp.query ((), [true, true])
  return (empty == [true]) && (block == [false]) && overCap.isEmpty

/-- With the toy evaluator `F(k, x) = k XOR x`, the empty reply is the outer key, and the reply
to `[true]` is the XOR of both keys and `[true]`. The observed pair has probability `1/4` with
independent one-bit keys and would be impossible with a reused key. -/
example :
    ProbComp.eval (hashThenPRFWordRealGame id (boundedBlockWordValid id (fun _ => 1))
      (fun _ => cbcMacFamily (List.zipWith xor)) (List.zipWith xor) ecbcKeyCheck 1) true =
      1 / 4 := by
  simp only [hashThenPRFWordRealGame, ecbcKeyCheck, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, id_eq, BitString.eval_sampleList, BitString.uniformList_succ,
    BitString.uniformList_zero, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def]
  norm_num [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_fintype,
    Fintype.sum_bool, hashThenPRF, boundedBlockWordValid, id_eq, cbcMacFamily, cbcMacWord,
    BitString.listRows, BitString.listRow, BitString.ofFn_ofList_eq_take, ← ENNReal.mul_inv]

/-- A constant digest preserves a collision, even when the valid inputs differ. -/
example : IsBlockExtendableOn (fun _ => 1) (boundedBlockWordValid (fun _ => 1) (fun _ => 1))
    (fun _ _ => [false]) := by
  intro key left right block hl hr hb he
  rfl

private def firstBitAfterExtension (_ : List Bool) (word : List Bool) : List Bool :=
  [decide (1 < word.length) && word.headD false]

/-- The two different one-block inputs collide, but appending the same block separates them. -/
example : ¬ IsBlockExtendableOn (fun _ => 1) (boundedBlockWordValid (fun _ => 1) (fun _ => 1))
    firstBitAfterExtension := by
  intro h
  unfold IsBlockExtendableOn at h
  have he := h (key := []) (left := [false]) (right := [true]) (block := [false])
    (by decide) (by decide) (by decide) (by decide)
  exact (by decide :
    firstBitAfterExtension [] [false, false] ≠ firstBitAfterExtension [] [true, false]) he

/-- The inner CBC hypothesis needs security only on nonempty queries, even though the composition
accepts the empty message. The block width is the identity schedule. -/
example {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (hashThenPRFWordRealGame id
        (boundedBlockWordValid id (fun _ => 1)) (fun _ => cbcMacFamily F) F A n))
      (fun A n => (ProbComp.eval (hashThenPRFWordIdealRun id
        (boundedBlockWordValid id (fun _ => 1)) A (n, []))).map Prod.fst)
      (IsOraclePPT encBool) := by
  have hExtend :
      IsBlockExtendableOn id (boundedBlockWordValid id (fun _ => 1)) (cbcMacFamily F) := by
    intro key left right block hl hr _ hEq
    exact cbcMacFamily_append_congr F
      (boundedBlockWordValid_spec.mp hl).1 (boundedBlockWordValid_spec.mp hr).1 hEq
  refine PrefixFreePseudorandomFunctionOn.encrypted_indistinguishable
    (width := id) (ℓ := fun _ => 1) ?_ (fun key => length_cbcMacFamily hF.length_eq key [])
    hF .id' (.const 1) hExtend negligible_inv_two_pow
  exact hF.prefixFreePRF_cbcMac (.const 2)

end Cslib.Crypto.PRF.Tests

end

section

namespace CslibFrontierTests.Crypto.EnhancedTargetCollisionResistant

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/- ## Nonvacuity witnesses and positive instance -/

/-- Explicit PPT adversary refuting `EnhancedTargetCollisionResistant` for `fun _ _ m => m` when
`keyLen n = n + 1`: apply `flipHeadBit` to `k` and return `(k', [])`. -/
noncomputable def flipHeadEnhancedAdversary : EnhancedTargetCollisionFinder where
  choose _ := pure ([], [])
  find _ _ key := pure (flipHeadBit key, [])

theorem isPPT_flipHeadEnhancedAdversary : flipHeadEnhancedAdversary.IsPPT where
  choose := (ComputableInPolyTime.const (([], []) : List Bool × List Bool)).isPPTOn
  find := by
    let E := encProd encUnary (encProd encBits encBits)
    have hk : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) E encBits := by
      polytime
    exact ((computableInPolyTime_flipHeadBit.comp hk).prod
      (ComputableInPolyTime.const ([] : List Bool))).isPPTOn

/-- Nonvacuity witness for `EnhancedTargetCollisionResistant` and
`EnhancedTargetCollisionResistantOn` (at `valid := fun _ _ => true`): ignoring the key
(`H(k, m) := m`, `keyLen n := n + 1`) is broken with probability `1` by flipping the first bit of
`k` on `m₀ = m' = []`. -/
theorem not_enhancedTargetCollisionResistant_snd_msg :
    ¬ EnhancedTargetCollisionResistant (fun n => n + 1) (fun _ _ m => m) := by
  refine not_enhancedTargetCollisionResistantOn_of_eventually_le_succProbability one_ne_zero
    flipHeadEnhancedAdversary isPPT_flipHeadEnhancedAdversary
    (Filter.Eventually.of_forall fun n => ?_)
  have heval :
      ProbComp.eval (enhancedTargetCollisionGame (fun n => n + 1) (fun _ _ m => m)
        (fun _ _ => true) flipHeadEnhancedAdversary n) = PMF.pure true := by
    simp only [enhancedTargetCollisionGame, flipHeadEnhancedAdversary, ProbComp.eval_bind,
      ProbComp.eval_pure, pure_bind, BitString.eval_sampleList]
    trans (BitString.uniformList (n + 1)).bind fun _ => PMF.pure true
    · apply PMF.bind_congr_on_support; intro k hk
      have hkLen : k.length = n + 1 := BitString.length_of_mem_support_uniformList hk
      have hflipLen : (flipHeadBit k).length = n + 1 := by
        cases k with
        | nil => simp at hkLen
        | cons _ _ => simpa [flipHeadBit] using hkLen
      congr 1
      rw [isEnhancedTargetCollision_eq_true_iff]
      exact ⟨rfl, rfl, hflipLen, fun heq => flipHeadBit_ne_self k (Prod.mk.inj heq).1, rfl⟩
    · simp [PMF.bind_const]
  rw [heval, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

noncomputable def zeroKeyedFinder : EnhancedTargetCollisionFinder where
  choose _ := pure ([], [])
  find _ _ key := pure (key, [true])

theorem isPPT_zeroKeyedFinder : zeroKeyedFinder.IsPPT where
  choose := (ComputableInPolyTime.const (([], []) : List Bool × List Bool)).isPPTOn
  find := by
    let E := encProd encUnary (encProd encBits encBits)
    have hk : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) E encBits := by
      polytime
    exact (hk.prod (ComputableInPolyTime.const ([true] : List Bool))).isPPTOn

/-- Nonvacuity witness for `KeyedHashFamily.EnhancedTargetCollisionResistant` using the shared
constant `zeroKeyedHashFamily`. -/
theorem not_enhancedTargetCollisionResistant_zeroKeyedHashFamily :
    ¬ zeroKeyedHashFamily.EnhancedTargetCollisionResistant := by
  refine not_enhancedTargetCollisionResistantOn_of_eventually_le_succProbability one_ne_zero
    zeroKeyedFinder isPPT_zeroKeyedFinder (Filter.Eventually.of_forall fun n => ?_)
  have heval :
      ProbComp.eval (enhancedTargetCollisionGame zeroKeyedHashFamily.keyLen
        zeroKeyedHashFamily.eval (fun _ _ => true) zeroKeyedFinder n) = PMF.pure true := by
    simp only [enhancedTargetCollisionGame, zeroKeyedFinder, zeroKeyedHashFamily_keyLen,
      ProbComp.eval_bind, ProbComp.eval_pure, pure_bind, BitString.eval_sampleList]
    trans (BitString.uniformList n).bind fun _ => PMF.pure true
    · apply PMF.bind_congr_on_support; intro k hk
      have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
      congr 1
      rw [isEnhancedTargetCollision_eq_true_iff]
      refine ⟨rfl, rfl, hkLen, ?_, rfl⟩
      intro heq
      have hnil : ([] : List Bool) = [true] := (Prod.mk.inj heq).2.symm
      cases hnil
    · simp [PMF.bind_const]
  rw [heval, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- Positive nonvacuity: when keys have length `0`, the identity function `H(k, m) := m` IS
unconditionally enhanced target collision-resistant. -/
theorem enhancedTargetCollisionResistant_zeroKey_id :
    EnhancedTargetCollisionResistant (fun _ => 0) (fun _ _ m => m) := by
  apply EnhancedTargetCollisionResistantOn.of_negligible
  intro adversary _
  have heval (n : ℕ) :
      ProbComp.eval (enhancedTargetCollisionGame (fun _ => 0) (fun _ _ m => m)
        (fun _ _ => true) adversary n) = PMF.pure false := by
    simp only [enhancedTargetCollisionGame, ProbComp.eval_bind, ProbComp.eval_pure]
    trans (ProbComp.eval (adversary.choose n)).bind fun _ => PMF.pure false
    · apply PMF.bind_congr_on_support; intro choice _
      trans (BitString.uniformList 0).bind fun _ => PMF.pure false
      · rw [BitString.eval_sampleList]
        apply PMF.bind_congr_on_support; intro k hk
        have hk0 : k = [] := List.eq_nil_of_length_eq_zero
          (BitString.length_of_mem_support_uniformList hk)
        trans (ProbComp.eval (adversary.find n choice.2 k)).bind fun _ => PMF.pure false
        · apply PMF.bind_congr_on_support; intro ans _
          congr 1
          rw [Bool.eq_false_iff]
          intro hcol
          obtain ⟨_, _, hk'0, hne, hm_eq⟩ := isEnhancedTargetCollision_eq_true_iff.mp hcol
          exact hne (Prod.ext ((List.eq_nil_of_length_eq_zero hk'0).trans hk0.symm) hm_eq)
        · simp [PMF.bind_const]
      · simp [PMF.bind_const]
    · simp [PMF.bind_const]
  simp only [heval, Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toNNReal_zero, negligible_zero]

/- ## Concrete checks and consumer compositions -/

/-- Concrete evaluation of `appendKeyHash`. -/
example :
    appendKeyHash (fun _ _ m => m) 2 [true, false] [true] = [true, true, false] := rfl

/-- Distinct keys collide for `H(k, m) := m`, accepted when `k'` has length `keyLen n`. -/
example :
    isEnhancedTargetCollision id (fun _ _ m => m) (fun _ _ => true) 2
      [false, true] [true] [true, true] [true] = true := by
  decide

/-- Identical `(k', m') = (k, m₀)` is not an enhanced target collision. -/
example :
    isEnhancedTargetCollision id (fun _ _ m => m) (fun _ _ => true) 2
      [false, true] [true] [false, true] [true] = false := by
  decide

/-- Appending the key blocks cross-key collisions in `isEnhancedTargetCollision`. -/
example :
    isEnhancedTargetCollision id (appendKeyHash (fun _ _ m => m)) (fun _ _ => true) 2
      [false, true] [true] [true, true] [true] = false := by
  decide

/-- Concrete consumer composition: `appendKeyHash` preserves `TargetCollisionResistant` for the
zero-length-key identity `enhancedTargetCollisionResistant_zeroKey_id`. -/
theorem targetCollisionResistant_appendKeyHash_zeroKey_id :
    TargetCollisionResistant (fun _ => 0) (appendKeyHash (fun _ _ m => m)) :=
  EnhancedTargetCollisionResistantOn.targetCollisionResistantOn
    (TargetCollisionResistantOn.enhancedTargetCollisionResistantOn_appendKeyHash
      (EnhancedTargetCollisionResistantOn.targetCollisionResistantOn
        enhancedTargetCollisionResistant_zeroKey_id))

/-- Composing `HashFamily.targetCollisionResistant_toKeyedHashFamily`, Exercise 8.27(d), and
`KeyedHashFamily.EnhancedTargetCollisionResistant.targetCollisionResistant` preserves
`KeyedHashFamily.TargetCollisionResistant`. -/
theorem targetCollisionResistant_appendKeyHash_of_hashFamily
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    hH.toKeyedHashFamily.appendKeyHash.TargetCollisionResistant :=
  hH.targetCollisionResistant_toKeyedHashFamily
    |>.enhancedTargetCollisionResistant_appendKeyHash
    |>.targetCollisionResistant

/- ## Hypothesis necessity counterexamples -/

/-- Counterexample 1 (explicit `(k', m')` pair when `k'.length == keyLen n` is omitted):
for every `k` of length `n + 1`, taking `m₀ := []`, `k' := []`, and `m' := k` satisfies
`(k, m₀) ≠ (k', m')` and
`appendKeyHash (fun _ _ m => m) n k' m' = appendKeyHash (fun _ _ m => m) n k m₀`.
Without the `k'.length = keyLen n` check, an adversary can break Exercise 8.27(d) on the
unconditionally TCR hash `H(k, m) := m` by returning `k' = []`, `m' = k` on `(n + 1)`-bit keys. -/
theorem counterexample_missing_keyLen_check (n : ℕ) (k : List Bool) (hk : k.length = n + 1) :
    (k, ([] : List Bool)) ≠ ([], k) ∧
      appendKeyHash (fun _ _ m => m) n [] k = appendKeyHash (fun _ _ m => m) n k [] := by
  refine ⟨?_, ?_⟩
  · intro heq
    have hk0 : k = [] := (Prod.mk.inj heq).1
    simp [hk0] at hk
  · simp [appendKeyHash]

/-- Counterexample 2 (explicit `(k', m')` pair when `valid n m'` is omitted):
taking `H(k, m) := m.take 1`, `m₀ := [false]`, and `m' := [false, false]` with `k' := k`, checks
that `m₀` has length `1`, `(k, m₀) ≠ (k, m')`, and
`appendKeyHash H n k m' = appendKeyHash H n k m₀`.
Without the `valid n m'` check, an adversary can break Exercise 8.27(d) on the injective (hence
TCR) family `m ↦ m.take 1` over `valid n m := (m.length == 1)` even with `k' = k`. -/
theorem counterexample_missing_valid_check (n : ℕ) (k : List Bool) :
    let H : ℕ → List Bool → List Bool → List Bool := fun _ _ m => m.take 1
    let m₀ : List Bool := [false]
    let m' : List Bool := [false, false]
    m₀.length = 1 ∧ (k, m₀) ≠ (k, m') ∧ appendKeyHash H n k m' = appendKeyHash H n k m₀ := by
  simp [appendKeyHash]

end CslibFrontierTests.Crypto.EnhancedTargetCollisionResistant

end
