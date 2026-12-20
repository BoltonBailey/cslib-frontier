/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
public import CslibFrontier.Crypto.Computational.PseudorandomPermutation
import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizeOraclePPT

/-!
# The Luby–Rackoff block ciphers from a pseudorandom function

From a keyed family `family` with `n`-bit keys, inputs and outputs, the Luby–Rackoff cipher
`lubyRackoffCipher` ([BonehShoup2023], Section 4.5) has `3 * n`-bit keys `k₁ ++ k₂ ++ k₃` and
`2 * n`-bit blocks `u ++ v`. Encryption computes three Feistel rounds
`w = u ⊕ F(k₁, v)`, `x = v ⊕ F(k₂, w)`, `y = w ⊕ F(k₃, x)` and outputs `x ++ y`; decryption runs
the rounds backwards.

**Luby–Rackoff theorem** ([BonehShoup2023], Theorem 4.9): if `family` is a pseudorandom function,
the Luby–Rackoff cipher is a pseudorandom permutation
(`PseudorandomFunction.prp_lubyRackoffCipher`).
The proof follows the textbook. The 3-wise parallel composition of the PRF
(`PseudorandomFunction.multiKey_constantCount`) replaces the three keyed rounds with independent
random functions.
The adapter `lubyRackoffAdversary` turns a block-cipher adversary into a three-channel one, which
costs one oracle-PPT reduction (`isOraclePPT_lubyRackoffAdversary`). With random rounds, the
information-theoretic bound `LubyRackoff.advantage_feistel3RandomRoundsGame_idealPermGame_le`
compares the network with a uniform permutation of `2 * n`-bit blocks for deterministic adversaries;
fixing the private coins of the adversary (`ProbOracleComp.coinLaw`) transfers it to randomized
ones (`advantage_lubyRackoffRandomRounds_prpIdealGame_le`).

**Four rounds** ([LubyRackoff1988]; [KatzLindell2020], Section 8.6, locator not verified): the
four-round cipher `lubyRackoff4Cipher` (keys `k₁ ++ k₂ ++ k₃ ++ k₄`) is a strong pseudorandom
permutation, secure against adversaries that may also decrypt
(`PseudorandomFunction.strongPRP_lubyRackoff4Cipher`); strongly secure block ciphers are
[BonehShoup2023], Section 4.1.3 and Exercise 4.9. The proof has the same structure, with the
bidirectional adapter `strongLubyRackoffAdversary`, four PRF channels and the finite-group bound
`LubyRackoff.advantage_feistel4StrongRandomRoundsGame_idealStrongGame_le`.

## Main definitions

* `Cslib.Crypto.feistelRoundWord`, `Cslib.Crypto.feistelNetworkWord`,
  `Cslib.Crypto.feistelNetworkWordInv`: Feistel rounds on words with round oracles.
* `Cslib.Crypto.lubyRackoffEncrypt`, `Cslib.Crypto.lubyRackoffDecrypt`,
  `Cslib.Crypto.lubyRackoffCipher`: the three-round Luby–Rackoff block cipher.
* `Cslib.Crypto.feistelRoundQuery`, `Cslib.Crypto.feistelNetworkQuery`,
  `Cslib.Crypto.feistelNetworkInvQuery`, `Cslib.Crypto.lubyRackoffQuery`,
  `Cslib.Crypto.strongLubyRackoffQuery`: word-level Feistel query helpers reading round functions
  from PRF channels (truncating replies).
* `Cslib.Crypto.lubyRackoffAdversary`: the three-key PRF reduction wrapping
  `Cslib.Crypto.LubyRackoff.feistel3MultiKeyAdversary` through `pairCodec` (normalizing oracle
  replies via `BitString.ofList`).
* `Cslib.Crypto.lubyRackoff4Encrypt`, `Cslib.Crypto.lubyRackoff4Decrypt`,
  `Cslib.Crypto.lubyRackoff4Cipher`: the four-round cipher.
* `Cslib.Crypto.strongLubyRackoffAdversary`: the bidirectional four-key PRF reduction wrapping
  `Cslib.Crypto.LubyRackoff.feistel4StrongMultiKeyAdversary` through `strongPermCodec`
  (normalizing oracle replies via `BitString.ofList`).
* `Cslib.Crypto.pairCodec`, `Cslib.Crypto.strongPermCodec`: block queries on pairs of `n`-bit
  halves, forward and in both directions, on the word channels.

## Main results

* `Cslib.Crypto.isQueryBounded_lubyRackoffAdversary`,
  `Cslib.Crypto.isOraclePPT_lubyRackoffAdversary`: query-blowup and oracle-PPT reduction
  certificates for the three-round adapter.
* `Cslib.Crypto.interpret_prfMultiReduction_lubyRackoffAdversary`,
  `Cslib.Crypto.interpret_prfMultiReduction_strongLubyRackoffAdversary`: against every table, the
  word hybrid reductions of the two adapters are the finite reductions
  `Cslib.Crypto.LubyRackoff.feistel3Reduction` and
  `Cslib.Crypto.LubyRackoff.feistel4StrongReduction` of the adapted adversary.
* `Cslib.Crypto.eval_prpRealGame_lubyRackoffCipher`: the real chosen-plaintext experiment is the
  real three-key experiment of the reduction.
* `Cslib.Crypto.advantage_lubyRackoffRandomRounds_prpIdealGame_le`: with random rounds, a
  `Q`-query adversary has advantage at most `2 * Q.choose 2 / 2 ^ n + Q.choose 2 / 4 ^ n` against a
  uniform permutation.
* `Cslib.Crypto.PseudorandomFunction.prp_lubyRackoffCipher`: the Luby–Rackoff theorem.
* `Cslib.Crypto.isQueryBounded_strongLubyRackoffAdversary`,
  `Cslib.Crypto.isOraclePPT_strongLubyRackoffAdversary`,
  `Cslib.Crypto.eval_strongPRPRealGame_lubyRackoff4Cipher`,
  `Cslib.Crypto.advantage_lubyRackoff4RandomRounds_strongPRPIdealGame_le`: the four-round
  reduction and the random-round bound `2 * Q.choose 2 / 2 ^ n + 2 * Q.choose 2 / 4 ^ n`.
* `Cslib.Crypto.PseudorandomFunction.strongPRP_lubyRackoff4Cipher`,
  `Cslib.Crypto.PseudorandomFunction.prp_lubyRackoff4Cipher`: the four-round cipher is a strong
  pseudorandom permutation, hence a pseudorandom permutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 4.1.3 (p. 101), Exercise 4.9 (p. 169), Section 4.5 (printed pp. 141–147), Theorem 4.9
  (p. 143) and Exercise 4.26 (pp. 174–175).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020]:
  Section 8.6 (locator not verified).
* [M. Luby, C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*][LubyRackoff1988].
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Feistel networks on words -/

/-- One Feistel round `a ++ b ↦ b ++ (a ⊕ g b)` on a word with `n`-bit halves. -/
@[expose] def feistelRoundWord (g : List Bool → List Bool) (n : ℕ) (block : List Bool) :
    List Bool :=
  block.drop n ++ List.zipWith Bool.xor (block.take n) (g (block.drop n))

/-- The inverse Feistel round `c ++ d ↦ (d ⊕ g c) ++ c` on a word with `n`-bit halves. -/
@[expose] def feistelInvRoundWord (g : List Bool → List Bool) (n : ℕ) (block : List Bool) :
    List Bool :=
  List.zipWith Bool.xor (block.drop n) (g (block.take n)) ++ block.take n

/-- Feistel rounds with the round oracles `gs`, applied in order. -/
@[expose] def feistelNetworkWord (gs : List (List Bool → List Bool)) (n : ℕ) (block : List Bool) :
    List Bool :=
  gs.foldl (fun word g => feistelRoundWord g n word) block

/-- Inverse Feistel rounds with the round oracles `gs`, applied in reverse order. -/
@[expose] def feistelNetworkWordInv (gs : List (List Bool → List Bool)) (n : ℕ)
    (block : List Bool) : List Bool :=
  gs.foldr (fun g word => feistelInvRoundWord g n word) block

/-- The halves of a `2 * n`-bit block. -/
private def splitBlock (n : ℕ) (block : List Bool) : BitString n × BitString n :=
  (BitString.ofList n (block.take n), BitString.ofList n (block.drop n))

/-- The block with the given halves. -/
private def joinBlock {n : ℕ} (halves : BitString n × BitString n) : List Bool :=
  List.ofFn halves.1 ++ List.ofFn halves.2

private theorem length_joinBlock {n : ℕ} (halves : BitString n × BitString n) :
    (joinBlock halves).length = 2 * n := by
  simp only [joinBlock, List.length_append, List.length_ofFn]; omega

private theorem joinBlock_splitBlock {n : ℕ} {block : List Bool} (hblock : block.length = 2 * n) :
    joinBlock (splitBlock n block) = block := by
  simp only [joinBlock, splitBlock]
  rw [BitString.ofFn_ofList (by simp only [List.length_take]; omega),
    BitString.ofFn_ofList (by simp only [List.length_drop]; omega), List.take_append_drop]

private theorem splitBlock_joinBlock {n : ℕ} (halves : BitString n × BitString n) :
    splitBlock n (joinBlock halves) = halves := by
  simp [splitBlock, joinBlock]

/-- A function oracle `g` represents `f` on `n`-bit strings. -/
private abbrev Represents {n : ℕ} (g : List Bool → List Bool) (f : BitString n → BitString n) :
    Prop :=
  ∀ x, g (List.ofFn x) = List.ofFn (f x)

private theorem feistelRoundWord_joinBlock {n : ℕ} {g : List Bool → List Bool}
    {f : BitString n → BitString n} (h : Represents g f) :
    ∀ halves : BitString n × BitString n,
      feistelRoundWord g n (joinBlock halves) = joinBlock (LubyRackoff.feistelRound f halves)
  | ⟨_, _⟩ => by
    simp only [feistelRoundWord, joinBlock, LubyRackoff.feistelRound,
      List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, h, ← BitString.ofFn_add]

private theorem feistelInvRoundWord_joinBlock {n : ℕ} {g : List Bool → List Bool}
    {f : BitString n → BitString n} (h : Represents g f) :
    ∀ halves : BitString n × BitString n,
      feistelInvRoundWord g n (joinBlock halves) =
        joinBlock (LubyRackoff.feistelInvRound f halves)
  | ⟨_, _⟩ => by
    simp only [feistelInvRoundWord, joinBlock, LubyRackoff.feistelInvRound,
      List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, h, BitString.sub_eq_add,
      ← BitString.ofFn_add]

/-- Word-level Feistel rounds compute the Feistel network of the round functions they represent.
-/
private theorem feistelNetworkWord_joinBlock {n : ℕ} {gs : List (List Bool → List Bool)}
    {fs : List (BitString n → BitString n)} (h : List.Forall₂ Represents gs fs)
    (halves : BitString n × BitString n) :
    feistelNetworkWord gs n (joinBlock halves) =
      joinBlock (LubyRackoff.feistelNetwork fs halves) := by
  induction h generalizing halves with
  | nil => rfl
  | cons hg _ ih =>
    rw [feistelNetworkWord, List.foldl_cons, ← feistelNetworkWord, feistelRoundWord_joinBlock hg,
      ih, LubyRackoff.feistelNetwork_cons]; rfl

/-- Word-level inverse rounds compute the inverse Feistel network. -/
private theorem feistelNetworkWordInv_joinBlock {n : ℕ} {gs : List (List Bool → List Bool)}
    {fs : List (BitString n → BitString n)} (h : List.Forall₂ Represents gs fs)
    (halves : BitString n × BitString n) :
    feistelNetworkWordInv gs n (joinBlock halves) =
      joinBlock ((LubyRackoff.feistelNetwork fs).symm halves) := by
  induction h generalizing halves with
  | nil => rfl
  | cons hg _ ih =>
    rw [feistelNetworkWordInv, List.foldr_cons, ← feistelNetworkWordInv, ih,
      feistelInvRoundWord_joinBlock hg, LubyRackoff.feistelNetwork_cons]; rfl

/-! ### The cipher -/

section Cipher

variable (family : List Bool → List Bool → List Bool)

/-- Luby–Rackoff encryption of a block `u ++ v` under a key `k₁ ++ k₂ ++ k₃`
([BonehShoup2023], Section 4.5): three Feistel rounds keyed by the blocks of the key. -/
@[expose] def lubyRackoffEncrypt (n : ℕ) (key : List Bool) : List Bool → List Bool :=
  feistelNetworkWord
    [family (keyBlock n 0 key), family (keyBlock n 1 key), family (keyBlock n 2 key)] n

/-- Luby–Rackoff decryption of a block `x ++ y` under a key `k₁ ++ k₂ ++ k₃`
([BonehShoup2023], Section 4.5). -/
@[expose] def lubyRackoffDecrypt (n : ℕ) (key : List Bool) : List Bool → List Bool :=
  feistelNetworkWordInv
    [family (keyBlock n 0 key), family (keyBlock n 1 key), family (keyBlock n 2 key)] n

variable {family}

/-- The round function on `n`-bit strings induced by the `i`-th key block. -/
private def roundFunction (family : List Bool → List Bool → List Bool) (n i : ℕ)
    (key : List Bool) (x : BitString n) : BitString n :=
  BitString.ofList n (family (keyBlock n i key) (List.ofFn x))

private theorem represents_roundFunction
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n t i : ℕ} {key : List Bool} (hkey : key.length = t * n) (hi : i < t) :
    Represents (family (keyBlock n i key)) (roundFunction family n i key) := by
  intro x
  have hblock := length_keyBlock hkey hi
  rw [roundFunction, BitString.ofFn_ofList
    ((hlength _ _ (by rw [List.length_ofFn, hblock])).trans hblock)]

private theorem lubyRackoffEncrypt_eq
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {key block : List Bool} (hkey : key.length = 3 * n) (hblock : block.length = 2 * n) :
    lubyRackoffEncrypt family n key block =
      joinBlock (LubyRackoff.feistel3 (roundFunction family n 0 key) (roundFunction family n 1 key)
        (roundFunction family n 2 key) (splitBlock n block)) := by
  have hrep {i} (hi : i < 3) := represents_roundFunction hlength hkey hi
  conv_lhs => rw [← joinBlock_splitBlock hblock]
  exact feistelNetworkWord_joinBlock
    (.cons (hrep (by decide)) (.cons (hrep (by decide)) (.cons (hrep (by decide)) .nil))) _

private theorem lubyRackoffDecrypt_eq
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {key block : List Bool} (hkey : key.length = 3 * n) (hblock : block.length = 2 * n) :
    lubyRackoffDecrypt family n key block =
      joinBlock ((LubyRackoff.feistel3 (roundFunction family n 0 key)
        (roundFunction family n 1 key) (roundFunction family n 2 key)).symm
          (splitBlock n block)) := by
  have hrep {i} (hi : i < 3) := represents_roundFunction hlength hkey hi
  conv_lhs => rw [← joinBlock_splitBlock hblock]
  exact feistelNetworkWordInv_joinBlock
    (.cons (hrep (by decide)) (.cons (hrep (by decide)) (.cons (hrep (by decide)) .nil))) _

variable (family) in
/-- The three-round Luby–Rackoff block cipher with `3 * n`-bit keys and `2 * n`-bit blocks, built
from a length-preserving keyed family computable in polynomial time ([BonehShoup2023],
Section 4.5). -/
@[expose] def lubyRackoffCipher
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length) :
    BlockCipher where
  keyLen n := 3 * n
  blockLen n := 2 * n
  keyLen_polyTime := by realize_ppt
  blockLen_polyTime := by realize_ppt
  encrypt := lubyRackoffEncrypt family
  decrypt := lubyRackoffDecrypt family
  encrypt_polyTime := by
    simp only [lubyRackoffEncrypt, feistelNetworkWord, List.foldl_cons, List.foldl_nil]
    realize_ppt [feistelRoundWord, keyBlock]
  decrypt_polyTime := by
    simp only [lubyRackoffDecrypt, feistelNetworkWordInv, List.foldr_cons, List.foldr_nil]
    realize_ppt [feistelInvRoundWord, keyBlock]
  length_encrypt n key block hkey hblock := by
    rw [lubyRackoffEncrypt_eq hlength hkey hblock, length_joinBlock]
  length_decrypt n key block hkey hblock := by
    rw [lubyRackoffDecrypt_eq hlength hkey hblock, length_joinBlock]
  decrypt_encrypt n key block hkey hblock := by
    rw [lubyRackoffDecrypt_eq hlength hkey (by rw [lubyRackoffEncrypt_eq hlength hkey hblock,
      length_joinBlock]), lubyRackoffEncrypt_eq hlength hkey hblock, splitBlock_joinBlock,
      Equiv.symm_apply_apply, joinBlock_splitBlock hblock]
  encrypt_decrypt n key block hkey hblock := by
    rw [lubyRackoffEncrypt_eq hlength hkey (by rw [lubyRackoffDecrypt_eq hlength hkey hblock,
      length_joinBlock]), lubyRackoffDecrypt_eq hlength hkey hblock, splitBlock_joinBlock,
      Equiv.apply_symm_apply, joinBlock_splitBlock hblock]

end Cipher

/-! ### Feistel rounds through PRF channels -/

section Queries

variable {t : ℕ}

/-- One Feistel round on a word with `n`-bit halves, reading the round function from channel `i`.
The reply is cut at `n` bits, which changes nothing for replies of the declared length. -/
@[expose] def feistelRoundQuery (i : Fin t) (n : ℕ) (block : List Bool) :
    FunctionOracleComp (Fin t) (List Bool) :=
  (fun reply => block.drop n ++ List.zipWith Bool.xor (block.take n) reply) <$>
    (List.take n <$> ProbOracleComp.query (i, block.drop n))

/-- One inverse Feistel round on a word with `n`-bit halves, reading the round function from
channel `i`. -/
@[expose] def feistelInvRoundQuery (i : Fin t) (n : ℕ) (block : List Bool) :
    FunctionOracleComp (Fin t) (List Bool) :=
  (fun reply => List.zipWith Bool.xor (block.drop n) reply ++ block.take n) <$>
    (List.take n <$> ProbOracleComp.query (i, block.take n))

/-- Feistel rounds reading the round functions from the channels `rounds`, in order. -/
@[expose] def feistelNetworkQuery (rounds : List (Fin t)) (n : ℕ) (block : List Bool) :
    FunctionOracleComp (Fin t) (List Bool) :=
  rounds.foldlM (fun word i => feistelRoundQuery i n word) block

/-- Inverse Feistel rounds reading the round functions from the channels `rounds`, in reverse
order. -/
@[expose] def feistelNetworkInvQuery (rounds : List (Fin t)) (n : ℕ) (block : List Bool) :
    FunctionOracleComp (Fin t) (List Bool) :=
  rounds.foldrM (fun i word => feistelInvRoundQuery i n word) block

end Queries

/-! ### The reduction to three PRF keys -/

/-- `2 * n`-bit strings as pairs of `n`-bit halves. -/
private def blockEquiv (n : ℕ) : BitString (2 * n) ≃ BitString n × BitString n where
  toFun z := splitBlock n (List.ofFn z)
  invFun halves := BitString.ofList (2 * n) (joinBlock halves)
  left_inv z := by dsimp only; rw [joinBlock_splitBlock List.length_ofFn, BitString.ofList_ofFn]
  right_inv h := by
    dsimp only; rw [BitString.ofFn_ofList (length_joinBlock h), splitBlock_joinBlock]

/-- Pairs of `n`-bit halves as their `2 * n`-bit blocks on the single word channel: the pair
`(u, v)` travels as the block `u ++ v`, and a request of another length carries no query. -/
def pairCodec (n : ℕ) :
    OracleCodec Unit (BitString n × BitString n) fun _ => BitString n × BitString n :=
  (OracleCodec.bitString (2 * n)).comap (blockEquiv n).symm
    fun _ => (blockEquiv n).symm.toEmbedding

/-- Answer one block query through three PRF channels, which provide the three Feistel rounds.
Malformed blocks are answered with `[]` without querying. -/
@[expose] def lubyRackoffQuery (n : ℕ) (block : List Bool) : FunctionOracleComp (Fin 3)
    (List Bool) :=
  if block.length = 2 * n then feistelNetworkQuery [0, 1, 2] n block else pure []

/-- Run a block-cipher adversary against three PRF channels by wrapping the canonical finite
adapter `LubyRackoff.feistel3MultiKeyAdversary` with `pairCodec` and `n`-bit word codecs. -/
@[expose] def lubyRackoffAdversary (adversary : OracleDistinguisher) : MultiKeyDistinguisher 3 :=
  fun n aux =>
    ProbOracleComp.simulate
      (fun q : Fin 3 × BitString n =>
        BitString.ofList n <$> ProbOracleComp.query (q.1, List.ofFn q.2))
      (LubyRackoff.feistel3MultiKeyAdversary ((pairCodec n).adapt (adversary n aux)))

private def feistelRoundQueryPad {t : ℕ} (i : Fin t) (n : ℕ) (block : List Bool) :
    FunctionOracleComp (Fin t) (List Bool) :=
  (fun raw => block.drop n ++ List.zipWith Bool.xor (block.take n) (BitString.listRow n 0 raw)) <$>
    (List.take n <$> ProbOracleComp.query (i, block.drop n))

private def feistelInvRoundQueryPad {t : ℕ} (i : Fin t) (n : ℕ) (block : List Bool) :
    FunctionOracleComp (Fin t) (List Bool) :=
  (fun raw => List.zipWith Bool.xor (block.drop n) (BitString.listRow n 0 raw) ++ block.take n) <$>
    (List.take n <$> ProbOracleComp.query (i, block.take n))

private theorem runWith_feistelRoundQueryPad {t : ℕ} (i : Fin t) (n : ℕ)
    (a b : BitString n) {State : Type}
    (oracle : Fin t × List Bool → StateT State PMF (List Bool)) (state : State) :
    ProbOracleComp.runWith oracle (feistelRoundQueryPad i n (joinBlock (a, b))) state =
      (oracle (i, List.ofFn b) state).map fun p =>
        (joinBlock (b, a + BitString.ofList n p.1), p.2) := by
  simp only [feistelRoundQueryPad, joinBlock, List.take_left' List.length_ofFn,
    List.drop_left' List.length_ofFn, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.map_comp, Prod.map, id_eq, Function.comp_def, BitString.listRow_zero, BitString.ofList_take,
    ← BitString.ofFn_add]

private theorem runWith_feistelInvRoundQueryPad {t : ℕ} (i : Fin t) (n : ℕ)
    (a b : BitString n) {State : Type}
    (oracle : Fin t × List Bool → StateT State PMF (List Bool)) (state : State) :
    ProbOracleComp.runWith oracle (feistelInvRoundQueryPad i n (joinBlock (a, b))) state =
      (oracle (i, List.ofFn a) state).map fun p =>
        (joinBlock (b - BitString.ofList n p.1, a), p.2) := by
  simp only [feistelInvRoundQueryPad, joinBlock, List.take_left' List.length_ofFn,
    List.drop_left' List.length_ofFn, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.map_comp, Prod.map, id_eq, Function.comp_def, BitString.listRow_zero, BitString.ofList_take,
    BitString.sub_eq_add, ← BitString.ofFn_add]

private theorem runWith_feistel3MultiKeyAdversary_eq_pad (adversary : OracleDistinguisher)
    (n : ℕ) (aux : List Bool) {State : Type}
    (oracle : Fin 3 × List Bool → StateT State PMF (List Bool)) (state : State) :
    ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate
          (fun q : Fin 3 × BitString n =>
            BitString.ofList n <$> ProbOracleComp.query (q.1, List.ofFn q.2))
          (LubyRackoff.feistel3MultiKeyAdversary ((pairCodec n).adapt (adversary n aux)))) state =
      ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate (fun request =>
          if request.2.length = 2 * n then
            feistelRoundQueryPad 0 n request.2 >>= feistelRoundQueryPad 1 n >>=
              feistelRoundQueryPad 2 n
          else pure []) (adversary n aux)) state := by
  simp only [LubyRackoff.feistel3MultiKeyAdversary, OracleCodec.adapt,
    ProbOracleComp.runWith_simulate]
  congr 2 with ⟨⟨⟩, block⟩ s : 2
  simp only [pairCodec, OracleCodec.comap, OracleCodec.bitString, OracleCodec.functionOracle]
  by_cases hblock : block.length = 2 * n
  · rcases hsb : splitBlock n block with ⟨a, b⟩
    have hjoin : block = joinBlock (a, b) := by rw [← hsb, joinBlock_splitBlock hblock]
    simp only [hblock, ↓reduceIte, Option.map_some, Equiv.symm_symm,
      Function.Embedding.trans_apply, blockEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
      Function.Embedding.coeFn_mk, BitString.ofFn_ofList hblock, hsb,
      LubyRackoff.feistel3ChannelQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
      PMF.pure_map, Prod.map, id_eq, Function.comp_def]
    conv_rhs => rw [hjoin]
    simp only [runWith_feistelRoundQueryPad, PMF.bind_bind, PMF.map, PMF.pure_bind,
      Function.comp_def]
    simp only [BitString.ofFn_ofList (length_joinBlock _)]
  · simp [hblock]

/-- Direct strict oracle-PPT certificate for `LubyRackoff.feistel3MultiKeyAdversary` adapted to
three word PRF channels. -/
private theorem isOraclePPT_feistel3MultiKeyAdversary {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool fun n aux =>
      ProbOracleComp.simulate
        (fun q : Fin 3 × BitString n =>
          BitString.ofList n <$> ProbOracleComp.query (q.1, List.ofFn q.2))
        (LubyRackoff.feistel3MultiKeyAdversary ((pairCodec n).adapt (adversary n aux))) := by
  have hpad : IsOraclePPT encBool fun n aux =>
      ProbOracleComp.simulate (fun request =>
        if request.2.length = 2 * n then
          feistelRoundQueryPad (0 : Fin 3) n request.2 >>= feistelRoundQueryPad 1 n >>=
            feistelRoundQueryPad 2 n
        else pure []) (adversary n aux) := by
    realize_oracle_ppt [feistelRoundQueryPad]
  exact hpad.congr fun n aux _ oracle state =>
    (runWith_feistel3MultiKeyAdversary_eq_pad adversary n aux oracle state).symm

/-- The adapter is oracle PPT for every oracle-PPT block-cipher adversary. -/
theorem isOraclePPT_lubyRackoffAdversary {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (lubyRackoffAdversary adversary) :=
  isOraclePPT_feistel3MultiKeyAdversary hadversary

/-- The three-round Luby–Rackoff adapter `lubyRackoffAdversary` multiplies the query count by at
most `3` (`3 * q` PRF queries for a `q`-query PRP adversary). -/
theorem isQueryBounded_lubyRackoffAdversary {adversary : OracleDistinguisher} {n q : ℕ}
    {aux : List Bool} (hq : (adversary n aux).IsQueryBounded q) :
    (lubyRackoffAdversary adversary n aux).IsQueryBounded (3 * q) :=
  ProbOracleComp.isCostBounded_simulate (fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    (LubyRackoff.isQueryBounded_feistel3MultiKeyAdversary ((pairCodec n).isQueryBounded_adapt hq))

/-- Read a function of pairs of `n`-bit strings on `2 * n`-bit words, answering other words with
`[]`. -/
private def blockOracle (n : ℕ) (σ : BitString n × BitString n → BitString n × BitString n)
    (block : List Bool) : List Bool :=
  if block.length = 2 * n then joinBlock (σ (splitBlock n block)) else []

/-- A function of pairs of halves presents `blockOracle` on the word channel. -/
private theorem pairCodec_functionOracle (n : ℕ)
    (σ : BitString n × BitString n → BitString n × BitString n) :
    (pairCodec n).functionOracle (fun p => PMF.pure (σ p)) =
      fun request => PMF.pure (blockOracle n σ request.2) := by
  funext ⟨⟨⟩, block⟩
  unfold blockOracle
  by_cases hblock : block.length = 2 * n
  · simp [pairCodec, OracleCodec.functionOracle, OracleCodec.comap, OracleCodec.bitString, hblock,
      blockEquiv, BitString.ofFn_ofList, length_joinBlock, PMF.monad_map_eq_map]
  · simp [pairCodec, OracleCodec.functionOracle, OracleCodec.comap, OracleCodec.bitString, hblock]

/-- The real chosen-plaintext experiment of the Luby–Rackoff cipher is the real three-key
experiment of the adapter. -/
theorem eval_prpRealGame_lubyRackoffCipher {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval ((lubyRackoffCipher family hpoly hlen).prpRealGame
        adversary n) =
      ProbComp.eval (prfMultiRealGame family 3 (lubyRackoffAdversary adversary) n) := by
  dsimp only [BlockCipher.prpRealGame, BlockCipher.prpOracle, lubyRackoffCipher, prfMultiRealGame,
    lubyRackoffAdversary]
  simp only [ProbOracleComp.run_simulate, ProbOracleComp.run_map, ProbOracleComp.run_query,
    ProbComp.eval_bind, BitString.eval_sampleList]
  peel_binds key
  have hkeyLength : key.length = 3 * n := BitString.length_of_mem_support_uniformList key_mem
  have hchan : (fun q : Fin 3 × BitString n =>
      BitString.ofList n <$> pure (prfOracle family n (keyBlock n q.1 key) (List.ofFn q.2))) =
      fun q => (pure (roundFunction family n q.1 key q.2) : ProbComp (BitString n)) := by
    funext ⟨i, x⟩
    simp [prfOracle, roundFunction]
  rw [hchan, LubyRackoff.feistel3MultiKeyAdversary, ProbOracleComp.run_simulate]
  simp_rw [LubyRackoff.run_feistel3ChannelQuery (fun i x => roundFunction family n i key x)]
  simp only [ProbOracleComp.eval_run, ProbComp.eval_pure, OracleCodec.interpret_adapt,
    pairCodec_functionOracle]
  congr 2 with request : 1
  unfold blockOracle
  by_cases hblock : request.2.length = 2 * n
  · simp only [hblock, ↓reduceIte, lubyRackoffEncrypt_eq hlen hkeyLength hblock]; rfl
  · simp only [hblock, ↓reduceIte]

/-! ### Random rounds against a random permutation -/

/-- A permutation of `2 * n`-bit strings reads as the corresponding permutation of halves. -/
private theorem randomPermOracle_eq_blockOracle (n : ℕ) (π : Equiv.Perm (BitString (2 * n)))
    (block : List Bool) :
    randomPermOracle (2 * n) π block = blockOracle n ((blockEquiv n).permCongr π) block := by
  unfold randomPermOracle randomFunctionOracle blockOracle
  split_ifs with hblock
  · simp only [Equiv.permCongr_apply, blockEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      joinBlock_splitBlock hblock, joinBlock_splitBlock List.length_ofFn]
  · rfl

private theorem eval_multiChannel_randomFunction {t n : ℕ}
    (tables : Fin t → BitString n → BitString n) :
    (fun q : Fin t × BitString n =>
      BitString.ofList n <$> (pure (randomFunctionOracle n (tables q.1) (List.ofFn q.2)) :
        ProbComp (List Bool))) =
      fun q => pure (tables q.1 q.2) := by
  funext ⟨i, x⟩; simp [randomFunctionOracle]

/-- With random round functions, the adapter runs the block-cipher adversary against the Feistel
network of three independent uniform random functions. -/
private theorem eval_prfMultiIdealGame_lubyRackoffAdversary (adversary : OracleDistinguisher)
    (n : ℕ) :
    ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary adversary) n) =
      (PMF.uniformOfFintype (Fin 3 → BitString n → BitString n)).bind fun tables =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun p =>
          PMF.pure (LubyRackoff.feistel3 (tables 0) (tables 1) (tables 2) p)))
          ((pairCodec n).adapt (adversary n [])) := by
  simp only [prfMultiIdealGame, lubyRackoffAdversary, LubyRackoff.feistel3MultiKeyAdversary,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_simulate, ProbOracleComp.run_map,
    ProbOracleComp.run_query, eval_multiChannel_randomFunction,
    LubyRackoff.run_feistel3ChannelQuery, ProbOracleComp.eval_run, ProbComp.eval_pure]

/-- The channel tables `f` present `randomFunctionOracle n (f i)` on word channel `i`. -/
private theorem functionOracle_withOp_bitString {t n : ℕ} (f : Fin t → BitString n → BitString n) :
    (OracleCodec.withOp (Fin t) (OracleCodec.bitString n)).functionOracle
        (fun q => PMF.pure (f q.1 q.2)) =
      fun request => PMF.pure (randomFunctionOracle n (f request.1) request.2) := by
  funext ⟨i, query⟩
  rw [OracleCodec.functionOracle_withOp]
  exact congrFun (functionOracle_bitString n (f i)) ((), query)

/-- Against deterministic channel tables `f`, the word three-key adapter read on `n`-bit channels
has the law of the finite three-key adapter of the adversary read on pairs of halves. -/
private theorem interpret_adapt_lubyRackoffAdversary (adversary : OracleDistinguisher) (n : ℕ)
    (f : Fin 3 → BitString n → BitString n) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        fun q => PMF.pure (f q.1 q.2))
        ((OracleCodec.withOp (Fin 3) (OracleCodec.bitString n)).adapt
          (lubyRackoffAdversary adversary n [])) =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        fun q => PMF.pure (f q.1 q.2))
        (LubyRackoff.feistel3MultiKeyAdversary ((pairCodec n).adapt (adversary n []))) := by
  rw [OracleCodec.interpret_adapt, functionOracle_withOp_bitString, lubyRackoffAdversary,
    ProbOracleComp.interpret_simulate]
  congr 2 with ⟨i, x⟩ : 1
  simp [randomFunctionOracle, PMF.monad_map_eq_map]

/-- **The word reduction for three rounds is the finite one.** For every family and every table
`T` on `n`-bit strings, presented on the word channel as `randomFunctionOracle n T`, the `j`-th
hybrid reduction of the three-key adapter `lubyRackoffAdversary adversary` has the law of the
finite reduction `LubyRackoff.feistel3Reduction` of `PRF.atLevel family n` on the adversary
adapted along `pairCodec n`, run against `T`. As for
`interpret_prfMultiReduction_eq_multiKeyReduction`, both PRF games run the word reduction against
such a table: `prfIdealGame` against a uniform one, `prfRealGame` against `PRF.atLevel family n key`
for a uniform key. -/
theorem interpret_prfMultiReduction_lubyRackoffAdversary
    {family : List Bool → List Bool → List Bool}
    (j n : ℕ) (adversary : OracleDistinguisher) (T : BitString n → BitString n) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun request : Unit × List Bool => PMF.pure (randomFunctionOracle n T request.2)))
        (prfMultiReduction family 3 j (lubyRackoffAdversary adversary) n []) =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (T x))
        (LubyRackoff.feistel3Reduction (PRF.atLevel family n) j
          ((pairCodec n).adapt (adversary n []))) := by
  rw [interpret_prfMultiReduction_eq_multiKeyReduction, LubyRackoff.feistel3Reduction,
    PRF.interpret_multiKeyReduction_eq_bind, PRF.interpret_multiKeyReduction_eq_bind]
  congr 1 with keys : 1
  congr 1 with tables : 1
  exact interpret_adapt_lubyRackoffAdversary adversary n fun i x =>
    if i.val < j then tables i x else if i.val = j then T x else PRF.atLevel family n (keys i) x

/-- **Three random Feistel rounds against a random permutation**, for randomized function-oracle
adversaries ([BonehShoup2023], proof of Theorem 4.9): with independent uniform random round
functions, a `Q`-query adversary distinguishes the adapter's three-key ideal game from a uniform
permutation of `2 * n`-bit blocks with advantage at most `2 * Q.choose 2 / 2 ^ n + Q.choose 2 /
4 ^ n`. -/
theorem advantage_lubyRackoffRandomRounds_prpIdealGame_le (adversary : OracleDistinguisher)
    (n Q : ℕ) (hQ : (adversary n []).IsQueryBounded Q) :
    (Game.advantage (ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary adversary) n))
      (ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n)) : ℝ) ≤
      2 * (Q.choose 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ + (Q.choose 2 : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
  have hadaptedQ := (pairCodec n).isQueryBounded_adapt hQ
  have hperm : ProbComp.eval (prpIdealGame (fun n => 2 * n) adversary n) =
      (PMF.uniformOfFintype (Equiv.Perm (BitString n × BitString n))).bind fun σ =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun p => PMF.pure (σ p))) ((pairCodec n).adapt (adversary n [])) := by
    simp only [prpIdealGame, ProbOracleComp.run, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.eval_interpret, ProbComp.eval_pure, OracleCodec.interpret_adapt,
      pairCodec_functionOracle]
    rw [← PMF.uniformOfFintype_map_equiv (blockEquiv n).permCongr, PMF.bind_map]
    congr 1; funext π; simp only [Function.comp_apply, randomPermOracle_eq_blockOracle]
  rw [eval_prfMultiIdealGame_lubyRackoffAdversary, hperm,
    ← LubyRackoff.eval_multiKeyIdealExperiment_feistel3MultiKeyAdversary,
    ← PRP.eval_idealExperiment]
  simpa only [Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat] using
    LubyRackoff.advantage_feistel3RandomRounds_prpIdealExperiment_le hadaptedQ

private theorem birthday_term_le (a b n Q : ℕ) :
    (a : ℝ) * (Q.choose 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ +
      (b : ℝ) * (Q.choose 2 : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ 2 ≤
      (((a + b : ℕ) : ℝ≥0) * (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) := by
  have hsmall : (((2 : ℝ) ^ n)⁻¹) ^ 2 ≤ ((2 : ℝ) ^ n)⁻¹ :=
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
      (by decide)
  have hterm : (b : ℝ) * (Q.choose 2 : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ 2 ≤
      (b : ℝ) * (Q.choose 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by gcongr
  push_cast
  linarith

/-- **The Luby–Rackoff theorem** ([BonehShoup2023], Theorem 4.9; [LubyRackoff1988]): the
three-round Luby–Rackoff cipher built from a pseudorandom function is a pseudorandom permutation
against oracle-PPT distinguishers. -/
theorem PseudorandomFunction.prp_lubyRackoffCipher {family : List Bool → List Bool → List Bool}
    (hfamily : PseudorandomFunction family) :
    (lubyRackoffCipher family hfamily.polyTime hfamily.length_eq).PRP := by
  have hreal : Game.Indistinguishable
      (fun adversary n => ProbComp.eval
        ((lubyRackoffCipher family hfamily.polyTime hfamily.length_eq).prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary adversary) n))
      (IsOraclePPT encBool) := by
    intro adversary hadversary
    simpa only [eval_prpRealGame_lubyRackoffCipher hfamily.polyTime hfamily.length_eq] using
      hfamily.multiKey_constantCount 3 (lubyRackoffAdversary adversary)
        (isOraclePPT_lubyRackoffAdversary hadversary)
  refine hreal.trans (Game.Indistinguishable.of_birthday_queryBounded_real
    (base := fun n => ((2 : ℝ≥0) ^ n)⁻¹) 3 (by negligible) fun n Q adversary hQ =>
    (advantage_lubyRackoffRandomRounds_prpIdealGame_le adversary n Q hQ).trans ?_)
  simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul, Nat.reduceAdd] using birthday_term_le 2 1 n Q


/-! ### Four rounds: a strong pseudorandom permutation -/

section Cipher4

variable (family : List Bool → List Bool → List Bool)

/-- Four-round Luby–Rackoff encryption of a block under a key `k₁ ++ k₂ ++ k₃ ++ k₄`. -/
@[expose] def lubyRackoff4Encrypt (n : ℕ) (key : List Bool) : List Bool → List Bool :=
  feistelNetworkWord [family (keyBlock n 0 key), family (keyBlock n 1 key),
    family (keyBlock n 2 key), family (keyBlock n 3 key)] n

/-- Four-round Luby–Rackoff decryption of a block under a key `k₁ ++ k₂ ++ k₃ ++ k₄`. -/
@[expose] def lubyRackoff4Decrypt (n : ℕ) (key : List Bool) : List Bool → List Bool :=
  feistelNetworkWordInv [family (keyBlock n 0 key), family (keyBlock n 1 key),
    family (keyBlock n 2 key), family (keyBlock n 3 key)] n

variable {family}

private theorem forall₂_represents_four
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {key : List Bool} (hkey : key.length = 4 * n) :
    List.Forall₂ Represents
      [family (keyBlock n 0 key), family (keyBlock n 1 key), family (keyBlock n 2 key),
        family (keyBlock n 3 key)]
      [roundFunction family n 0 key, roundFunction family n 1 key, roundFunction family n 2 key,
        roundFunction family n 3 key] :=
  have hrep {i} (hi : i < 4) := represents_roundFunction hlength hkey hi
  .cons (hrep (by decide))
    (.cons (hrep (by decide)) (.cons (hrep (by decide)) (.cons (hrep (by decide)) .nil)))

private theorem lubyRackoff4Encrypt_eq
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {key block : List Bool} (hkey : key.length = 4 * n) (hblock : block.length = 2 * n) :
    lubyRackoff4Encrypt family n key block =
      joinBlock (LubyRackoff.feistel4 (roundFunction family n 0 key)
        (roundFunction family n 1 key) (roundFunction family n 2 key)
        (roundFunction family n 3 key) (splitBlock n block)) := by
  conv_lhs => rw [← joinBlock_splitBlock hblock]
  exact feistelNetworkWord_joinBlock (forall₂_represents_four hlength hkey) _

private theorem lubyRackoff4Decrypt_eq
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {key block : List Bool} (hkey : key.length = 4 * n) (hblock : block.length = 2 * n) :
    lubyRackoff4Decrypt family n key block =
      joinBlock ((LubyRackoff.feistel4 (roundFunction family n 0 key)
        (roundFunction family n 1 key) (roundFunction family n 2 key)
        (roundFunction family n 3 key)).symm (splitBlock n block)) := by
  conv_lhs => rw [← joinBlock_splitBlock hblock]
  exact feistelNetworkWordInv_joinBlock (forall₂_represents_four hlength hkey) _

variable (family) in
/-- The four-round Luby–Rackoff block cipher with `4 * n`-bit keys and `2 * n`-bit blocks, built
from a length-preserving keyed family computable in polynomial time ([LubyRackoff1988]). -/
@[expose] def lubyRackoff4Cipher
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length) :
    BlockCipher where
  keyLen n := 4 * n
  blockLen n := 2 * n
  keyLen_polyTime := by realize_ppt
  blockLen_polyTime := by realize_ppt
  encrypt := lubyRackoff4Encrypt family
  decrypt := lubyRackoff4Decrypt family
  encrypt_polyTime := by
    simp only [lubyRackoff4Encrypt, feistelNetworkWord, List.foldl_cons, List.foldl_nil]
    realize_ppt [feistelRoundWord, keyBlock]
  decrypt_polyTime := by
    simp only [lubyRackoff4Decrypt, feistelNetworkWordInv, List.foldr_cons, List.foldr_nil]
    realize_ppt [feistelInvRoundWord, keyBlock]
  length_encrypt n key block hkey hblock := by
    rw [lubyRackoff4Encrypt_eq hlength hkey hblock, length_joinBlock]
  length_decrypt n key block hkey hblock := by
    rw [lubyRackoff4Decrypt_eq hlength hkey hblock, length_joinBlock]
  decrypt_encrypt n key block hkey hblock := by
    rw [lubyRackoff4Decrypt_eq hlength hkey (by rw [lubyRackoff4Encrypt_eq hlength hkey hblock,
      length_joinBlock]), lubyRackoff4Encrypt_eq hlength hkey hblock, splitBlock_joinBlock,
      Equiv.symm_apply_apply, joinBlock_splitBlock hblock]
  encrypt_decrypt n key block hkey hblock := by
    rw [lubyRackoff4Encrypt_eq hlength hkey (by rw [lubyRackoff4Decrypt_eq hlength hkey hblock,
      length_joinBlock]), lubyRackoff4Decrypt_eq hlength hkey hblock, splitBlock_joinBlock,
      Equiv.apply_symm_apply, joinBlock_splitBlock hblock]

end Cipher4

/-! ### The reduction to four PRF keys -/

/-- Bidirectional requests on pairs of halves: channel `true` asks for the inverse. -/
private def strongPairCodec (n : ℕ) :
    OracleCodec Bool (Bool × (BitString n × BitString n)) fun _ => BitString n × BitString n :=
  OracleCodec.withOp Bool (pairCodec n)

/-- Bidirectional queries on pairs of `n`-bit halves on the word channels: a forward query `(u, v)`
travels on channel `false` and an inverse query on channel `true`, each as the block `u ++ v`. -/
def strongPermCodec (n : ℕ) :
    OracleCodec Bool (RandomPermutation.PermQuery (BitString n × BitString n))
      fun _ => BitString n × BitString n :=
  (strongPairCodec n).comap (RandomPermutation.PermQuery.equivBoolProd _)
    fun _ => Function.Embedding.refl _

/-- Answer one forward (`false`) or inverse (`true`) block query through four PRF channels, which
provide the four Feistel rounds. Malformed blocks are answered with `[]` without querying. -/
@[expose] def strongLubyRackoffQuery (n : ℕ) (request : Bool × List Bool) :
    FunctionOracleComp (Fin 4) (List Bool) :=
  match request with
  | (inverse, block) =>
    if block.length = 2 * n then
      if inverse then feistelNetworkInvQuery [0, 1, 2, 3] n block
      else feistelNetworkQuery [0, 1, 2, 3] n block
    else pure []

/-- Run a bidirectional block-cipher adversary against four PRF channels by wrapping the canonical
finite adapter `LubyRackoff.feistel4StrongMultiKeyAdversary` with `strongPermCodec` and `n`-bit
word codecs. -/
@[expose] def strongLubyRackoffAdversary (adversary : StrongPRPDistinguisher) :
    MultiKeyDistinguisher 4 :=
  fun n aux =>
    ProbOracleComp.simulate
      (fun q : Fin 4 × BitString n =>
        BitString.ofList n <$> ProbOracleComp.query (q.1, List.ofFn q.2))
      (LubyRackoff.feistel4StrongMultiKeyAdversary ((strongPermCodec n).adapt (adversary n aux)))

private theorem runWith_feistel4StrongMultiKeyAdversary_eq_pad
    (adversary : StrongPRPDistinguisher) (n : ℕ) (aux : List Bool) {State : Type}
    (oracle : Fin 4 × List Bool → StateT State PMF (List Bool)) (state : State) :
    ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate
          (fun q : Fin 4 × BitString n =>
            BitString.ofList n <$> ProbOracleComp.query (q.1, List.ofFn q.2))
          (LubyRackoff.feistel4StrongMultiKeyAdversary
            ((strongPermCodec n).adapt (adversary n aux)))) state =
      ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate (fun request : Bool × List Bool =>
          if request.2.length = 2 * n then
            if request.1 then
              feistelInvRoundQueryPad 3 n request.2 >>= feistelInvRoundQueryPad 2 n >>=
                feistelInvRoundQueryPad 1 n >>= feistelInvRoundQueryPad 0 n
            else
              feistelRoundQueryPad 0 n request.2 >>= feistelRoundQueryPad 1 n >>=
                feistelRoundQueryPad 2 n >>= feistelRoundQueryPad 3 n
          else pure []) (adversary n aux)) state := by
  simp only [LubyRackoff.feistel4StrongMultiKeyAdversary, OracleCodec.adapt,
    ProbOracleComp.runWith_simulate]
  congr 2 with ⟨inverse, block⟩ s : 2
  simp only [strongPermCodec, strongPairCodec, OracleCodec.comap, OracleCodec.withOp, pairCodec,
    OracleCodec.bitString, OracleCodec.functionOracle]
  by_cases hblock : block.length = 2 * n
  · rcases hsb : splitBlock n block with ⟨a, b⟩
    have hjoin : block = joinBlock (a, b) := by rw [← hsb, joinBlock_splitBlock hblock]
    simp only [hblock, ↓reduceIte, Option.map_some, Equiv.symm_symm, blockEquiv,
      Equiv.coe_fn_mk, BitString.ofFn_ofList hblock, hsb, RandomPermutation.PermQuery.equivBoolProd]
    conv_rhs => rw [hjoin]
    cases inverse <;>
      simp only [Bool.false_eq_true, ↓reduceIte, RandomPermutation.PermQuery.ofBoolProd,
        LubyRackoff.feistel4StrongChannelQuery, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        Prod.map, id_eq, Function.comp_def, Function.Embedding.trans_apply,
        Function.Embedding.refl_apply, Equiv.coe_fn_symm_mk, Function.Embedding.coeFn_mk,
        runWith_feistelRoundQueryPad, runWith_feistelInvRoundQueryPad, PMF.bind_bind, PMF.map,
        PMF.pure_bind, BitString.ofFn_ofList (length_joinBlock _)]
  · simp [hblock]

/-- Direct strict oracle-PPT certificate for `LubyRackoff.feistel4StrongMultiKeyAdversary`
adapted to four word PRF channels. -/
private theorem isOraclePPT_feistel4StrongMultiKeyAdversary {adversary : StrongPRPDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool fun n aux =>
      ProbOracleComp.simulate
        (fun q : Fin 4 × BitString n =>
          BitString.ofList n <$> ProbOracleComp.query (q.1, List.ofFn q.2))
        (LubyRackoff.feistel4StrongMultiKeyAdversary
          ((strongPermCodec n).adapt (adversary n aux))) := by
  have hpad : IsOraclePPT encBool fun n aux =>
      ProbOracleComp.simulate (fun request : Bool × List Bool =>
        if request.2.length = 2 * n then
          if request.1 then
            feistelInvRoundQueryPad (3 : Fin 4) n request.2 >>= feistelInvRoundQueryPad 2 n >>=
              feistelInvRoundQueryPad 1 n >>= feistelInvRoundQueryPad 0 n
          else
            feistelRoundQueryPad (0 : Fin 4) n request.2 >>= feistelRoundQueryPad 1 n >>=
              feistelRoundQueryPad 2 n >>= feistelRoundQueryPad 3 n
        else pure []) (adversary n aux) := by
    realize_oracle_ppt [feistelRoundQueryPad, feistelInvRoundQueryPad]
  exact hpad.congr fun n aux _ oracle state =>
    (runWith_feistel4StrongMultiKeyAdversary_eq_pad adversary n aux oracle state).symm

/-- The bidirectional adapter is oracle PPT for every oracle-PPT adversary. -/
theorem isOraclePPT_strongLubyRackoffAdversary {adversary : StrongPRPDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (strongLubyRackoffAdversary adversary) :=
  isOraclePPT_feistel4StrongMultiKeyAdversary hadversary

/-- The four-round bidirectional Luby–Rackoff adapter `strongLubyRackoffAdversary` multiplies the
query count by at most `4`. -/
theorem isQueryBounded_strongLubyRackoffAdversary {adversary : StrongPRPDistinguisher} {n q : ℕ}
    {aux : List Bool} (hq : (adversary n aux).IsQueryBounded q) :
    (strongLubyRackoffAdversary adversary n aux).IsQueryBounded (4 * q) :=
  ProbOracleComp.isCostBounded_simulate (fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    (LubyRackoff.isQueryBounded_feistel4StrongMultiKeyAdversary
      ((strongPermCodec n).isQueryBounded_adapt hq))

/-- Read a permutation of pairs of `n`-bit strings in both directions on `2 * n`-bit words,
answering other words with `[]`. -/
private def strongBlockOracle (n : ℕ) (σ : Equiv.Perm (BitString n × BitString n))
    (request : Bool × List Bool) : List Bool :=
  if request.2.length = 2 * n then
    joinBlock ((if request.1 then σ.symm else σ) (splitBlock n request.2))
  else []

/-- A bidirectional permutation as a deterministic table. -/
private def strongTable {X : Type} (σ : Equiv.Perm X) (request : Bool × X) : X :=
  if request.1 then σ.symm request.2 else σ request.2

/-- A bidirectional permutation of pairs of halves presents `strongBlockOracle` on the word
channels. -/
private theorem strongPairCodec_functionOracle (n : ℕ)
    (σ : Equiv.Perm (BitString n × BitString n)) :
    (strongPairCodec n).functionOracle (fun request => PMF.pure (strongTable σ request)) =
      fun request => PMF.pure (strongBlockOracle n σ request) := by
  funext ⟨inverse, block⟩
  simp only [strongPairCodec, OracleCodec.functionOracle_withOp, pairCodec_functionOracle]
  unfold blockOracle strongBlockOracle strongTable
  cases inverse <;> rfl

/-- A bidirectional permutation of pairs of halves presents `strongBlockOracle` on the word
channels of `strongPermCodec`. -/
private theorem strongPermCodec_functionOracle (n : ℕ)
    (σ : Equiv.Perm (BitString n × BitString n)) :
    (strongPermCodec n).functionOracle (fun q => PMF.pure (RandomPermutation.evalPerm σ q)) =
      fun request => PMF.pure (strongBlockOracle n σ request) := by
  rw [← strongPairCodec_functionOracle]
  funext request
  unfold strongPermCodec OracleCodec.functionOracle OracleCodec.comap
  cases h : (strongPairCodec n).decodeQuery request with
  | none => simp [h]
  | some q => obtain ⟨_ | _, p⟩ := q <;> simp [h, strongTable]

/-- The real chosen-ciphertext experiment of the four-round cipher is the real four-key
experiment of the bidirectional adapter. -/
theorem eval_strongPRPRealGame_lubyRackoff4Cipher {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : StrongPRPDistinguisher) (n : ℕ) :
    ProbComp.eval ((lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame
        adversary n) =
      ProbComp.eval (prfMultiRealGame family 4 (strongLubyRackoffAdversary adversary) n) := by
  dsimp only [BlockCipher.strongPRPRealGame, BlockCipher.strongPRPOracle, lubyRackoff4Cipher,
    prfMultiRealGame, strongLubyRackoffAdversary]
  simp only [ProbOracleComp.run_simulate, ProbOracleComp.run_map, ProbOracleComp.run_query,
    ProbComp.eval_bind, BitString.eval_sampleList]
  peel_binds key
  have hkeyLength : key.length = 4 * n := BitString.length_of_mem_support_uniformList key_mem
  have hchan : (fun q : Fin 4 × BitString n =>
      BitString.ofList n <$> pure (prfOracle family n (keyBlock n q.1 key) (List.ofFn q.2))) =
      fun q => (pure (roundFunction family n q.1 key q.2) : ProbComp (BitString n)) := by
    funext ⟨i, x⟩
    simp [prfOracle, roundFunction]
  rw [hchan, LubyRackoff.feistel4StrongMultiKeyAdversary, ProbOracleComp.run_simulate]
  simp_rw [LubyRackoff.run_feistel4StrongChannelQuery (fun i x => roundFunction family n i key x)]
  simp only [ProbOracleComp.eval_run, ProbComp.eval_pure, OracleCodec.interpret_adapt,
    strongPermCodec_functionOracle]
  congr 2 with ⟨inverse, block⟩ : 1
  unfold strongBlockOracle
  by_cases hblock : block.length = 2 * n
  · cases inverse
    · simp only [hblock, ↓reduceIte, Bool.false_eq_true,
        lubyRackoff4Encrypt_eq hlen hkeyLength hblock]
      rfl
    · simp only [hblock, ↓reduceIte, lubyRackoff4Decrypt_eq hlen hkeyLength hblock]
      rfl
  · simp only [hblock, ↓reduceIte]

/-! ### Four random rounds against a random permutation, in both directions -/

private theorem feistelStrongOracle_eq {n : ℕ} (σ : Equiv.Perm (BitString n × BitString n)) :
    LubyRackoff.feistelStrongOracle σ = fun request => PMF.pure (strongTable σ request) := by
  funext ⟨inverse, p⟩; cases inverse <;> rfl

private theorem strongRandomPermOracle_eq_strongBlockOracle (n : ℕ)
    (π : Equiv.Perm (BitString (2 * n))) (request : Bool × List Bool) :
    strongRandomPermOracle (2 * n) π request =
      strongBlockOracle n ((blockEquiv n).permCongr π) request := by
  obtain ⟨inverse, block⟩ := request
  unfold strongRandomPermOracle strongBlockOracle; dsimp only
  by_cases hblock : block.length = 2 * n
  · simp only [hblock, ↓reduceIte]
    cases inverse
    · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.permCongr_apply, blockEquiv,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, joinBlock_splitBlock hblock,
        joinBlock_splitBlock List.length_ofFn]
    · simp only [↓reduceIte]
      change _ = joinBlock ((blockEquiv n).permCongr π.symm (splitBlock n block))
      simp only [Equiv.permCongr_apply, blockEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        joinBlock_splitBlock hblock, joinBlock_splitBlock List.length_ofFn]
  · simp only [hblock, ↓reduceIte]

/-- With random round functions, the bidirectional adapter runs the adversary against the
four-round Feistel network of independent uniform random functions, in both directions. -/
private theorem eval_prfMultiIdealGame_strongLubyRackoffAdversary
    (adversary : StrongPRPDistinguisher) (n : ℕ) :
    ProbComp.eval (prfMultiIdealGame 4 (strongLubyRackoffAdversary adversary) n) =
      (PMF.uniformOfFintype (Fin 4 → BitString n → BitString n)).bind fun tables =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun request =>
          PMF.pure (strongTable (LubyRackoff.feistel4 (tables 0) (tables 1) (tables 2) (tables 3))
            request))) ((strongPairCodec n).adapt (adversary n [])) := by
  simp only [prfMultiIdealGame, strongLubyRackoffAdversary,
    LubyRackoff.feistel4StrongMultiKeyAdversary, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbOracleComp.run_simulate, ProbOracleComp.run_map, ProbOracleComp.run_query,
    eval_multiChannel_randomFunction, LubyRackoff.run_feistel4StrongChannelQuery,
    ProbOracleComp.eval_run, ProbComp.eval_pure, OracleCodec.interpret_adapt,
    strongPermCodec_functionOracle, strongPairCodec_functionOracle]

/-- Against deterministic channel tables `f`, the word four-key adapter read on `n`-bit channels
has the law of the finite four-key adapter of the adversary read along `strongPermCodec`. -/
private theorem interpret_adapt_strongLubyRackoffAdversary (adversary : StrongPRPDistinguisher)
    (n : ℕ) (f : Fin 4 → BitString n → BitString n) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        fun q => PMF.pure (f q.1 q.2))
        ((OracleCodec.withOp (Fin 4) (OracleCodec.bitString n)).adapt
          (strongLubyRackoffAdversary adversary n [])) =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        fun q => PMF.pure (f q.1 q.2))
        (LubyRackoff.feistel4StrongMultiKeyAdversary
          ((strongPermCodec n).adapt (adversary n []))) := by
  rw [OracleCodec.interpret_adapt, functionOracle_withOp_bitString, strongLubyRackoffAdversary,
    ProbOracleComp.interpret_simulate]
  congr 2 with ⟨i, x⟩ : 1
  simp [randomFunctionOracle, PMF.monad_map_eq_map]

/-- **The word reduction for four rounds is the finite one.** For every family and every table `T`
on `n`-bit strings, presented on the word channel as `randomFunctionOracle n T`, the `j`-th hybrid
reduction of the bidirectional adapter `strongLubyRackoffAdversary adversary` has the law of the
finite reduction `LubyRackoff.feistel4StrongReduction` of `PRF.atLevel family n` on the adversary
adapted along `strongPermCodec n`, run against `T`. As for
`interpret_prfMultiReduction_eq_multiKeyReduction`, both PRF games run the word reduction against
such a table: `prfIdealGame` against a uniform one, `prfRealGame` against `PRF.atLevel family n key`
for a uniform key. -/
theorem interpret_prfMultiReduction_strongLubyRackoffAdversary
    {family : List Bool → List Bool → List Bool}
    (j n : ℕ) (adversary : StrongPRPDistinguisher) (T : BitString n → BitString n) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun request : Unit × List Bool => PMF.pure (randomFunctionOracle n T request.2)))
        (prfMultiReduction family 4 j (strongLubyRackoffAdversary adversary) n []) =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (T x))
        (LubyRackoff.feistel4StrongReduction (PRF.atLevel family n) j
          ((strongPermCodec n).adapt (adversary n []))) := by
  rw [interpret_prfMultiReduction_eq_multiKeyReduction,
    LubyRackoff.feistel4StrongReduction, PRF.interpret_multiKeyReduction_eq_bind,
    PRF.interpret_multiKeyReduction_eq_bind]
  congr 1 with keys : 1
  congr 1 with tables : 1
  exact interpret_adapt_strongLubyRackoffAdversary adversary n fun i x =>
    if i.val < j then tables i x else if i.val = j then T x else PRF.atLevel family n (keys i) x

/-- **Four random Feistel rounds against a random permutation, in both directions**
([LubyRackoff1988]), for randomized bidirectional function-oracle adversaries: with independent
uniform random round functions, a `Q`-query adversary distinguishes the adapter's four-key ideal
game from a uniform permutation of `2 * n`-bit blocks with advantage at most
`2 * Q.choose 2 / 2 ^ n + 2 * Q.choose 2 / 4 ^ n`. -/
theorem advantage_lubyRackoff4RandomRounds_strongPRPIdealGame_le
    (adversary : StrongPRPDistinguisher) (n Q : ℕ) (hQ : (adversary n []).IsQueryBounded Q) :
    (Game.advantage (ProbComp.eval (prfMultiIdealGame 4 (strongLubyRackoffAdversary adversary) n))
      (ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) adversary n)) : ℝ) ≤
      2 * (Q.choose 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ +
        2 * (Q.choose 2 : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
  have hadaptedQ := (strongPairCodec n).isQueryBounded_adapt hQ
  have hperm : ProbComp.eval (strongPRPIdealGame (fun n => 2 * n) adversary n) =
      (PMF.uniformOfFintype (Equiv.Perm (BitString n × BitString n))).bind fun σ =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun request => PMF.pure (strongTable σ request)))
          ((strongPairCodec n).adapt (adversary n [])) := by
    simp only [strongPRPIdealGame, ProbOracleComp.run,
      ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.eval_interpret, ProbComp.eval_pure, OracleCodec.interpret_adapt,
      strongPairCodec_functionOracle]
    rw [← PMF.uniformOfFintype_map_equiv (blockEquiv n).permCongr, PMF.bind_map]
    congr 1; funext π; simp only [Function.comp_apply, strongRandomPermOracle_eq_strongBlockOracle]
  rw [eval_prfMultiIdealGame_strongLubyRackoffAdversary, hperm,
    ProbOracleComp.table_bind_interpret_eq_coinLaw_bind
      (PMF.uniformOfFintype (Fin 4 → BitString n → BitString n))
      (fun tables request =>
        strongTable (LubyRackoff.feistel4 (tables 0) (tables 1) (tables 2) (tables 3)) request)
      ((strongPairCodec n).adapt (adversary n [])),
    ProbOracleComp.table_bind_interpret_eq_coinLaw_bind
      (PMF.uniformOfFintype (Equiv.Perm (BitString n × BitString n)))
      (fun σ request => strongTable σ request) ((strongPairCodec n).adapt (adversary n []))]
  peel_binds ω
  have h := LubyRackoff.advantage_feistel4StrongRandomRoundsGame_idealStrongGame_le
    (ProbOracleComp.isQueryBounded_fixCoins hadaptedQ ω)
  rw [PMF.bind_uniformOfFintype_fin_four (fun f₁ f₂ f₃ f₄ => OracleComp.interpret
    (fun request => PMF.pure (strongTable (LubyRackoff.feistel4 f₁ f₂ f₃ f₄) request))
    (ProbOracleComp.fixCoins ((strongPairCodec n).adapt (adversary n [])) ω))]
  simpa only [LubyRackoff.feistel4StrongRandomRoundsGame, LubyRackoff.idealStrongGame,
    feistelStrongOracle_eq, Probability.PMF.monad_bind_eq_bind, Fintype.card_pi,
    Fintype.card_fin, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Nat.cast_pow,
    Nat.cast_ofNat] using h

/-- Four-round Luby–Rackoff strong PRP theorem ([LubyRackoff1988]; [KatzLindell2020], Section 8.6,
locator not verified; strongly secure block ciphers as in [BonehShoup2023], Section 4.1.3 and
Exercise 4.9; source audit and registration tracked in #6060): the four-round Luby–Rackoff cipher
built from a pseudorandom function is a strong pseudorandom permutation against oracle-PPT
distinguishers. -/
theorem PseudorandomFunction.strongPRP_lubyRackoff4Cipher
    {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family) :
    (lubyRackoff4Cipher family hfamily.polyTime hfamily.length_eq).StrongPRP := by
  have hreal : Game.Indistinguishable
      (fun adversary n => ProbComp.eval
        ((lubyRackoff4Cipher family hfamily.polyTime hfamily.length_eq).strongPRPRealGame
          adversary n))
      (fun adversary n =>
        ProbComp.eval (prfMultiIdealGame 4 (strongLubyRackoffAdversary adversary) n))
      (IsOraclePPT encBool) := by
    intro adversary hadversary
    simpa only [eval_strongPRPRealGame_lubyRackoff4Cipher hfamily.polyTime hfamily.length_eq] using
      hfamily.multiKey_constantCount 4 (strongLubyRackoffAdversary adversary)
        (isOraclePPT_strongLubyRackoffAdversary hadversary)
  refine hreal.trans (Game.Indistinguishable.of_birthday_queryBounded_real
    (base := fun n => ((2 : ℝ≥0) ^ n)⁻¹) 4 (by negligible) fun n Q adversary hQ =>
    (advantage_lubyRackoff4RandomRounds_strongPRPIdealGame_le adversary n Q hQ).trans ?_)
  simpa only [Nat.cast_ofNat, Nat.reduceAdd] using birthday_term_le 2 2 n Q

/-- The four-round Luby–Rackoff cipher is in particular a pseudorandom permutation. -/
theorem PseudorandomFunction.prp_lubyRackoff4Cipher
    {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family) :
    (lubyRackoff4Cipher family hfamily.polyTime hfamily.length_eq).PRP :=
  hfamily.strongPRP_lubyRackoff4Cipher.prp

end Cslib.Crypto
