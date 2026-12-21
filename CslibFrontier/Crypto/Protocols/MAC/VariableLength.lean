/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Crypto.Negligible.Dyadic
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Variable-length MACs from fixed-length MACs

This file extends a fixed-length MAC to messages of varying length with the blockwise
construction of [KatzLindell2020], Construction 4.7 (locator not verified). Write `L = M.msgLen n`
and `w = L / 4`. A message with `0 < |m| < 2 ^ w` is cut into `w`-bit blocks (the last one padded
with zeros). The signer samples a uniform `w`-bit identifier `r` and applies `M` to one `L`-bit
input per block, made of `r`, the message length, the block index and the block itself.

## Main definitions

* `BlockwiseMAC.blockInputs`: the fixed-length inputs that a block encoder assigns to a message.
* `BlockwiseMAC.fullEncoder`: the encoder of the construction; `noIdentifierEncoder`,
  `noLengthEncoder` and `noIndexEncoder` are insecure variants that each omit one field.
* `BlockwiseMAC.IsPolyTimeEncoder`: polynomial-time predicate for block encoders.
* `BlockwiseMACForger`: uniform function-oracle blockwise MAC forger
  (`FunctionOracleAdv Unit (List Bool × Tag)`).
* `MACScheme.blockwiseSign`, `MACScheme.blockwiseVerify`: the variable-length scheme.
* `MACScheme.blockwiseGame`: its fresh-message EUF-CMA experiment, and
  `MACScheme.blockwiseRepeatGame`: the event that two signing queries share an identifier.
* `MACScheme.blockwiseReduction`: the fixed-length adversary built from a blockwise adversary.
* `MACScheme.blockwiseBoundedReduction`: the uniform strict oracle-PPT fixed-length forger built
  from a `BlockwiseMACForger` by truncating fixed-length oracle replies to a polynomial bound.
* `MACScheme.BlockwiseEUFCMA`: uniform asymptotic EUF-CMA security against strict oracle-PPT
  `BlockwiseMACForger`s.

## Main results

* `MACScheme.isPPTOn_blockwiseSign`, `MACScheme.computableInPolyTime_blockwiseVerify`,
  `MACScheme.isPPTOn_blockwiseSigningOracle`, `MACScheme.isPPT_blockwiseGame`: strict PPT and
  plain polynomial-time certificates for the honest algorithms, signing oracle, and experiment.
* `MACScheme.isOraclePPT_blockwiseBoundedReduction`: `blockwiseBoundedReduction` is uniformly
  strict oracle PPT.
* `MACScheme.blockwiseGame_le_add_repeat`: the blockwise advantage is at most the advantage of
  `blockwiseReduction` against `M` plus the probability of a repeated identifier.
* `MACScheme.blockwiseRepeatGame_le`: with at most `Q` signing queries, a repeated identifier has
  probability at most `(∑ i ∈ range Q, i) / 2 ^ w`.
* `MACScheme.blockwiseGame_le`: the combined concrete bound ([KatzLindell2020], Theorem 4.8,
  locator not verified).
* `MACScheme.EUFCMA.blockwiseEUFCMA`: uniform asymptotic security (`M.EUFCMA →
  M.BlockwiseEUFCMA fullEncoder` when `PolynomiallyLowerBounded M.msgLen`).
* `MACScheme.blockwiseGame_noIndex`, `MACScheme.blockwiseGame_noLength`,
  `MACScheme.blockwiseGame_noIdentifier`, and `MACScheme.not_blockwiseEUFCMA_noIndexEncoder`,
  `MACScheme.not_blockwiseEUFCMA_noLengthEncoder`,
  `MACScheme.not_blockwiseEUFCMA_noIdentifierEncoder`: concrete and uniform oracle-PPT
  separations. Each insecure variant admits an explicit strict oracle-PPT forger with at most two
  signing queries that wins with probability one when `w ≥ 3`.

## Implementation notes

The encoder is a parameter, so the construction and its three variants share one definition.
Messages outside the domain have no block inputs and never verify. The repeated-identifier bound
adds up, query by query, the chance that a new identifier equals an earlier one, which gives
`Q (Q - 1) / 2 ^ (w + 1)`. To obtain a uniform strict oracle-PPT reduction without changing the
concrete experiment `blockwiseReduction`, `blockwiseBoundedSimulator` truncates each fixed-length
oracle reply to `tagBound n` bits; when `tagBound` covers all honest tags of `M.sign`, this agrees
identically with `blockwiseSimulator`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 6.1,
  Attack Game 6.1 and Definition 6.2, pp. 218–219; Section 6.14, Exercise 6.7, p. 248
  (fresh-message MAC EUF-CMA without verification queries).
* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Construction
  4.7 and Theorem 4.8 (locator not verified).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace BlockwiseMAC

/-- The width `L / 4` of each field of an `L`-bit block input. -/
@[expose] def fieldWidth (L : ℕ) : ℕ := L / 4

/-- The number of `w`-bit blocks, rounded up, in a `len`-bit message. -/
@[expose] def blockCount (w len : ℕ) : ℕ := (len + w - 1) / w

/-- Block `i` (counting from `0`) of `m`, padded with zeros to exactly `w` bits. -/
@[expose] def messageBlock (w : ℕ) (m : List Bool) (i : ℕ) : List Bool :=
  (m.drop (i * w) ++ List.replicate w false).take w

/-- A block encoder takes a field width, an input length, an identifier, a message length, a
block index and a block, and returns an input for the fixed-length MAC. -/
abbrev Encoder : Type := ℕ → ℕ → List Bool → ℕ → ℕ → List Bool → List Bool

/-- The encoder of the construction: identifier, length, index, block, then zero padding. -/
@[expose] def fullEncoder (w L : ℕ) (r : List Bool) (len idx : ℕ) (block : List Bool) : List Bool :=
  r ++ BitString.lowBits w len ++ BitString.lowBits w idx ++ block ++
    List.replicate (L - 4 * w) false

/-- Insecure variant that omits the identifier. -/
@[expose] def noIdentifierEncoder (w L : ℕ) (_r : List Bool) (len idx : ℕ) (block : List Bool) :
    List Bool :=
  BitString.lowBits w len ++ BitString.lowBits w idx ++ block ++ List.replicate (L - 3 * w) false

/-- Insecure variant that omits the message length. -/
@[expose] def noLengthEncoder (w L : ℕ) (r : List Bool) (_len idx : ℕ) (block : List Bool) :
    List Bool :=
  r ++ BitString.lowBits w idx ++ block ++ List.replicate (L - 3 * w) false

/-- Insecure variant that omits the block index. -/
@[expose] def noIndexEncoder (w L : ℕ) (r : List Bool) (len _idx : ℕ) (block : List Bool) :
    List Bool :=
  r ++ BitString.lowBits w len ++ block ++ List.replicate (L - 3 * w) false

/-- The fixed-length inputs that encoder `E` assigns to `m` under identifier `r`, one per block,
with indices starting at `1`. The list is empty unless `0 < |m| < 2 ^ w`. -/
@[expose] def blockInputs (E : Encoder) (L : ℕ) (r m : List Bool) : List (List Bool) :=
  if 0 < m.length ∧ m.length < 2 ^ fieldWidth L then
    (List.range (blockCount (fieldWidth L) m.length)).map fun i =>
      E (fieldWidth L) L r m.length (i + 1) (messageBlock (fieldWidth L) m i)
  else []

/-- A blockwise tag: the identifier together with one fixed-length tag per block. -/
abbrev Tag : Type := List Bool × List (List Bool)

/-- The fixed-length inputs covered by a log of blockwise signing queries (newest first), listed
in the order in which the fixed-length signing oracle logs them. -/
@[expose] def authenticatedInputs (E : Encoder) (L : ℕ) (log : List (List Bool × Tag)) :
    List (List Bool) :=
  log.flatMap fun (m, (r, _)) => (blockInputs E L r m).reverse

/-- The first block input of `msg`, paired with its tag, that the logged queries do not cover,
or `([], [])` if every block input is covered. -/
@[expose] def freshBlockPair (E : Encoder) (L : ℕ) (log : List (List Bool × Tag)) (msg : List Bool)
    (tag : Tag) : List Bool × List Bool :=
  (((blockInputs E L tag.1 msg).zip tag.2).find? fun p =>
    !(authenticatedInputs E L log).contains p.1).getD ([], [])

theorem four_mul_fieldWidth_le (L : ℕ) : 4 * fieldWidth L ≤ L := Nat.mul_div_le L 4

@[simp] theorem length_messageBlock (w : ℕ) (m : List Bool) (i : ℕ) :
    (messageBlock w m i).length = w := by
  simp only [messageBlock, List.length_take, List.length_append, List.length_replicate,
    Nat.min_eq_left (Nat.le_add_left _ _)]

/-- Two messages of the same length with the same blocks are equal. -/
theorem eq_of_messageBlock_eq {w : ℕ} {m m' : List Bool} (hw : 0 < w)
    (hlen : m.length = m'.length)
    (hblock : ∀ i < blockCount w m.length, messageBlock w m i = messageBlock w m' i) :
    m = m' := by
  refine List.ext_getElem? fun j => ?_
  obtain ⟨i, k, hk, rfl⟩ : ∃ i k, k < w ∧ j = i * w + k :=
    ⟨j / w, j % w, Nat.mod_lt j hw, (Nat.div_add_mod' j w).symm⟩
  by_cases hj : i * w + k < m.length
  · have h := congrArg (·[k]?) (hblock i (Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
      ((Nat.le_div_iff_mul_le hw).2 (Nat.succ_mul i w ▸ by omega))))
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hlen ▸ hj)]
    exact congrArg some (by simpa [messageBlock, List.getElem?_take_of_lt hk,
      List.getElem?_append_left, List.getElem?_drop, show k < m.length - i * w by omega,
      show k < m'.length - i * w by omega] using h)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem fieldWidth_pos {L len : ℕ} (h1 : 0 < len) (h2 : len < 2 ^ fieldWidth L) :
    0 < fieldWidth L :=
  Nat.pos_of_ne_zero fun h0 => by rw [h0, pow_zero] at h2; omega

private theorem blockCount_le {w len : ℕ} (hw : 0 < w) (hlen : 0 < len) :
    blockCount w len ≤ len :=
  Nat.div_le_of_le_mul <| by
    have := Nat.le_mul_of_pos_right (w - 1) hlen
    cases w <;> simp_all [Nat.succ_mul]; omega

private theorem length_of_mem_blockInputs {E : Encoder} {L : ℕ} {r m x : List Bool}
    (hE : ∀ len idx b, b.length = fieldWidth L → (E (fieldWidth L) L r len idx b).length = L)
    (hx : x ∈ blockInputs E L r m) : x.length = L := by
  obtain ⟨-, _, -, rfl⟩ := by simpa [blockInputs] using hx
  exact hE _ _ _ (length_messageBlock _ _ _)

private theorem length_of_mem_blockInputs_full {L : ℕ} {r m x : List Bool}
    (hr : r.length = fieldWidth L) (hx : x ∈ blockInputs fullEncoder L r m) : x.length = L :=
  length_of_mem_blockInputs (fun _ _ _ hb => by simp [fullEncoder, fieldWidth, hr, hb]; omega) hx

private theorem blockInputs_replicate_append {E : Encoder} {L : ℕ} (hw : 3 ≤ fieldWidth L)
    (r : List Bool) (a b : Bool) :
    blockInputs E L r (List.replicate (fieldWidth L) a ++ List.replicate (fieldWidth L) b) =
      [E (fieldWidth L) L r (2 * fieldWidth L) 1 (List.replicate (fieldWidth L) a),
        E (fieldWidth L) L r (2 * fieldWidth L) 2 (List.replicate (fieldWidth L) b)] := by
  have hlen : (List.replicate (fieldWidth L) a ++ List.replicate (fieldWidth L) b).length =
      2 * fieldWidth L := by simp; omega
  rw [blockInputs, hlen, ite_eq_left ⟨by omega, Nat.two_mul_lt_two_pow hw⟩,
    show blockCount (fieldWidth L) (2 * fieldWidth L) = 2 from
      Nat.div_eq_of_lt_le (by omega) (by omega)]
  simp [List.range_succ, messageBlock, List.append_assoc, List.take_left', List.drop_left']

private theorem replicate_append_ne {w : ℕ} {a b c d : Bool} (hw : 0 < w) (h : a ≠ c ∨ b ≠ d) :
    List.replicate w a ++ List.replicate w b ≠ List.replicate w c ++ List.replicate w d := by
  intro heq
  obtain ⟨h1, h2⟩ := List.append_inj heq (by simp)
  simp_all [hw.ne']

/-- The number of block inputs of a message `m` is at most `m.length`. -/
theorem length_blockInputs_le (E : Encoder) (L : ℕ) (r m : List Bool) :
    (blockInputs E L r m).length ≤ m.length :=
  if hm : 0 < m.length ∧ m.length < 2 ^ fieldWidth L then by
    simpa [blockInputs, hm] using blockCount_le (fieldWidth_pos hm.1 hm.2) hm.1
  else by simp [blockInputs, hm]

/-! ### Encodings and polynomial-time certificates -/

/-- Binary encoding of a blockwise tag `(r, tags)`. -/
abbrev encTag : Tag ↪ List Bool :=
  encProd encBits (encList encBits)

/-- Total polynomial-time decoder for `encTag`. -/
@[expose] def tagDecoder : Decoder encTag :=
  Decoder.pair Decoder.bits (Decoder.list Decoder.bits)

/-- Binary encoding of a candidate message/tag forgery `(msg, tag)`. -/
abbrev encForgerOutput : List Bool × Tag ↪ List Bool :=
  encProd encBits encTag

/-- Binary encoding of a blockwise signing log `List (List Bool × Tag)`. -/
abbrev encLog : List (List Bool × Tag) ↪ List Bool :=
  encList encForgerOutput

/-- Binary encoding of the inputs `(n, sk, m)` to `MACScheme.blockwiseSign`. -/
abbrev encSignInput : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- Binary encoding of the inputs `(n, sk, m, tag)` to `MACScheme.blockwiseVerify`. -/
abbrev encVerifyInput : ℕ × List Bool × List Bool × Tag ↪ List Bool :=
  encProd encUnary (encProd encBits encForgerOutput)

/-- Binary encoding of the six arguments `(w, L, r, len, idx, block)` to a block `Encoder`. -/
abbrev encEncoderInput : ℕ × ℕ × List Bool × ℕ × ℕ × List Bool ↪ List Bool :=
  encProd encUnary
    (encProd encUnary
      (encProd encBits (encProd encUnary (encProd encUnary encBits))))

/-- Binary encoding of the arguments `(L, log, msg, tag)` to `freshBlockPair`. -/
abbrev encFreshBlockInput :
    ℕ × List (List Bool × Tag) × List Bool × Tag ↪ List Bool :=
  encProd encUnary (encProd encLog encForgerOutput)

/-- `tagDecoder.decode` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_tagDecoder_decode :
    ComputableInPolyTime tagDecoder.decode encBits encTag :=
  tagDecoder.computableInPolyTime

/-- Composition rule for `tagDecoder.decode`. -/
@[fun_prop]
theorem computableInPolyTime_tagDecoder_decode_comp {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => tagDecoder.decode (w a)) encIn encTag :=
  tagDecoder.computableInPolyTime.comp hw

/-- `fieldWidth` is computable in polynomial time in unary. -/
@[fun_prop]
theorem computableInPolyTime_fieldWidth :
    ComputableInPolyTime fieldWidth encUnary encUnary := by
  realize_ppt [fieldWidth]

/-- Composition rule for `fieldWidth`. -/
@[fun_prop]
theorem computableInPolyTime_fieldWidth_comp {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → ℕ} (hL : ComputableInPolyTime L encIn encUnary) :
    ComputableInPolyTime (fun a => fieldWidth (L a)) encIn encUnary :=
  computableInPolyTime_fieldWidth.comp hL

/-- `blockCount` is computable in polynomial time in unary. -/
@[fun_prop]
theorem computableInPolyTime_blockCount :
    ComputableInPolyTime (fun p : ℕ × ℕ => blockCount p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  realize_ppt [blockCount]

/-- Composition rule for `blockCount`. -/
@[fun_prop]
theorem computableInPolyTime_blockCount_comp {γ : Type} {encIn : γ ↪ List Bool}
    {w len : γ → ℕ} (hw : ComputableInPolyTime w encIn encUnary)
    (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun a => blockCount (w a) (len a)) encIn encUnary :=
  computableInPolyTime_blockCount.comp (hw.prod hlen)

/-- `messageBlock` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_messageBlock :
    ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => messageBlock p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encUnary)) encBits := by
  realize_ppt [messageBlock]

/-- Composition rule for `messageBlock`. -/
@[fun_prop]
theorem computableInPolyTime_messageBlock_comp {γ : Type} {encIn : γ ↪ List Bool}
    {w i : γ → ℕ} {m : γ → List Bool}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hm : ComputableInPolyTime m encIn encBits)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun a => messageBlock (w a) (m a) (i a)) encIn encBits :=
  computableInPolyTime_messageBlock.comp (hw.prod (hm.prod hi))

/-- A block `Encoder` is polynomial-time when it is computable in polynomial time with unary
widths/lengths/indices and bit-string identifier/block inputs. -/
@[expose] def IsPolyTimeEncoder (E : Encoder) : Prop :=
  ComputableInPolyTime
    (fun p : ℕ × ℕ × List Bool × ℕ × ℕ × List Bool =>
      E p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    encEncoderInput encBits

/-- Composition rule for a polynomial-time block `Encoder`. -/
theorem IsPolyTimeEncoder.comp {E : Encoder} (hE : IsPolyTimeEncoder E)
    {γ : Type} {encIn : γ ↪ List Bool}
    {w L len idx : γ → ℕ} {r block : γ → List Bool}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hL : ComputableInPolyTime L encIn encUnary)
    (hr : ComputableInPolyTime r encIn encBits)
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hblock : ComputableInPolyTime block encIn encBits) :
    ComputableInPolyTime (fun a => E (w a) (L a) (r a) (len a) (idx a) (block a))
      encIn encBits :=
  ComputableInPolyTime.comp hE (hw.prod (hL.prod (hr.prod (hlen.prod (hidx.prod hblock)))))

/-- `fullEncoder` is polynomial-time. -/
theorem isPolyTimeEncoder_fullEncoder : IsPolyTimeEncoder fullEncoder := by
  realize_ppt [IsPolyTimeEncoder, fullEncoder]

/-- `noIdentifierEncoder` is polynomial-time. -/
theorem isPolyTimeEncoder_noIdentifierEncoder : IsPolyTimeEncoder noIdentifierEncoder := by
  realize_ppt [IsPolyTimeEncoder, noIdentifierEncoder]

/-- `noLengthEncoder` is polynomial-time. -/
theorem isPolyTimeEncoder_noLengthEncoder : IsPolyTimeEncoder noLengthEncoder := by
  realize_ppt [IsPolyTimeEncoder, noLengthEncoder]

/-- `noIndexEncoder` is polynomial-time. -/
theorem isPolyTimeEncoder_noIndexEncoder : IsPolyTimeEncoder noIndexEncoder := by
  realize_ppt [IsPolyTimeEncoder, noIndexEncoder]

/-- `blockInputs E` is computable in polynomial time whenever `E` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_blockInputs {E : Encoder} (hE : IsPolyTimeEncoder E) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => blockInputs E p.1 p.2.1 p.2.2)
      encSignInput (encList encBits) := by
  unfold IsPolyTimeEncoder at hE
  realize_ppt [blockInputs]

/-- Composition rule for `blockInputs E`. -/
@[fun_prop]
theorem computableInPolyTime_blockInputs_comp {E : Encoder} (hE : IsPolyTimeEncoder E)
    {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → ℕ} {r m : γ → List Bool}
    (hL : ComputableInPolyTime L encIn encUnary)
    (hr : ComputableInPolyTime r encIn encBits)
    (hm : ComputableInPolyTime m encIn encBits) :
    ComputableInPolyTime (fun a => blockInputs E (L a) (r a) (m a))
      encIn (encList encBits) := by
  realize_ppt

/-- `authenticatedInputs E` is computable in polynomial time whenever `E` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_authenticatedInputs {E : Encoder} (hE : IsPolyTimeEncoder E) :
    ComputableInPolyTime
      (fun p : ℕ × List (List Bool × Tag) => authenticatedInputs E p.1 p.2)
      (encProd encUnary encLog) (encList encBits) := by
  realize_ppt [authenticatedInputs]

/-- Composition rule for `authenticatedInputs E`. -/
@[fun_prop]
theorem computableInPolyTime_authenticatedInputs_comp {E : Encoder} (hE : IsPolyTimeEncoder E)
    {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → ℕ} {log : γ → List (List Bool × Tag)}
    (hL : ComputableInPolyTime L encIn encUnary)
    (hlog : ComputableInPolyTime log encIn encLog) :
    ComputableInPolyTime (fun a => authenticatedInputs E (L a) (log a))
      encIn (encList encBits) := by
  realize_ppt

/-- `freshBlockPair E` is computable in polynomial time whenever `E` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_freshBlockPair {E : Encoder} (hE : IsPolyTimeEncoder E) :
    ComputableInPolyTime
      (fun p : ℕ × List (List Bool × Tag) × List Bool × Tag =>
        freshBlockPair E p.1 p.2.1 p.2.2.1 p.2.2.2)
      encFreshBlockInput (encProd encBits encBits) := by
  realize_ppt [freshBlockPair]

/-- Composition rule for `freshBlockPair E`. -/
@[fun_prop]
theorem computableInPolyTime_freshBlockPair_comp {E : Encoder} (hE : IsPolyTimeEncoder E)
    {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → ℕ} {log : γ → List (List Bool × Tag)}
    {msg : γ → List Bool} {tag : γ → Tag}
    (hL : ComputableInPolyTime L encIn encUnary)
    (hlog : ComputableInPolyTime log encIn encLog)
    (hmsg : ComputableInPolyTime msg encIn encBits)
    (htag : ComputableInPolyTime tag encIn encTag) :
    ComputableInPolyTime (fun a => freshBlockPair E (L a) (log a) (msg a) (tag a))
      encIn (encProd encBits encBits) := by
  realize_ppt

end BlockwiseMAC

/-- An adaptive adversary against a variable-length MAC: on security parameter `n` it queries a
blockwise signing oracle and outputs a candidate message/tag pair. -/
abbrev BlockwiseMACAdversary : Type :=
  ℕ → ProbOracleComp (fun _ : List Bool => BlockwiseMAC.Tag) (List Bool × BlockwiseMAC.Tag)

/-- A uniform adaptive function-oracle forger against a variable-length MAC: on security parameter
`n` and auxiliary word `aux`, it queries the single-channel function oracle on messages
`m : List Bool` (receiving encoded blockwise tags `BlockwiseMAC.encTag tag : List Bool`) and outputs
a candidate forgery `(msg, tag)`. -/
abbrev BlockwiseMACForger : Type :=
  ℕ → List Bool → FunctionOracleComp Unit (List Bool × BlockwiseMAC.Tag)

/-- Embed a uniform function-oracle forger as a `BlockwiseMACAdversary` by running it on empty
auxiliary input `[]` and encoding each returned `BlockwiseMAC.Tag` with `BlockwiseMAC.encTag`. -/
@[expose] def BlockwiseMACForger.toAdversary (F : BlockwiseMACForger) : BlockwiseMACAdversary :=
  fun n =>
    ProbOracleComp.simulate
      (fun request : Unit × List Bool => do
        let tag ← ProbOracleComp.query (spec := fun _ : List Bool => BlockwiseMAC.Tag) request.2
        return BlockwiseMAC.encTag tag)
      (F n [])

/-- Embedding a `BlockwiseMACForger` as a `BlockwiseMACAdversary` preserves query budgets. -/
theorem BlockwiseMACForger.isQueryBounded_toAdversary (F : BlockwiseMACForger) (n Q : ℕ)
    (hQ : ProbOracleComp.IsQueryBounded (F n []) Q) :
    ProbOracleComp.IsQueryBounded (F.toAdversary n) Q := by
  unfold BlockwiseMACForger.toAdversary
  exact .simulate (fun r => (ProbOracleComp.IsQueryBounded.query
    (spec := fun _ : List Bool => BlockwiseMAC.Tag) r.2).bind fun _ => .pure _ 0) hQ

/-- Convert a `BlockwiseMACAdversary` into a `BlockwiseMACForger` by answering each signing query
`m` with `BlockwiseMAC.tagDecoder.decode` of the first `replyBound n m.length` bits of the external
function-oracle reply. -/
@[expose] def BlockwiseMACAdversary.toForger (replyBound : ℕ → ℕ → ℕ) (A : BlockwiseMACAdversary) :
    BlockwiseMACForger :=
  fun n _ =>
    ProbOracleComp.simulate
      (fun m : List Bool => do
        let raw ← (ProbOracleComp.query ((), m) : FunctionOracleComp Unit (List Bool))
        return BlockwiseMAC.tagDecoder.decode (raw.take (replyBound n m.length)))
      (A n)

namespace MACScheme

open BlockwiseMAC

variable (M : MACScheme) (E : Encoder)

/-- Blockwise signing: sample a `w`-bit identifier `r`, then tag every block input with `M`. -/
@[expose] noncomputable def blockwiseSign (n : ℕ) (sk m : List Bool) : ProbComp Tag := do
  let r ← BitString.sampleList (fieldWidth (M.msgLen n))
  let tags ← (blockInputs E (M.msgLen n) r m).mapM (M.sign sk)
  return (r, tags)

/-- Blockwise verification: the message is in the domain, the identifier has `w` bits, there is
one tag per block, and `M` accepts every block input with its tag. -/
@[expose] def blockwiseVerify (n : ℕ) (sk m : List Bool) (tag : Tag) : Bool :=
  decide (0 < m.length ∧ m.length < 2 ^ fieldWidth (M.msgLen n)) &&
    tag.1.length == fieldWidth (M.msgLen n) &&
    tag.2.length == (blockInputs E (M.msgLen n) tag.1 m).length &&
    ((blockInputs E (M.msgLen n) tag.1 m).zip tag.2).all fun p => M.verify sk p.1 p.2

/-- The blockwise signing oracle; its state logs each query with the returned tag, newest
first. -/
@[expose] noncomputable def blockwiseSigningOracle (n : ℕ) (sk m : List Bool) :
    StateT (List (List Bool × Tag)) ProbComp Tag :=
  fun log => do
    let tag ← M.blockwiseSign E n sk m
    return (tag, (m, tag) :: log)

/-- The fresh-message EUF-CMA experiment for the blockwise scheme: the adversary wins when it
outputs a message it never queried together with a tag that `blockwiseVerify` accepts. -/
@[expose] noncomputable def blockwiseGame (A : BlockwiseMACAdversary) (n : ℕ) : ProbComp Bool := do
  let sk ← M.keyGen n
  let ((msg, tag), log) ← ((A n).runState (M.blockwiseSigningOracle E n sk)).run []
  return !(log.map Prod.fst).contains msg && M.blockwiseVerify E n sk msg tag

/-- The same experiment, reporting instead whether two signing queries received the same
identifier. -/
@[expose] noncomputable def blockwiseRepeatGame (A : BlockwiseMACAdversary) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let (_, log) ← ((A n).runState (M.blockwiseSigningOracle E n sk)).run []
  return !decide (log.map fun (_, (r, _)) => r).Nodup

/-- Answers a blockwise signing query with fixed-length signing queries, one per block input,
and logs the query. -/
@[expose] noncomputable def blockwiseSimulator (n : ℕ) (m : List Bool) :
    StateT (List (List Bool × Tag)) (FunctionOracleComp Unit) Tag :=
  fun log => do
    let r ← ProbOracleComp.sample (BitString.sampleList (fieldWidth (M.msgLen n)))
    let tags ← (blockInputs E (M.msgLen n) r m).mapM fun x =>
      (ProbOracleComp.query ((), x) : FunctionOracleComp Unit (List Bool))
    return ((r, tags), (m, (r, tags)) :: log)

/-- The fixed-length adversary of the reduction: run the blockwise adversary against
`blockwiseSimulator`, then output the first block input of its message that no simulated query
covered, with the matching block tag. -/
@[expose] noncomputable def blockwiseReduction (A : BlockwiseMACAdversary) : Forger := fun n _ => do
  let ((msg, tag), log) ← (ProbOracleComp.simulateState (M.blockwiseSimulator E n) (A n)).run []
  return freshBlockPair E (M.msgLen n) log msg tag

/-- Output distribution of the blockwise adversary together with the final log. -/
@[expose] noncomputable def blockwiseRun (A : BlockwiseMACAdversary) (n : ℕ) (sk : List Bool) :
    PMF ((List Bool × Tag) × List (List Bool × Tag)) :=
  ProbOracleComp.runWith (fun q s => ProbComp.eval (M.blockwiseSigningOracle E n sk q s)) (A n) []

/-- Success predicate of the fixed-length experiment. -/
private def reductionWins (n : ℕ) (sk : List Bool) (pair : List Bool × List Bool)
    (queried : List (List Bool)) : Bool :=
  (pair.1.length == M.msgLen n) && !queried.contains pair.1 && M.verify sk pair.1 pair.2

/-- Evaluates `blockwiseGame` in terms of `M.keyGen` and `M.blockwiseRun`. -/
theorem eval_blockwiseGame (A : BlockwiseMACAdversary) (n : ℕ) :
    ProbComp.eval (M.blockwiseGame E A n) = (ProbComp.eval (M.keyGen n)).bind fun sk =>
      (M.blockwiseRun E A n sk).bind fun ((msg, tag), log) => PMF.pure
        (!(log.map Prod.fst).contains msg && M.blockwiseVerify E n sk msg tag) := by
  simp only [blockwiseGame, blockwiseRun, ProbOracleComp.eval_runState, runWith_norm, pmf_norm]

/-- Evaluates `blockwiseRepeatGame` in terms of `M.keyGen` and `M.blockwiseRun`. -/
theorem eval_blockwiseRepeatGame (A : BlockwiseMACAdversary) (n : ℕ) :
    ProbComp.eval (M.blockwiseRepeatGame E A n) = (ProbComp.eval (M.keyGen n)).bind fun sk =>
      (M.blockwiseRun E A n sk).bind fun (_, log) =>
        PMF.pure (!decide (log.map fun (_, (r, _)) => r).Nodup) := by
  simp only [blockwiseRepeatGame, blockwiseRun, ProbOracleComp.eval_runState, runWith_norm,
    pmf_norm]

/-- Evaluates `blockwiseSigningOracle` as uniform sampling of `r` followed by blockwise signing. -/
theorem eval_blockwiseSigningOracle (n : ℕ) (sk m : List Bool)
    (log : List (List Bool × Tag)) :
    ProbComp.eval (M.blockwiseSigningOracle E n sk m log) =
      (BitString.uniformList (fieldWidth (M.msgLen n))).bind fun r =>
        (ProbComp.eval ((blockInputs E (M.msgLen n) r m).mapM (M.sign sk))).bind fun tags =>
          PMF.pure ((r, tags), (m, (r, tags)) :: log) := by
  simp only [blockwiseSigningOracle, blockwiseSign, BitString.eval_sampleList, pmf_norm]

private theorem forall₂_of_mem_support_mapM {n : ℕ} {sk : List Bool}
    (hsk : sk ∈ (ProbComp.eval (M.keyGen n)).support) (xs : List (List Bool))
    (hxs : ∀ x ∈ xs, x.length = M.msgLen n) {tags : List (List Bool)}
    (htags : tags ∈ (ProbComp.eval (xs.mapM (M.sign sk))).support) :
    List.Forall₂ (fun x t => M.verify sk x t = true) xs tags :=
  let h := List.forall₂_iff_zip.mp ((ProbComp.mem_support_mapM_iff (M.sign sk) xs tags).mp htags)
  List.forall₂_iff_zip.mpr ⟨h.1, fun hp =>
    M.verify_sign n sk hsk _ (hxs _ (List.of_mem_zip hp).1) _ (h.2 hp)⟩

/-- Derives `blockwiseVerify = true` from domain bounds, identifier length, and pairwise tag
verification. -/
theorem blockwiseVerify_of_forall₂ {n : ℕ} {sk m : List Bool} {tag : Tag}
    (hm : 0 < m.length ∧ m.length < 2 ^ fieldWidth (M.msgLen n))
    (hr : tag.1.length = fieldWidth (M.msgLen n))
    (htags : List.Forall₂ (fun x t => M.verify sk x t = true)
      (blockInputs E (M.msgLen n) tag.1 m) tag.2) :
    M.blockwiseVerify E n sk m tag = true := by
  simp only [blockwiseVerify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  exact ⟨⟨⟨hm, hr⟩, htags.length_eq.symm⟩, fun ⟨_, _⟩ hp => (List.forall₂_iff_zip.1 htags).2 hp⟩

/-- Querying `M.msgLen n`-bit words one after another (applying a post-map `f` that leaves every
valid tag unchanged) tags each word with `M.sign` and logs them. -/
private theorem runWith_mapM_query_map {n : ℕ} (sk : List Bool) (f : List Bool → List Bool)
    (hf : ∀ msg, msg.length = M.msgLen n → ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support,
      f tag = tag)
    (xs : List (List Bool)) (hxs : ∀ x ∈ xs, x.length = M.msgLen n) (log : List (List Bool)) :
    ProbOracleComp.runWith (fun q s => ProbComp.eval (M.signingOracle n sk q s))
      (xs.mapM fun x => f <$> (ProbOracleComp.query ((), x) : FunctionOracleComp Unit (List Bool)))
      log =
      (ProbComp.eval (xs.mapM (M.sign sk))).map fun tags => (tags, xs.reverse ++ log) := by
  induction xs generalizing log with
  | nil => simp
  | cons x xs ih =>
    have hx := hxs x List.mem_cons_self
    simp only [List.mapM_cons, runWith_norm, ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)]
    simp only [signingOracle, SignatureScheme.signingOracleOn, beq_iff_eq.mpr hx, ↓reduceIte,
      pmf_norm, Prod.map_apply, id_eq, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact PMF.bind_congr_on_support _ _ _ fun tag htag => by rw [hf x hx tag htag]

/-- The blockwise success probability is at most the EUF-CMA success of `blockwiseReduction`
against `M` plus the probability that two signing queries share an identifier. -/
theorem blockwiseGame_le_add_repeat (A : BlockwiseMACAdversary) (n : ℕ) :
    Pr[M.blockwiseGame fullEncoder A n] ≤
      Pr[M.eufCmaGame (M.blockwiseReduction fullEncoder A) n] +
        Pr[M.blockwiseRepeatGame fullEncoder A n] := by
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (by simp [PMF.apply_ne_top]) ?_
  simp only [eval_blockwiseGame, eval_blockwiseRepeatGame, eufCmaGame, blockwiseReduction,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, ProbOracleComp.simulateState, pmf_norm]
  refine PMF.bind_apply_le_add_on_support _ true fun sk _ => ?_
  have hsim := ProbOracleComp.runWith_run_interpret_map (M.blockwiseSimulator fullEncoder n) _
    (fun q s => ProbComp.eval (M.blockwiseSigningOracle fullEncoder n sk q s)) id
    (authenticatedInputs fullEncoder (M.msgLen n)) (fun m log => by
      simp only [eval_blockwiseSigningOracle, StateT.run, blockwiseSimulator, runWith_norm,
        pmf_norm, BitString.eval_sampleList]
      refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      have hq := M.runWith_mapM_query_map sk id (fun _ _ _ _ => rfl) (blockInputs _ _ r m)
        (fun _ => length_of_mem_blockInputs_full (BitString.length_of_mem_support_uniformList hr))
        (authenticatedInputs fullEncoder (M.msgLen n) log)
      simp only [id_map] at hq
      rw [hq]
      simp [authenticatedInputs, pmf_norm]) (A n) []
  simp only [id_eq, authenticatedInputs, List.flatMap_nil] at hsim
  simp only [hsim, pmf_norm, Function.comp_def]
  refine PMF.map_true_le_add _ fun ⟨⟨msg, tag⟩, log⟩ _ hwin => ?_
  by_cases hnodup : (log.map fun e => e.2.1).Nodup
  · left
    obtain ⟨hnew, ⟨⟨hm, hr⟩, hlen⟩, hall⟩ := by
      simpa only [blockwiseVerify, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] using hwin
    cases hfind : ((blockInputs fullEncoder (M.msgLen n) tag.1 msg).zip tag.2).find?
        (fun p => !(authenticatedInputs fullEncoder (M.msgLen n) log).contains p.1) with
    | none =>
      have hw := fieldWidth_pos hm.1 hm.2
      have hmem {x} (hx : x ∈ blockInputs fullEncoder (M.msgLen n) tag.1 msg) :
          x ∈ authenticatedInputs fullEncoder (M.msgLen n) log := by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.map_fst_zip hlen.symm.le ▸ hx)
        simpa using List.find?_eq_none.1 hfind p hp
      have key (i) (hi : i < blockCount (fieldWidth (M.msgLen n)) msg.length) :
          ∃ e ∈ log, e.2.1 = tag.1 ∧ e.1.length = msg.length ∧
            messageBlock (fieldWidth (M.msgLen n)) e.1 i =
              messageBlock (fieldWidth (M.msgLen n)) msg i := by
        obtain ⟨e, he, hm', j, hj, heq⟩ := by
          simpa only [authenticatedInputs, List.mem_flatMap, List.mem_reverse, blockInputs,
            List.mem_ite_nil_right, List.mem_map, List.mem_range, fullEncoder] using
              hmem (by simpa [blockInputs, hm] using ⟨i, hi, rfl⟩)
        obtain ⟨heq, hb⟩ := List.append_inj' (List.append_cancel_right heq) (by simp)
        obtain ⟨heq, hx⟩ := List.append_inj' heq (by simp)
        obtain ⟨hr', hl⟩ := List.append_inj' heq (by simp)
        exact ⟨e, he, hr', BitString.lowBits_injective_of_lt hm'.2 hm.2 hl,
          (Nat.succ.inj <| BitString.lowBits_injective_of_lt
            ((Nat.succ_le_of_lt hj).trans_lt ((blockCount_le hw hm'.1).trans_lt hm'.2))
            ((Nat.succ_le_of_lt hi).trans_lt ((blockCount_le hw hm.1).trans_lt hm.2)) hx) ▸ hb⟩
      obtain ⟨e, he, hr', hl, -⟩ := key 0 (Nat.div_pos (by omega) hw)
      exact absurd (List.mem_map.2 ⟨e, he, eq_of_messageBlock_eq hw hl fun i hi =>
        let ⟨e', he', hr'', _, hb'⟩ := key i (hl ▸ hi)
        (List.inj_on_of_nodup_map hnodup he' he (hr''.trans hr'.symm)) ▸ hb'⟩) hnew
    | some p =>
      have hp := List.mem_of_find?_eq_some hfind
      have hnot := List.find?_some hfind
      simpa only [freshBlockPair, hfind, Option.getD_some, reductionWins, Bool.and_eq_true,
        beq_iff_eq] using ⟨⟨length_of_mem_blockInputs_full hr (List.of_mem_zip hp).1, hnot⟩,
          hall p hp⟩
  · exact .inr (by simp [hnodup])

/-- Correctness of the blockwise scheme: an honest tag on a message in the domain verifies. -/
theorem blockwiseVerify_blockwiseSign {n : ℕ} {sk : List Bool}
    (hsk : sk ∈ (ProbComp.eval (M.keyGen n)).support) {m : List Bool}
    (hm : 0 < m.length ∧ m.length < 2 ^ fieldWidth (M.msgLen n)) {tag : Tag}
    (htag : tag ∈ (ProbComp.eval (M.blockwiseSign fullEncoder n sk m)).support) :
    M.blockwiseVerify fullEncoder n sk m tag = true := by
  supp_cases htag [blockwiseSign, BitString.eval_sampleList] with ⟨r, hr, tags, htags, rfl⟩
  have hrlen := BitString.length_of_mem_support_uniformList hr
  exact M.blockwiseVerify_of_forall₂ fullEncoder hm hrlen
    (M.forall₂_of_mem_support_mapM hsk _ (fun _ => length_of_mem_blockInputs_full hrlen) htags)

/-- If the adversary makes at most `Q` signing queries, two queries share an identifier with
probability at most `(∑ i ∈ range Q, i) / 2 ^ w`. -/
theorem blockwiseRepeatGame_le (A : BlockwiseMACAdversary) (n Q : ℕ)
    (hA : ProbOracleComp.IsQueryBounded (A n) Q) :
    Pr[M.blockwiseRepeatGame E A n] ≤
      ((∑ i ∈ Finset.range Q, i : ℕ) : ℝ) / 2 ^ fieldWidth (M.msgLen n) := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, eval_blockwiseRepeatGame,
    div_eq_mul_inv, Finset.sum_range_id, ← Nat.choose_two_right]
  refine PMF.bind_apply_le_on_support _ fun sk _ => ?_
  simp only [← decide_not]
  refine (Probability.PMF.map_decide_apply_true (M.blockwiseRun E A n sk)
    (fun x => ¬ (x.2.map fun (_, (r, _)) => r).Nodup)).trans_le ?_
  simpa only [blockwiseRun, List.length_nil, mul_zero, zero_add] using
    ProbOracleComp.toOuterMeasure_bad_choose_two_le
      (handler := fun q s => ProbComp.eval (M.blockwiseSigningOracle E n sk q s))
      (bad := fun log => ¬ (log.map fun (_, (r, _)) => r).Nodup)
      List.length (2 ^ fieldWidth (M.msgLen n) : ENNReal)⁻¹
      (fun m log hgood => by
        refine (le_of_eq ?_).trans ((BitString.toOuterMeasure_uniformList_finset_le _
          (log.map fun (_, (r, _)) => r).toFinset).trans (by
            rw [one_div]
            gcongr
            exact (List.toFinset_card_le _).trans (by simp)))
        rw [eval_blockwiseSigningOracle, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun r => ?_
        rw [PMF.toOuterMeasure_bind_apply, Set.indicator_apply]
        by_cases hr : ∃ a b, (a, r, b) ∈ log <;> simp [hr, not_not.mp hgood])
      (fun _ _ _ _ hx _ => by
        supp_cases hx [eval_blockwiseSigningOracle] with ⟨_, _, _, _, rfl⟩
        simp) hA (s := []) (by simp)

/-- Concrete security of the blockwise construction against an adversary with at most `Q`
signing queries: this is the concrete inequality behind [KatzLindell2020], Theorem 4.8 (locator
not verified). Because `blockwiseReduction` forwards arbitrary fixed-length oracle replies without
a length bound, the unbounded reduction itself has no uniform oracle-PPT certificate; see
`blockwiseBoundedReduction`, `blockwiseGame_le_blockwiseBoundedReduction`, and
`EUFCMA.blockwiseEUFCMA` for the truncated oracle-PPT reduction and the resulting uniform
asymptotic security theorem. -/
theorem blockwiseGame_le (A : BlockwiseMACAdversary) (n Q : ℕ)
    (hA : ProbOracleComp.IsQueryBounded (A n) Q) :
    Pr[M.blockwiseGame fullEncoder A n] ≤
      Pr[M.eufCmaGame (M.blockwiseReduction fullEncoder A) n] +
        ((∑ i ∈ Finset.range Q, i : ℕ) : ℝ) / 2 ^ fieldWidth (M.msgLen n) :=
  (M.blockwiseGame_le_add_repeat A n).trans
    (add_le_add le_rfl (M.blockwiseRepeatGame_le fullEncoder A n Q hA))

/-- Separation witness for `noIndexEncoder`: one query on `0^w ‖ 1^w`, then the output
`1^w ‖ 0^w` with the two block tags in the opposite order. -/
@[expose] def swapBlocksAdversary : BlockwiseMACAdversary := fun n => do
  let tag ← ProbOracleComp.query (spec := fun _ : List Bool => Tag)
    (List.replicate (fieldWidth (M.msgLen n)) false ++
      List.replicate (fieldWidth (M.msgLen n)) true)
  return (List.replicate (fieldWidth (M.msgLen n)) true ++
    List.replicate (fieldWidth (M.msgLen n)) false, (tag.1, tag.2.reverse))

/-- Separation witness for `noLengthEncoder`: one query on `0^w ‖ 1^w`, then the output `0^w`
with the first block tag. -/
@[expose] def truncateAdversary : BlockwiseMACAdversary := fun n => do
  let tag ← ProbOracleComp.query (spec := fun _ : List Bool => Tag)
    (List.replicate (fieldWidth (M.msgLen n)) false ++
      List.replicate (fieldWidth (M.msgLen n)) true)
  return (List.replicate (fieldWidth (M.msgLen n)) false, (tag.1, tag.2.take 1))

/-- Separation witness for `noIdentifierEncoder`: queries on `0^w ‖ 0^w` and `1^w ‖ 1^w`, then
the output `0^w ‖ 1^w` with the first block tag of the first answer and the second block tag of
the second answer. -/
@[expose] def mixBlocksAdversary : BlockwiseMACAdversary := fun n => do
  let tag ← ProbOracleComp.query (spec := fun _ : List Bool => Tag)
    (List.replicate (fieldWidth (M.msgLen n)) false ++
      List.replicate (fieldWidth (M.msgLen n)) false)
  let tag' ← ProbOracleComp.query (spec := fun _ : List Bool => Tag)
    (List.replicate (fieldWidth (M.msgLen n)) true ++
      List.replicate (fieldWidth (M.msgLen n)) true)
  return (List.replicate (fieldWidth (M.msgLen n)) false ++
    List.replicate (fieldWidth (M.msgLen n)) true, (tag.1, tag.2.take 1 ++ tag'.2.drop 1))

private theorem blockwiseGame_eq_one {A : BlockwiseMACAdversary} {n : ℕ}
    (h : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ out ∈ (M.blockwiseRun E A n sk).support,
      (!(out.2.map Prod.fst).contains out.1.1 && M.blockwiseVerify E n sk out.1.1 out.1.2) =
        true) :
    Pr[M.blockwiseGame E A n] = 1 := by
  rw [eval_blockwiseGame, PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk hsk => by
    rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun out hout =>
      congrArg PMF.pure (h sk hsk out hout), PMF.bind_const], PMF.bind_const]
  simp

private theorem wins_of_forall₂ {n : ℕ} {sk : List Bool} {log : List (List Bool × Tag)}
    {msg : List Bool} {tag : Tag} (hnew : msg ∉ log.map Prod.fst)
    (hm : 0 < msg.length ∧ msg.length < 2 ^ fieldWidth (M.msgLen n))
    (hr : tag.1.length = fieldWidth (M.msgLen n))
    (htags : List.Forall₂ (fun x t => M.verify sk x t = true)
      (blockInputs E (M.msgLen n) tag.1 msg) tag.2) :
    (!(log.map Prod.fst).contains msg && M.blockwiseVerify E n sk msg tag) = true := by
  simp [M.blockwiseVerify_of_forall₂ E hm hr htags, hnew]

private theorem support_twoBlock_tags {E : Encoder} {n : ℕ} {sk : List Bool}
    (hsk : sk ∈ (ProbComp.eval (M.keyGen n)).support) (hw : 3 ≤ fieldWidth (M.msgLen n))
    (hE : ∀ len idx r b, r.length = fieldWidth (M.msgLen n) → b.length = fieldWidth (M.msgLen n) →
      (E (fieldWidth (M.msgLen n)) (M.msgLen n) r len idx b).length = M.msgLen n)
    {a b : Bool} {r : List Bool} {tags : List (List Bool)} {log log' : List (List Bool × Tag)}
    (hq : ((r, tags), log') ∈ (ProbComp.eval (M.blockwiseSigningOracle E n sk
      (List.replicate (fieldWidth (M.msgLen n)) a ++
        List.replicate (fieldWidth (M.msgLen n)) b) log)).support) :
    log' = (List.replicate (fieldWidth (M.msgLen n)) a ++
        List.replicate (fieldWidth (M.msgLen n)) b, (r, tags)) :: log ∧
      r.length = fieldWidth (M.msgLen n) ∧
      ∃ t₁ t₂, tags = [t₁, t₂] ∧
        M.verify sk (E (fieldWidth (M.msgLen n)) (M.msgLen n) r (2 * fieldWidth (M.msgLen n)) 1
          (List.replicate (fieldWidth (M.msgLen n)) a)) t₁ = true ∧
        M.verify sk (E (fieldWidth (M.msgLen n)) (M.msgLen n) r (2 * fieldWidth (M.msgLen n)) 2
          (List.replicate (fieldWidth (M.msgLen n)) b)) t₂ = true := by
  supp_cases hq [eval_blockwiseSigningOracle] with ⟨_, hr', _, htags, ⟨rfl, rfl⟩, rfl⟩
  have hr := BitString.length_of_mem_support_uniformList hr'
  have h2 := M.forall₂_of_mem_support_mapM hsk _ (fun x hx =>
    length_of_mem_blockInputs (fun _ _ _ hb => hE _ _ r _ hr hb) hx) htags
  rw [blockInputs_replicate_append hw] at h2
  rcases h2 with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
  exact ⟨rfl, hr, _, _, rfl, h1, h2⟩

/-- Without the block index the construction is not EUF-CMA: `swapBlocksAdversary` wins with
probability one. -/
theorem blockwiseGame_noIndex (n : ℕ) (hw : 3 ≤ fieldWidth (M.msgLen n)) :
    Pr[M.blockwiseGame noIndexEncoder M.swapBlocksAdversary n] = 1 := by
  refine M.blockwiseGame_eq_one noIndexEncoder fun sk hsk out hout => ?_
  supp_cases hout [blockwiseRun, swapBlocksAdversary, runWith_norm] with ⟨⟨⟨r, tags⟩, log⟩, hq, rfl⟩
  obtain ⟨rfl, hr, t₁, t₂, rfl, h1, h2⟩ := M.support_twoBlock_tags hsk hw
    (fun _ _ _ _ hr hb => by simp [noIndexEncoder, fieldWidth, hr, hb]; omega) hq
  exact M.wins_of_forall₂ noIndexEncoder
    (by simpa using replicate_append_ne (by omega) (by decide))
    ⟨by simp; omega, by simpa [two_mul] using Nat.two_mul_lt_two_pow hw⟩
    hr (blockInputs_replicate_append hw r true false ▸ .cons h2 (.cons h1 .nil))

/-- Without the message length the construction is not EUF-CMA: `truncateAdversary` wins with
probability one. -/
theorem blockwiseGame_noLength (n : ℕ) (hw : 3 ≤ fieldWidth (M.msgLen n)) :
    Pr[M.blockwiseGame noLengthEncoder M.truncateAdversary n] = 1 := by
  refine M.blockwiseGame_eq_one noLengthEncoder fun sk hsk out hout => ?_
  supp_cases hout [blockwiseRun, truncateAdversary, runWith_norm] with ⟨⟨⟨r, tags⟩, log⟩, hq, rfl⟩
  obtain ⟨rfl, hr, t₁, t₂, rfl, h1, -⟩ := M.support_twoBlock_tags hsk hw
    (fun _ _ _ _ hr hb => by simp [noLengthEncoder, fieldWidth, hr, hb]; omega) hq
  have hlt := Nat.two_mul_lt_two_pow hw
  refine M.wins_of_forall₂ noLengthEncoder (fun h => by simp at h; omega)
    ⟨by simp; omega, by simp; omega⟩ hr ?_
  rw [blockInputs, List.length_replicate, ite_eq_left ⟨by omega, by omega⟩,
    show blockCount (fieldWidth (M.msgLen n)) (fieldWidth (M.msgLen n)) = 1 from
      Nat.div_eq_of_lt_le (by omega) (by omega)]
  simpa [noLengthEncoder, messageBlock, List.take_left' (List.length_replicate ..)] using
    List.Forall₂.cons h1 .nil

/-- Without the identifier the construction is not EUF-CMA: `mixBlocksAdversary` wins with
probability one. -/
theorem blockwiseGame_noIdentifier (n : ℕ) (hw : 3 ≤ fieldWidth (M.msgLen n)) :
    Pr[M.blockwiseGame noIdentifierEncoder M.mixBlocksAdversary n] = 1 := by
  refine M.blockwiseGame_eq_one noIdentifierEncoder fun sk hsk out hout => ?_
  supp_cases hout [blockwiseRun, mixBlocksAdversary, runWith_norm]
    with ⟨⟨⟨r, tags⟩, log⟩, hq, ⟨⟨r', tags'⟩, log'⟩, hq', rfl⟩
  have hE {len idx r b} (hb : b.length = fieldWidth (M.msgLen n)) :
      (noIdentifierEncoder (fieldWidth (M.msgLen n)) (M.msgLen n) r len idx b).length =
        M.msgLen n := by simp [noIdentifierEncoder, fieldWidth, hb]; omega
  obtain ⟨rfl, hr, t₁, t₂, rfl, h1, -⟩ := M.support_twoBlock_tags hsk hw (fun _ _ _ _ _ => hE) hq
  obtain ⟨rfl, -, s₁, s₂, rfl, -, hs2⟩ := M.support_twoBlock_tags hsk hw (fun _ _ _ _ _ => hE) hq'
  exact M.wins_of_forall₂ noIdentifierEncoder
    (by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨replicate_append_ne (by omega) (by decide),
        replicate_append_ne (by omega) (by decide)⟩)
    ⟨by simp; omega, by simpa [two_mul] using Nat.two_mul_lt_two_pow hw⟩ hr
    (blockInputs_replicate_append hw r false true ▸ .cons h1 (.cons hs2 .nil))

/-! ### Efficiency of the honest algorithms, game, and reduction -/

variable {E}

/-- `blockwiseSign E` is strict PPT whenever `E` is a polynomial-time encoder. -/
@[program_certificate]
theorem isPPTOn_blockwiseSign (hE : IsPolyTimeEncoder E) :
    IsPPTOn encSignInput encTag
      (fun p : ℕ × List Bool × List Bool => M.blockwiseSign E p.1 p.2.1 p.2.2) := by
  have := M.msgLen_polyTime
  have := M.sign_ppt
  have htags : IsPPTOn (encProd encSignInput encBits) (encList encBits)
      (fun q : (ℕ × List Bool × List Bool) × List Bool =>
        (blockInputs E (M.msgLen q.1.1) q.2 q.1.2.2).mapM (M.sign q.1.2.1)) :=
    IsPPTOn.mapMWith (by realize_ppt) (by realize_ppt)
  realize_ppt [blockwiseSign]

/-- `blockwiseVerify E` is computable in polynomial time whenever `E` is a polynomial-time
encoder. -/
@[fun_prop]
theorem computableInPolyTime_blockwiseVerify (hE : IsPolyTimeEncoder E) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × Tag =>
        M.blockwiseVerify E p.1 p.2.1 p.2.2.1 p.2.2.2)
      encVerifyInput encBool := by
  have := M.msgLen_polyTime
  have := M.verify_polyTime
  realize_ppt [blockwiseVerify]

/-- `blockwiseSigningOracle E` is strict PPT in `(n, sk, m)` and the signing log `log`. -/
@[program_certificate]
theorem isPPTOn_blockwiseSigningOracle (hE : IsPolyTimeEncoder E) :
    IsPPTOn (encProd encSignInput encLog) (encProd encTag encLog)
      (fun p : (ℕ × List Bool × List Bool) × List (List Bool × Tag) =>
        M.blockwiseSigningOracle E p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have := M.isPPTOn_blockwiseSign hE
  realize_ppt [blockwiseSigningOracle]

/-- Every `MACScheme` and polynomial-time `Encoder` admits a plain polynomial-time bound
`replyBound n ℓ` on the encoded length `(encTag tag).length` of every blockwise tag produced on an
`ℓ`-bit message at security parameter `n`. -/
theorem exists_blockwiseSign_length_bound (hE : IsPolyTimeEncoder E) :
    ∃ replyBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
        (encProd encUnary encUnary) encUnary ∧
      ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ m,
        ∀ tag ∈ (ProbComp.eval (M.blockwiseSign E n sk m)).support,
          (encTag tag).length ≤ replyBound n m.length := by
  obtain ⟨ck, dk, hlenk⟩ := M.keyGen_ppt.length_le
  obtain ⟨cs, ds, hlens⟩ := (M.isPPTOn_blockwiseSign hE).length_le
  refine ⟨fun n ℓ => cs * (2 * n + 2 * (2 * (ck * (n + 1) ^ dk) + ℓ + 1) + 4) ^ ds,
    by realize_ppt, fun n sk hsk m tag htag => (hlens (n, sk, m) tag htag).trans
      (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by
        have := hlenk n sk hsk
        enc_len [encSignInput] at this ⊢) ds))⟩

variable (E) in
/-- Function-oracle wrapper around `blockwiseSigningOracle`: tags `request.2` using `blockwiseSign`,
replies with the word `encTag tag`, and logs `(request.2, tag)`. -/
@[expose] noncomputable def blockwiseWordSigningOracle (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) :
    StateT (List (List Bool × Tag)) ProbComp (List Bool) :=
  fun log => do
    let tag ← M.blockwiseSign E n sk request.2
    return (encTag tag, (request.2, tag) :: log)

/-- `blockwiseWordSigningOracle E` is strict PPT on handler calls with caller `(n, sk)`. -/
@[program_certificate]
theorem isPPTOn_blockwiseWordSigningOracle (hE : IsPolyTimeEncoder E) :
    IsPPTOn
      (encProd (encProd encUnary encBits)
        (encProd (encProd (encFinEnum Unit) encBits) encLog))
      (encProd encBits encLog)
      (fun call : (ℕ × List Bool) × (Unit × List Bool) × List (List Bool × Tag) =>
        M.blockwiseWordSigningOracle E call.1.1 call.1.2 call.2.1 call.2.2) := by
  have := M.isPPTOn_blockwiseSign hE
  realize_ppt [blockwiseWordSigningOracle]

/-- `blockwiseGame E F.toAdversary` is strict PPT on the security parameter `n` whenever `E` is
a polynomial-time encoder and `F` is a strict oracle-PPT blockwise forger. -/
@[program_certificate]
theorem isPPTOn_blockwiseGame (hE : IsPolyTimeEncoder E) {F : BlockwiseMACForger}
    (hF : IsOraclePPT encForgerOutput F) :
    IsPPTOn encUnary encBool (M.blockwiseGame E F.toAdversary) := by
  obtain ⟨cs, ds, hlens⟩ := (M.isPPTOn_blockwiseSign hE).length_le
  have hrun : IsPPTOn (encProd encUnary encBits) (encProd encForgerOutput encLog)
      (fun c => ((F c.1 []).runState (M.blockwiseWordSigningOracle E c.1 c.2)).run []) :=
    hF.run_interpret_preprocess (prepare := fun c : ℕ × List Bool => (c.1, []))
      (initial := fun _ => [])
      (resources := fun c w =>
        2 * (2 * w.length + cs * ((encSignInput (c.1, c.2, w)).length + 1) ^ ds + 1) + 2)
      (by realize_ppt) (M.isPPTOn_blockwiseWordSigningOracle hE) (by realize_ppt)
      (fun _ _ => True) (fun _ => trivial) (by realize_ppt) fun c req _ _ _ h => by
        supp_cases h [blockwiseWordSigningOracle] with ⟨tag, htag, rfl⟩
        have := hlens (c.1, c.2, req.2) tag htag
        exact ⟨trivial, by enc_len [encSignInput] at this ⊢,
          by enc_len [encSignInput, encLog, encForgerOutput] at this ⊢⟩
  have := M.keyGen_ppt
  have := M.computableInPolyTime_blockwiseVerify hE
  rw [show M.blockwiseGame E F.toAdversary = fun n => do
      let sk ← M.keyGen n
      let ((msg, tag), log) ← ((F n []).runState (M.blockwiseWordSigningOracle E n sk)).run []
      return !(log.map Prod.fst).contains msg && M.blockwiseVerify E n sk msg tag from
    funext fun n => by
      simp only [blockwiseGame, BlockwiseMACForger.toAdversary, ProbOracleComp.runState,
        ProbOracleComp.interpret_simulate]
      refine congrArg (M.keyGen n >>= ·) (funext fun sk => ?_)
      congr 4
      funext req log'
      simp only [ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.interpret_pure, OracleComp.sumHandler]
      change (M.blockwiseSigningOracle E n sk req.2 log' >>= fun p => pure (encTag p.1, p.2)) = _
      simp [blockwiseSigningOracle, blockwiseWordSigningOracle]]
  realize_ppt

/-- `blockwiseGame E F.toAdversary` is strict PPT whenever `E` is a polynomial-time encoder and
`F` is a strict oracle-PPT blockwise forger. -/
theorem isPPT_blockwiseGame (hE : IsPolyTimeEncoder E) {F : BlockwiseMACForger}
    (hF : IsOraclePPT encForgerOutput F) :
    IsPPT encBool (fun n _ => M.blockwiseGame E F.toAdversary n) :=
  ((M.isPPTOn_blockwiseGame hE hF).preprocess (ComputableInPolyTime.fst _ _)).isPPT

/-! ### Truncated oracle-PPT simulator and reduction -/

variable (E) in
/-- Answers a function-oracle blockwise signing query `((), m)` with fixed-length signing queries,
one per block input in `blockInputs E (M.msgLen n) r m`, truncating each reply to `tagBound n` bits,
encoding the resulting blockwise tag `(r, tags)` with `encTag`, and logging `(m, (r, tags))`. -/
@[expose] noncomputable def blockwiseBoundedSimulator (tagBound : ℕ → ℕ) (n : ℕ)
    (request : Unit × List Bool) :
    StateT (List (List Bool × Tag)) (FunctionOracleComp Unit) (List Bool) :=
  fun log => do
    let r ← ProbOracleComp.sample (BitString.sampleList (fieldWidth (M.msgLen n)))
    let tags ← (blockInputs E (M.msgLen n) r request.2).mapM fun x =>
      List.take (tagBound n) <$>
        (ProbOracleComp.query ((), x) : FunctionOracleComp Unit (List Bool))
    return (encTag (r, tags), (request.2, (r, tags)) :: log)

variable (E) in
/-- The uniform strict oracle-PPT fixed-length forger built from a function-oracle blockwise forger
`F`: run `F n []` against `blockwiseBoundedSimulator E tagBound n`, then output the first block
input of its message that no simulated query covered, with the matching block tag. -/
@[expose] noncomputable def blockwiseBoundedReduction (tagBound : ℕ → ℕ) (F : BlockwiseMACForger) :
    Forger := fun n _ => do
  let ((msg, tag), log) ←
    (ProbOracleComp.simulateState (M.blockwiseBoundedSimulator E tagBound n) (F n [])).run []
  return freshBlockPair E (M.msgLen n) log msg tag

/-- `blockwiseBoundedSimulator E tagBound` is strict oracle PPT in the caller `(n, aux)`, the
request and the signing log `log`, for every polynomial-time `E` and `tagBound`. -/
theorem isOraclePPTOn_blockwiseBoundedSimulator (hE : IsPolyTimeEncoder E)
    {tagBound : ℕ → ℕ} (htagBound : ComputableInPolyTime tagBound encUnary encUnary) :
    IsOraclePPTOn
      (encProd (encProd encUnary encBits)
        (encProd (encProd (encFinEnum Unit) encBits) encLog))
      (encProd encBits encLog)
      (fun call : (ℕ × List Bool) × (Unit × List Bool) × List (List Bool × Tag) =>
        M.blockwiseBoundedSimulator E tagBound call.1.1 call.2.1 call.2.2) := by
  have := M.msgLen_polyTime
  have htags := IsOraclePPTOn.mapM_query_take ()
    (input := encProd
      (encProd (encProd encUnary encBits) (encProd (encProd (encFinEnum Unit) encBits) encLog))
      encBits)
    (list := fun p => blockInputs E (M.msgLen p.1.1.1) p.2 p.1.2.1.2)
    (limit := fun p => tagBound p.1.1.1) (by realize_ppt) (by realize_ppt)
  realize_ppt [blockwiseBoundedSimulator]

/-- `blockwiseBoundedReduction E tagBound F` is uniformly strict oracle PPT whenever `E` is a
polynomial-time encoder, `tagBound` is polynomial-time, and `F` is a strict oracle-PPT blockwise
forger. -/
theorem isOraclePPT_blockwiseBoundedReduction (hE : IsPolyTimeEncoder E)
    {tagBound : ℕ → ℕ} (htagBound : ComputableInPolyTime tagBound encUnary encUnary)
    {F : BlockwiseMACForger} (hF : IsOraclePPT encForgerOutput F) :
    IsOraclePPT (encProd encBits encBits) (M.blockwiseBoundedReduction E tagBound F) := by
  have := M.msgLen_polyTime
  have hr : IsOraclePPTOn (encProd encUnary encBits) (encProd encForgerOutput encLog)
      (fun c => (ProbOracleComp.simulateState
        (M.blockwiseBoundedSimulator E tagBound c.1) (F c.1 [])).run []) :=
    hF.run_interpret_preprocess_open (prepare := fun c : ℕ × List Bool => (c.1, []))
      (initial := fun _ => [])
      (resources := fun c w => 2 * (2 * w.length +
        (2 * fieldWidth (M.msgLen c.1) + w.length * (2 * tagBound c.1 + 2) + 1) + 1) + 2)
      (by realize_ppt) (M.isOraclePPTOn_blockwiseBoundedSimulator hE htagBound) (by realize_ppt)
      (fun _ _ => True) (fun _ => trivial) (by realize_ppt) fun c req _ _ _ h => by
        supp_cases h [blockwiseBoundedSimulator] with ⟨r, hr, tags, htags, rfl⟩
        rw [← OracleComp.support, ProbOracleComp.support_sample, BitString.eval_sampleList] at hr
        have hrlen := BitString.length_of_mem_support_uniformList hr
        have hrel := (OracleComp.mem_supportWith_mapM_iff _ _ _ _).mp htags
        have htagsLen : (encList encBits tags).length ≤ req.2.length * (2 * tagBound c.1 + 2) :=
          (Turing.MultiTapeTM.length_encList_le encBits tags fun tag ht => by
            obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
            obtain ⟨raw, -, hraw⟩ := OracleComp.mem_supportWith_map_iff.mp
              (hrel.get (hrel.length_eq.symm ▸ i.isLt) i.isLt)
            simpa only [encBits_apply, ← hraw] using List.length_take_le _ raw).trans
            (hrel.length_eq ▸ (Nat.mul_le_mul_left _ (by omega)).trans
              (Nat.mul_le_mul_right _ (length_blockInputs_le E _ r req.2)))
        exact ⟨trivial, by enc_len [encTag], by enc_len [encLog, encForgerOutput, encTag]⟩
  realize_ppt [blockwiseBoundedReduction]

/-- When `tagBound n` bounds all honest tags of `M.sign sk` on `M.msgLen n`-bit messages, running
`blockwiseBoundedReduction fullEncoder tagBound F` in `M.eufCmaGame` has the exact same output
distribution as running `blockwiseReduction fullEncoder F.toAdversary`. -/
theorem eval_eufCmaGame_blockwiseBoundedReduction (F : BlockwiseMACForger) (tagBound : ℕ → ℕ)
    (n : ℕ)
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n) :
    ProbComp.eval (M.eufCmaGame (M.blockwiseBoundedReduction fullEncoder tagBound F) n) =
      ProbComp.eval (M.eufCmaGame (M.blockwiseReduction fullEncoder F.toAdversary) n) := by
  simp only [eufCmaGame, blockwiseBoundedReduction, blockwiseReduction, ProbComp.eval_bind,
    ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  simp only [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, BlockwiseMACForger.toAdversary,
    ProbOracleComp.simulateState_simulate, ProbOracleComp.runWith_simulateState]
  congr 4
  funext req st
  congr 1
  simp only [blockwiseBoundedSimulator, blockwiseSimulator, StateT.run, runWith_norm, pmf_norm,
    BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  have hxs : ∀ x ∈ blockInputs fullEncoder (M.msgLen n) r req.2, x.length = M.msgLen n :=
    fun _ => length_of_mem_blockInputs_full (BitString.length_of_mem_support_uniformList hr)
  have hid := M.runWith_mapM_query_map sk id (fun _ _ _ _ => rfl) _ hxs st.2
  simp only [id_map] at hid
  rw [M.runWith_mapM_query_map sk (List.take (tagBound n))
    (fun m hm t ht => List.take_of_length_le (htagBound sk hsk m hm t ht)) _ hxs, hid]

/-- Concrete security of the blockwise construction with `blockwiseBoundedReduction`: for any
function-oracle forger `F` making at most `Q` signing queries and any `tagBound` covering honest
tags, the blockwise forgery probability is at most the EUF-CMA success of
`blockwiseBoundedReduction fullEncoder tagBound F` plus `(∑ i ∈ range Q, i) / 2 ^ w`. -/
theorem blockwiseGame_le_blockwiseBoundedReduction (F : BlockwiseMACForger) (tagBound : ℕ → ℕ)
    (n Q : ℕ) (hF : ProbOracleComp.IsQueryBounded (F n []) Q)
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n) :
    Pr[M.blockwiseGame fullEncoder F.toAdversary n] ≤
      Pr[M.eufCmaGame (M.blockwiseBoundedReduction fullEncoder tagBound F) n] +
        ((∑ i ∈ Finset.range Q, i : ℕ) : ℝ) / 2 ^ fieldWidth (M.msgLen n) := by
  rw [M.eval_eufCmaGame_blockwiseBoundedReduction F tagBound n htagBound]
  exact M.blockwiseGame_le F.toAdversary n Q (F.isQueryBounded_toAdversary n Q hF)

/-- `Game.succProbability` form of `blockwiseGame_le_blockwiseBoundedReduction` in `ℝ≥0`. -/
theorem succProbability_blockwiseGame_le (F : BlockwiseMACForger) (tagBound : ℕ → ℕ)
    (n Q : ℕ) (hF : ProbOracleComp.IsQueryBounded (F n []) Q)
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n) :
    Game.succProbability (ProbComp.eval (M.blockwiseGame fullEncoder F.toAdversary n)) ≤
      Game.succProbability
        (ProbComp.eval (M.eufCmaGame (M.blockwiseBoundedReduction fullEncoder tagBound F) n)) +
        ((∑ i ∈ Finset.range Q, i : ℕ) : ℝ≥0) / 2 ^ fieldWidth (M.msgLen n) :=
  NNReal.coe_le_coe.mp <| by
    simpa using M.blockwiseGame_le_blockwiseBoundedReduction F tagBound n Q hF htagBound

/-! ### Uniform asymptotic security and separations -/

variable (E) in
/-- Fresh-message existential unforgeability of the blockwise variable-length MAC with block
encoder `E` under adaptive chosen-message attack ([BonehShoup2023], Section 6.1, Attack Game 6.1
and Definition 6.2, pp. 218–219; fresh-message variant of Section 6.14, Exercise 6.7, p. 248)
against uniform strict oracle-PPT function-oracle forgers (`BlockwiseMACForger`). Unlike
`MACScheme.EUFCMA`, out-of-domain signing queries sample a fresh identifier `r` and return `(r, [])`
without invoking `M.sign`, while `blockwiseVerify` rejects all out-of-domain messages. -/
@[expose] def BlockwiseEUFCMA : Prop :=
  Game.Indistinguishable
    (fun (F : BlockwiseMACForger) n => ProbComp.eval (M.blockwiseGame E F.toAdversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encForgerOutput)

variable {M}

/-- Blockwise EUF-CMA security gives negligible forging probability for every oracle-PPT
blockwise forger. -/
theorem BlockwiseEUFCMA.negligible (h : M.BlockwiseEUFCMA E) (F : BlockwiseMACForger)
    (hF : IsOraclePPT encForgerOutput F) :
    Negligible (fun n =>
      Game.succProbability (ProbComp.eval (M.blockwiseGame E F.toAdversary n))) :=
  Game.Indistinguishable.negligible_succProbability h F hF

/-- **Uniform security of the blockwise variable-length MAC** ([KatzLindell2020], Theorem 4.8,
locator not verified): if `M` is an `EUFCMA`-secure fixed-length MAC whose message-length schedule
`M.msgLen` is polynomially lower-bounded (as it is when `M.msgLen = id`), then the blockwise
variable-length MAC with `fullEncoder` is `BlockwiseEUFCMA`-secure. -/
theorem EUFCMA.blockwiseEUFCMA (h : M.EUFCMA)
    (hmsgLen : PolynomiallyLowerBounded M.msgLen) :
    M.BlockwiseEUFCMA fullEncoder := by
  obtain ⟨tagBound, htagBoundPoly, htagBound⟩ := M.exists_tag_length_bound_of_length_eq
  refine Game.Indistinguishable.of_negligible_succProbability fun F hF => ?_
  obtain ⟨c, d, hFbounds⟩ := hF.query_bounds
  have hQpoly : PolynomiallyBounded (fun n => c * (n + 2) ^ d) := by fun_prop
  refine negligible_of_le ((h.negligible (M.blockwiseBoundedReduction fullEncoder tagBound F)
    (M.isOraclePPT_blockwiseBoundedReduction isPolyTimeEncoder_fullEncoder htagBoundPoly hF)).add
    (negligible_of_le (Negligible.polynomiallyBounded_div (hQpoly.mul hQpoly)
      (negligible_inv_two_pow_of_polynomiallyLowerBounded (hmsgLen.div_const (by decide))))
      fun n => div_le_div_of_nonneg_right (Nat.cast_le.mpr
        ((Finset.sum_le_card_nsmul _ _ _ fun i hi => (Finset.mem_range.mp hi).le).trans_eq
          (by simp))) zero_le))
    fun n => M.succProbability_blockwiseGame_le F tagBound n (c * (n + 2) ^ d)
      (by simpa [Nat.add_assoc] using (hFbounds n []).1) (htagBound n)

variable (M E) in
/-- When `replyBound n m.length` covers the encoded length of every honest blockwise tag on `m`,
converting a `BlockwiseMACAdversary` to a `BlockwiseMACForger` and back preserves the game
distribution. -/
theorem eval_blockwiseGame_toForger (A : BlockwiseMACAdversary) (replyBound : ℕ → ℕ → ℕ) (n : ℕ)
    (hbound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ m,
      ∀ tag ∈ (ProbComp.eval (M.blockwiseSign E n sk m)).support,
        (encTag tag).length ≤ replyBound n m.length) :
    ProbComp.eval (M.blockwiseGame E (A.toForger replyBound).toAdversary n) =
      ProbComp.eval (M.blockwiseGame E A n) := by
  simp only [blockwiseGame, BlockwiseMACForger.toAdversary, BlockwiseMACAdversary.toForger,
    ProbOracleComp.eval_runState, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => congrArg (PMF.bind · _)
    (congrArg (ProbOracleComp.runWith · (A n) []) (funext fun m => funext fun log => by
      simp only [blockwiseSigningOracle, pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun tag htag => by
        rw [List.take_of_length_le (hbound sk hsk m tag htag), tagDecoder.decode_enc]))

private theorem toForger_query_eq_map (replyBound : ℕ → ℕ → ℕ) (n : ℕ) (m : List Bool) :
    (do
      let raw ← (ProbOracleComp.query ((), m) : FunctionOracleComp Unit (List Bool))
      return tagDecoder.decode (raw.take (replyBound n m.length))) =
    (tagDecoder.decode <$>
      (List.take (replyBound n m.length) <$>
        (ProbOracleComp.query ((), m) : FunctionOracleComp Unit (List Bool)))) := by
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

variable (M) in
/-- `M.swapBlocksAdversary.toForger replyBound` is strict oracle PPT for any polynomial-time
`replyBound`. -/
theorem isOraclePPT_toForger_swapBlocksAdversary {replyBound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPT encForgerOutput (M.swapBlocksAdversary.toForger replyBound) := by
  have := M.msgLen_polyTime
  unfold BlockwiseMACAdversary.toForger swapBlocksAdversary
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, toForger_query_eq_map]
  realize_ppt

variable (M) in
/-- `M.truncateAdversary.toForger replyBound` is strict oracle PPT for any polynomial-time
`replyBound`. -/
theorem isOraclePPT_toForger_truncateAdversary {replyBound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPT encForgerOutput (M.truncateAdversary.toForger replyBound) := by
  have := M.msgLen_polyTime
  unfold BlockwiseMACAdversary.toForger truncateAdversary
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, toForger_query_eq_map]
  realize_ppt

variable (M) in
/-- `M.mixBlocksAdversary.toForger replyBound` is strict oracle PPT for any polynomial-time
`replyBound`. -/
theorem isOraclePPT_toForger_mixBlocksAdversary {replyBound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPT encForgerOutput (M.mixBlocksAdversary.toForger replyBound) := by
  have := M.msgLen_polyTime
  unfold BlockwiseMACAdversary.toForger mixBlocksAdversary
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, toForger_query_eq_map]
  realize_ppt

private theorem not_blockwiseEUFCMA_of_adversary {E : Encoder} (hE : IsPolyTimeEncoder E)
    (A : BlockwiseMACAdversary)
    (hA : ∀ {replyBound : ℕ → ℕ → ℕ},
      ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
        (encProd encUnary encUnary) encUnary →
      IsOraclePPT encForgerOutput (A.toForger replyBound))
    (hwin : ∀ᶠ n in Filter.atTop, Pr[M.blockwiseGame E A n] = 1) :
    ¬ M.BlockwiseEUFCMA E := fun hsec => by
  obtain ⟨replyBound, hboundPoly, hbound⟩ := M.exists_blockwiseSign_length_bound hE
  exact not_negligible_of_eventually_eq_one (hwin.mono fun n hn => NNReal.coe_inj.mp (by
    rw [M.eval_blockwiseGame_toForger E A replyBound n (hbound n), Game.coe_succProbability, hn,
      NNReal.coe_one])) (hsec.negligible _ (hA hboundPoly))

/-- Without the block index (`noIndexEncoder`), the blockwise construction is not
`BlockwiseEUFCMA`-secure whenever `3 ≤ fieldWidth (M.msgLen n)` eventually. -/
theorem not_blockwiseEUFCMA_noIndexEncoder
    (hw : ∀ᶠ n in Filter.atTop, 3 ≤ fieldWidth (M.msgLen n)) :
    ¬ M.BlockwiseEUFCMA noIndexEncoder :=
  M.not_blockwiseEUFCMA_of_adversary isPolyTimeEncoder_noIndexEncoder M.swapBlocksAdversary
    M.isOraclePPT_toForger_swapBlocksAdversary (hw.mono M.blockwiseGame_noIndex)

/-- Without the message length (`noLengthEncoder`), the blockwise construction is not
`BlockwiseEUFCMA`-secure whenever `3 ≤ fieldWidth (M.msgLen n)` eventually. -/
theorem not_blockwiseEUFCMA_noLengthEncoder
    (hw : ∀ᶠ n in Filter.atTop, 3 ≤ fieldWidth (M.msgLen n)) :
    ¬ M.BlockwiseEUFCMA noLengthEncoder :=
  M.not_blockwiseEUFCMA_of_adversary isPolyTimeEncoder_noLengthEncoder M.truncateAdversary
    M.isOraclePPT_toForger_truncateAdversary (hw.mono M.blockwiseGame_noLength)

/-- Without the identifier (`noIdentifierEncoder`), the blockwise construction is not
`BlockwiseEUFCMA`-secure whenever `3 ≤ fieldWidth (M.msgLen n)` eventually. -/
theorem not_blockwiseEUFCMA_noIdentifierEncoder
    (hw : ∀ᶠ n in Filter.atTop, 3 ≤ fieldWidth (M.msgLen n)) :
    ¬ M.BlockwiseEUFCMA noIdentifierEncoder :=
  M.not_blockwiseEUFCMA_of_adversary isPolyTimeEncoder_noIdentifierEncoder M.mixBlocksAdversary
    M.isOraclePPT_toForger_mixBlocksAdversary (hw.mono M.blockwiseGame_noIdentifier)

end MACScheme

end Cslib.Crypto
