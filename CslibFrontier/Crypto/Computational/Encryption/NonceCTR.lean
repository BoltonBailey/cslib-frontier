/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CTRMode.Uniform
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased
public import CslibFrontier.Crypto.Computational.Encryption.SymmetricCPA
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List.ZipWith
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Nonce-based counter mode and Theorem 5.6

Deterministic nonce-based counter mode ([BonehShoup2023], Section 5.5.2, pp. 203–204):
`nonceStreamCipher`, scaled `nonceCTRCipher` (`x := N · 2 ^ (n - s)`), exact CPA-to-PRF reduction
(`nonceCTRToPRF`, Theorem 5.6, `(5.32)`), and the 2-query counter-overlap attack on unscaled
`unscaledNonceCTRCipher`.

## Main definitions

* `Cslib.Crypto.nonceCTRCounter`, `Cslib.Crypto.nonceStreamCipher`, `Cslib.Crypto.nonceCTRCipher`,
  `Cslib.Crypto.unscaledNonceCTRCipher`: block counter and scaled/unscaled counter-mode ciphers.
* `Cslib.Crypto.nonceCTRValid`, `Cslib.Crypto.nonceCTRValidNonce`: whole-block message-pair and
  `nonceLen n`-bit nonce admissibility predicates.
* `Cslib.Crypto.nonceCTRHandler`, `Cslib.Crypto.nonceCTRSimView`, `Cslib.Crypto.nonceCTRToPRF`,
  `Cslib.Crypto.unscaledNonceCTRAdversary`: Theorem 5.6 PRF reduction and counter-overlap attack.

## Main results

* `Cslib.Crypto.length_nonceCTRCounter`, `Cslib.Crypto.lsbValue_nonceCTRCounter`,
  `Cslib.Crypto.ctrWordCounter_nonceCTRCounter_zero`, `Cslib.Crypto.correct_nonceStreamCipher`:
  counter arithmetic and decryption correctness.
* `Cslib.Crypto.advantage_cpaExperiment_nonceCTRCipher_eq_two_mul_of_keyGen`,
  `Cslib.Crypto.advantage_cpaExperiment_nonceCTRCipher_eq_two_mul`,
  `Cslib.Crypto.PseudorandomFunction.indcpa_nonceCTR`: exact `(5.32)` identity (for arbitrary key
  samplers and for `n`-bit keys) and `INDCPA`.
* `Cslib.Crypto.advantage_cpaExperiment_unscaledNonceCTRAdversary`,
  `Cslib.Crypto.not_indcpa_unscaledNonceCTRCipher`: 2-query attack on unscaled nonce-CTR.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.4.2 (pp. 189-194), Section 5.5 (Attack Game 5.3 and Definition 5.3, p. 202), and
  Section 5.5.2 (pp. 203-204).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Nonce-based counter mode -/

/-- `j`-th counter input of nonce-based counter mode at block width `n` and nonce width `s`:
`(n - s)`-bit little-endian `j` followed by `nonce` ([BonehShoup2023], §5.5.2, p. 203). -/
@[expose]
def nonceCTRCounter (n s : ℕ) (nonce : List Bool) (j : ℕ) : List Bool :=
  BitString.lowBits (n - s) j ++ nonce

/-- When `s ≤ n` and `nonce` has `s` bits, `nonceCTRCounter n s nonce j` has `n` bits. -/
@[simp]
theorem length_nonceCTRCounter {n s : ℕ} (hs : s ≤ n) {nonce : List Bool}
    (hnonce : nonce.length = s) (j : ℕ) :
    (nonceCTRCounter n s nonce j).length = n := by
  simp only [nonceCTRCounter, List.length_append, BitString.length_lowBits, hnonce]
  omega

/-- Little-endian numeric value of `nonceCTRCounter n s nonce j` for `j < 2 ^ (n - s)`
(`x = N · 2 ^ (n - s) + j`). -/
theorem lsbValue_nonceCTRCounter {n s : ℕ} (nonce : List Bool) {j : ℕ} (hj : j < 2 ^ (n - s)) :
    BitString.lsbValue (nonceCTRCounter n s nonce j) =
      BitString.lsbValue nonce * 2 ^ (n - s) + j := by
  rw [nonceCTRCounter, BitString.lsbValue_append, BitString.length_lowBits,
    BitString.lsbValue_lowBits hj]
  ring

/-- Advancing `ctrWordCounter n` from `nonceCTRCounter n s nonce 0` by `j < 2 ^ (n - s)` yields
`nonceCTRCounter n s nonce j`. -/
theorem ctrWordCounter_nonceCTRCounter_zero {n s : ℕ} (hs : s ≤ n) {nonce : List Bool}
    (hnonce : nonce.length = s) {j : ℕ} (hj : j < 2 ^ (n - s)) :
    ctrWordCounter n (nonceCTRCounter n s nonce 0) j = nonceCTRCounter n s nonce j := by
  rw [ctrWordCounter, lsbValue_nonceCTRCounter nonce (Nat.two_pow_pos (n - s)), add_zero,
    ← lsbValue_nonceCTRCounter nonce hj]
  simpa only [length_nonceCTRCounter hs hnonce j] using
    BitString.lowBits_lsbValue (nonceCTRCounter n s nonce j)

private def xorWithStream (msg stream : List Bool) : List Bool :=
  List.zipWith Bool.xor msg
    (stream.take msg.length ++ List.replicate (msg.length - stream.length) false)

private theorem length_xorWithStream (msg stream : List Bool) :
    (xorWithStream msg stream).length = msg.length := by
  simp only [xorWithStream, List.length_zipWith, List.length_append, List.length_take,
    List.length_replicate]
  omega

private theorem xorWithStream_self (msg stream : List Bool) :
    xorWithStream (xorWithStream msg stream) stream = msg := by
  nth_rw 1 [xorWithStream]
  rw [length_xorWithStream, xorWithStream]
  exact BitString.zipWith_xor_self_right msg _ (by
    simp
    omega)

private theorem xorWithStream_eq_zipWith {msg stream : List Bool} (h : stream.length = msg.length) :
    xorWithStream msg stream = List.zipWith Bool.xor msg stream := by
  rw [xorWithStream, List.take_of_length_le h.le, h, Nat.sub_self, List.replicate_zero,
    List.append_nil]

private theorem div_ceil_eq_div_of_mod_eq_zero {m n : ℕ} (h : m % n = 0) :
    (m + n - 1) / n = m / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    rw [Nat.add_sub_assoc hn, Nat.mul_add_div hn, Nat.mul_div_right _ hn,
      Nat.div_eq_of_lt (Nat.sub_lt hn Nat.one_pos), add_zero]

/-- Deterministic nonce-based counter-mode stream cipher under initial-counter map `toIV`. -/
@[expose]
def nonceStreamCipher (family : List Bool → List Bool → List Bool) (n : ℕ)
    (toIV : List Bool → List Bool) :
    NonceCipher (List Bool) (List Bool) Unit (List Bool) (List Bool) :=
  let mask (k w nonce : List Bool) : List Bool :=
    let stream := ctrWordKeystream family n k (toIV nonce) ((w.length + n - 1) / n)
    List.zipWith Bool.xor w
      (stream.take w.length ++ List.replicate (w.length - stream.length) false)
  { encrypt := fun k m _ nonce => mask k m nonce
    decrypt := fun k c _ nonce => some (mask k c nonce) }

private theorem nonceStreamCipher_encrypt_eq (family : List Bool → List Bool → List Bool)
    (n : ℕ) (toIV : List Bool → List Bool) (k m nonce : List Bool) :
    (nonceStreamCipher family n toIV).encrypt k m () nonce =
      xorWithStream m
        (ctrWordKeystream family n k (toIV nonce) ((m.length + n - 1) / n)) := rfl

/-- Decryption inverts encryption for `nonceStreamCipher` on all keys, messages, and nonces. -/
theorem correct_nonceStreamCipher (family : List Bool → List Bool → List Bool) (n : ℕ)
    (toIV : List Bool → List Bool) :
    (nonceStreamCipher family n toIV).Correct := fun k m ⟨⟩ nonce => by
  change some (xorWithStream ((nonceStreamCipher family n toIV).encrypt k m () nonce)
      (ctrWordKeystream family n k (toIV nonce)
        ((((nonceStreamCipher family n toIV).encrypt k m () nonce).length + n - 1) / n))) =
      some m
  rw [nonceStreamCipher_encrypt_eq, length_xorWithStream, xorWithStream_self]

/-- Deterministic nonce-based counter-mode cipher ([BonehShoup2023], §5.5.2, p. 203) under
`nonce ↦ nonceCTRCounter n s nonce 0`. -/
@[expose]
def nonceCTRCipher (family : List Bool → List Bool → List Bool) (n s : ℕ) :
    NonceCipher (List Bool) (List Bool) Unit (List Bool) (List Bool) :=
  nonceStreamCipher family n (fun nonce => nonceCTRCounter n s nonce 0)

/-- Whole-block message-pair predicate with block count `≤ 2 ^ (n - nonceLen n)`. -/
@[expose]
def nonceCTRValid (nonceLen : ℕ → ℕ) (n : ℕ) (m₀ m₁ : List Bool) : Bool :=
  blockPairValid n m₀ m₁ && decide (m₀.length / n ≤ 2 ^ (n - nonceLen n))

/-- Valid nonce predicate for nonce-based counter mode: `nonce` has `nonceLen n` bits. -/
@[expose]
def nonceCTRValidNonce (nonceLen : ℕ → ℕ) (n : ℕ) (nonce : List Bool) : Bool :=
  nonce.length == nonceLen n

/-! ### Efficiency of the honest algorithms -/

/-- Nonce-based counter-mode encryption is computable in polynomial time on `(n, k, msg, nonce)`. -/
theorem computableInPolyTime_encrypt_nonceCTRCipher {family : List Bool → List Bool → List Bool}
    {nonceLen : ℕ → ℕ}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hnonceLen : ComputableInPolyTime nonceLen encUnary encUnary) :
    ComputableInPolyTime
      (fun ((n, k, msg, nonce) : ℕ × List Bool × List Bool × List Bool) =>
        (nonceCTRCipher family n (nonceLen n)).encrypt k msg () nonce)
      (encKeyedInput (encProd encBits encBits)) encBits := by
  simp only [nonceCTRCipher, nonceStreamCipher_encrypt_eq]
  have _ : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool =>
        ctrWordKeystream family p.1 p.2.1 (nonceCTRCounter p.1 (nonceLen p.1) p.2.2.2 0)
          ((p.2.2.1.length + p.1 - 1) / p.1))
      (encKeyedInput (encProd encBits encBits)) encBits :=
    computableInPolyTime_ctrWordKeystream hpoly (by realize_ppt) (by realize_ppt)
      (by realize_ppt [nonceCTRCounter]) (by realize_ppt)
  realize_ppt [xorWithStream]

/-- Nonce-based counter-mode decryption is computable in polynomial time on `(n, k, ct, nonce)`. -/
theorem computableInPolyTime_decrypt_nonceCTRCipher {family : List Bool → List Bool → List Bool}
    {nonceLen : ℕ → ℕ}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hnonceLen : ComputableInPolyTime nonceLen encUnary encUnary) :
    ComputableInPolyTime
      (fun ((n, k, ct, nonce) : ℕ × List Bool × List Bool × List Bool) =>
        (nonceCTRCipher family n (nonceLen n)).decrypt k ct () nonce)
      (encKeyedInput (encProd encBits encBits)) (encSilentOption encBits) :=
  (ComputableInPolyTime.optionSome encBits).comp
    (computableInPolyTime_encrypt_nonceCTRCipher hpoly hnonceLen)

private theorem computableInPolyTime_nonceCTRValid {nonceLen : ℕ → ℕ}
    (hnonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {m₀ m₁ : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm₀ : ComputableInPolyTime m₀ input encBits)
    (hm₁ : ComputableInPolyTime m₁ input encBits) :
    ComputableInPolyTime (fun a => nonceCTRValid nonceLen (n a) (m₀ a) (m₁ a)) input encBool := by
  have heq : (fun a => nonceCTRValid nonceLen (n a) (m₀ a) (m₁ a)) = fun a =>
      blockPairValid (n a) (m₀ a) (m₁ a) &&
        decide (Nat.clog 2 ((m₀ a).length / n a) ≤ n a - nonceLen (n a)) :=
    funext fun a => by simp only [nonceCTRValid, Nat.clog_le_iff_le_pow Nat.one_lt_two]
  have _ := ComputableInPolyTime.unary_clog_const 2
  rw [heq]
  realize_ppt [blockPairValid]

/-! ### The PRF reduction for Theorem 5.6 -/

/-- Stateful CPA function-oracle handler for Theorem 5.6 under challenge bit `b`. -/
@[expose]
def nonceCTRHandler (nonceLen : ℕ → ℕ) (n : ℕ) (b : Bool)
    (request : Unit × List Bool) :
    StateT (Bool × List (List Bool)) (FunctionOracleComp Unit) (List Bool)
  | (ok, seen) =>
    match NonceCipher.unitCPACodec.decodeQuery request with
    | none => pure ([], (ok, seen))
    | some (pair, _, nonce) =>
      if ok && nonceCTRValid nonceLen n pair.msg₀ pair.msg₁ &&
          nonceCTRValidNonce nonceLen n nonce && decide (nonce ∉ seen) then
        let msg := pair.select b
        (fun stream =>
          (true :: List.zipWith Bool.xor msg
              (stream.take msg.length ++ List.replicate (msg.length - stream.length) false),
            (true, nonce :: seen))) <$>
          ctrKeystreamQueries n (nonceCTRCounter n (nonceLen n) nonce 0) (pair.msg₀.length / n)
      else
        pure ([], (false, seen))

/-- Simulated CPA view of `adversary` under challenge bit `b` using `nonceCTRHandler`. -/
@[expose]
noncomputable def nonceCTRSimView (nonceLen : ℕ → ℕ) (adversary : OracleDistinguisher)
    (b : Bool) : OracleDistinguisher :=
  fun n _ => do
    let (guess, ok, _) ←
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (nonceCTRHandler nonceLen n b))
        (adversary n [])).run (true, [])
    return (ok && guess)

/-- Single-distinguisher PRF wrapper for nonce-based counter mode ([BonehShoup2023], Theorem 5.6,
pp. 203–204): sample a uniform bit `b`, simulate the CPA challenger via `nonceCTRSimView`, and
return `ok && guess == b`. -/
@[expose]
noncomputable def nonceCTRToPRF (nonceLen : ℕ → ℕ) (adversary : OracleDistinguisher) :
    OracleDistinguisher :=
  fun n aux => do
    let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
    (· == b) <$> nonceCTRSimView nonceLen adversary b n aux

private theorem nonceCTRHandler_eq_ite (nonceLen : ℕ → ℕ) (n : ℕ) (b : Bool)
    (request : Unit × List Bool) (state : Bool × List (List Bool)) :
    nonceCTRHandler nonceLen n b request state =
      let m₀ := undelimit request.2
      let rest := dropDelimited request.2
      let m₁ := undelimit rest
      let nonce := dropDelimited rest
      if delimit m₀ ++ delimit m₁ ++ nonce == request.2 then
        if state.1 && nonceCTRValid nonceLen n m₀ m₁ &&
            nonceCTRValidNonce nonceLen n nonce && decide (nonce ∉ state.2) then
          (fun stream =>
            (true :: xorWithStream ((MessagePair.mk m₀ m₁).select b) stream,
              (true, nonce :: state.2))) <$>
            ctrKeystreamQueries n (nonceCTRCounter n (nonceLen n) nonce 0) (m₀.length / n)
        else pure ([], (false, state.2))
      else pure ([], state) := by
  rcases state with ⟨ok, seen⟩
  rcases request with ⟨⟨⟩, word⟩
  unfold nonceCTRHandler
  dsimp only
  cases hdec : NonceCipher.unitCPACodec.decodeQuery ((), word) with
  | none =>
    have hfalse : (delimit (undelimit word) ++ delimit (undelimit (dropDelimited word)) ++
        dropDelimited (dropDelimited word) == word) = false :=
      beq_eq_false_iff_ne.mpr fun heq => nomatch hdec.symm.trans
        ((NonceCipher.unitCPACodec.decodeQuery_eq_some_iff ((), word)
          (⟨undelimit word, undelimit (dropDelimited word)⟩, (),
            dropDelimited (dropDelimited word))).mpr
          (Prod.ext rfl (by simpa [NonceCipher.unitCPACodec, List.append_assoc] using heq)))
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  | some q =>
    rcases q with ⟨⟨m₀, m₁⟩, ⟨⟩, nonce⟩
    have hword : delimit m₀ ++ (delimit m₁ ++ nonce) = word := by
      simpa [NonceCipher.unitCPACodec, List.append_assoc] using congrArg Prod.snd
        ((NonceCipher.unitCPACodec.decodeQuery_eq_some_iff ((), word) (⟨m₀, m₁⟩, (), nonce)).mp
          hdec)
    rw [← hword]
    simp only [undelimit_delimit_append, dropDelimited_delimit_append, List.append_assoc,
      beq_self_eq_true, ↓reduceIte]
    rfl

private structure HandlerCall where
  caller : ℕ × Bool
  request : Unit × List Bool
  state : Bool × List (List Bool)

private enc_structure encHandlerCallNonceCTR : HandlerCall where
  caller : (encProd encUnary encBool),
  request : (encProd (encFinEnum Unit) encBits),
  state : (encProd encBool (encList encBits))

private theorem isOraclePPTOn_nonceCTRHandler {nonceLen : ℕ → ℕ}
    (hnonceLen : ComputableInPolyTime nonceLen encUnary encUnary) :
    IsOraclePPTOn encHandlerCallNonceCTR (encProd encBits (encProd encBool (encList encBits)))
      (fun x : HandlerCall =>
        nonceCTRHandler nonceLen x.caller.1 x.caller.2 x.request x.state) := by
  simp_rw [nonceCTRHandler_eq_ite]
  have _ := computableInPolyTime_nonceCTRValid hnonceLen (input := encHandlerCallNonceCTR)
    (n := fun x : HandlerCall => x.caller.1) (m₀ := fun x => undelimit x.request.2)
    (m₁ := fun x => undelimit (dropDelimited x.request.2))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have _ : IsOraclePPTOn encHandlerCallNonceCTR encBits (fun x : HandlerCall =>
      ctrKeystreamQueries x.caller.1
        (nonceCTRCounter x.caller.1 (nonceLen x.caller.1)
          (dropDelimited (dropDelimited x.request.2)) 0)
        ((undelimit x.request.2).length / x.caller.1)) :=
    isOraclePPTOn_ctrKeystreamQueries (by realize_ppt) (by realize_ppt [nonceCTRCounter])
      (by realize_ppt)
  simp only [MessagePair.select, Bool.cond_eq_ite]
  realize_ppt [nonceCTRValidNonce, xorWithStream]

private def nonceCTRBlockCost (n : ℕ) (request : Unit × List Bool) : ℕ :=
  match NonceCipher.unitCPACodec.decodeQuery request with
  | none => 0
  | some (pair, _, _) => pair.msg₀.length / n

/-- **Query count of the reduction:** `Q` CPA queries of at most `B` blocks each induce at most
`Q * B` PRF queries. -/
theorem isQueryBounded_nonceCTRToPRF (nonceLen : ℕ → ℕ) (aux : List Bool)
    {adversary : OracleDistinguisher} {n Q B : ℕ}
    (hq : (adversary n []).IsQueryBounded Q)
    (hblocks : (adversary n []).QueriesSatisfy fun request => ∀ pair d nonce,
      NonceCipher.unitCPACodec.decodeQuery request = some (pair, d, nonce) →
        pair.msg₀.length / n ≤ B) :
    (nonceCTRToPRF nonceLen adversary n aux).IsQueryBounded (Q * B) := by
  have hhandler (b : Bool) (request : Unit × List Bool) (s : Bool × List (List Bool)) :
      ((nonceCTRHandler nonceLen n b request).run s).IsQueryBounded
        (nonceCTRBlockCost n request) := by
    dsimp only [nonceCTRHandler, StateT.run]
    cases hdec : NonceCipher.unitCPACodec.decodeQuery request with
    | none => exact .pure _ _
    | some dec =>
      rcases dec with ⟨pair, ⟨⟩, nonce⟩
      simp only [nonceCTRBlockCost, hdec]
      split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (isQueryBounded_ctrKeystreamQueries n _ _)
      · exact .pure _ _
  have hview (b : Bool) : (nonceCTRSimView nonceLen adversary b n aux).IsQueryBounded (Q * B) :=
    (ProbOracleComp.IsCostBounded.run_interpret (cost := nonceCTRBlockCost n) (hhandler b)
      (hq.mul_of_le_of_queriesSatisfy hblocks fun q hq' => by
        cases q with
        | inl _ => exact Nat.zero_le _
        | inr req =>
          cases hdec : NonceCipher.unitCPACodec.decodeQuery req with
          | none => simp [nonceCTRBlockCost, hdec]
          | some dec =>
            rcases dec with ⟨pair, d, nonce⟩
            simpa [nonceCTRBlockCost, hdec] using hq' pair d nonce hdec) (true, [])).bind_pure
  dsimp only [nonceCTRToPRF]
  refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨Nat.zero_le _, fun b => ?_⟩
  simp only [Sum.elim_inl, Nat.sub_zero]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hview _)

/-- **Efficiency of the Theorem 5.6 reduction:** `nonceCTRToPRF` preserves `IsOraclePPT`. -/
theorem isOraclePPT_nonceCTRToPRF {nonceLen : ℕ → ℕ} {adversary : OracleDistinguisher}
    (hnonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (nonceCTRToPRF nonceLen adversary) := by
  have hhandler := (isOraclePPTOn_nonceCTRHandler hnonceLen).preprocess
    (input := encHandlerCall (encProd encUnary encBool) (encFinEnum Unit)
      (encProd encBool (encList encBits)))
    (prepare := fun x => (⟨x.1, x.2.1, x.2.2⟩ : HandlerCall)) (by realize_ppt [encHandlerCall])
  have hrun : IsOraclePPTOn (encProd encUnary encBool)
      (encProd encBool (encProd encBool (encList encBits)))
      (fun cb : ℕ × Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (nonceCTRHandler nonceLen cb.1 cb.2))
          (adversary cb.1 [])).run (true, [])) := by
    apply hadversary.run_interpret_preprocess_open
      (prepare := fun cb : ℕ × Bool => (cb.1, ([] : List Bool)))
      (initial := fun _ => (true, ([] : List (List Bool))))
      (resources := fun _ word => 2 * word.length + 2)
      (by realize_ppt) hhandler (ComputableInPolyTime.const _)
      (fun _ _ => True) (fun _ => trivial) (by realize_ppt)
    intro cb ⟨⟨⟩, word⟩ ⟨ok, seen⟩ _ result hresult
    unfold nonceCTRHandler at hresult
    cases hdec : NonceCipher.unitCPACodec.decodeQuery ((), word) with
    | none =>
      simp only [hdec] at hresult
      rw [OracleComp.eq_of_mem_supportWith_pure hresult]
      exact ⟨trivial, by simp, by
        dsimp only
        omega⟩
    | some q =>
      rcases q with ⟨⟨m₀, m₁⟩, ⟨⟩, nonce⟩
      have hword : delimit m₀ ++ delimit m₁ ++ nonce = word :=
        congrArg Prod.snd ((NonceCipher.unitCPACodec.decodeQuery_eq_some_iff ((), word) _).mp hdec)
      have hlen : 2 * m₀.length + 2 * m₁.length + nonce.length + 2 = word.length := by
        simp [← hword, length_delimit]
        omega
      simp only [hdec] at hresult
      split_ifs at hresult
      · obtain ⟨stream, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
        have hselLen : ((MessagePair.mk m₀ m₁).select cb.2).length ≤ m₀.length + m₁.length := by
          cases cb.2 <;> simp [MessagePair.select]
        refine ⟨trivial, by
          simp only [List.length_cons, List.length_zipWith, List.length_append, List.length_take,
            List.length_replicate]
          omega, by enc_len [List.length_singleton]⟩
      · rw [OracleComp.eq_of_mem_supportWith_pure hresult]
        exact ⟨trivial, by simp, by enc_len [List.length_singleton]⟩
  have _ := hrun.preprocess (input := encProd (encProd encUnary encBits) encBool)
    (prepare := fun ((n, _), b) => (n, b)) (by realize_ppt)
  realize_ppt [nonceCTRToPRF, nonceCTRSimView]

/-! ### Real and ideal PRF worlds and Theorem 5.6 -/

private theorem eval_prfRealGame_nonceCTRSimView_of_keyGen
    {family : List Bool → List Bool → List Bool} {sampleKey : ProbComp (List Bool)}
    {nonceLen : ℕ → ℕ} {n : ℕ}
    (hlen : ∀ k ∈ (ProbComp.eval sampleKey).support, ∀ query, query.length = n →
      (family k query).length = n)
    (adversary : OracleDistinguisher) (b : Bool) :
    ProbComp.eval (do
      let k ← sampleKey
      (nonceCTRSimView nonceLen adversary b n []).run fun req =>
        pure (prfOracle family n k req.2)) =
      ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        sampleKey (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) b) := by
  rw [NonceCipher.eval_cpaExperiment]
  simp only [nonceCTRSimView, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hks (iv : List Bool) (blocks : ℕ) :
      (ctrKeystreamQueries n iv blocks).run (fun req => pure (prfOracle family n k req.2)) =
        pure (ctrWordKeystream family n k iv blocks) := by
    rw [run_ctrKeystreamQueries_of_length (fun x hx => by
      rw [prfOracle, ite_eq_left hx, hlen k hk x hx])]
    simp [ctrWordKeystream, prfOracle]
  rw [NonceCipher.unitCPACodec.runWith_adapt, ← PMF.bind_pure_comp]
  congr 2
  funext request ⟨ok, seen⟩
  have hrun := ProbOracleComp.eval_run_eq_evalWith
    (oracle := fun req : Unit × List Bool => pure (prfOracle family n k req.2))
    ((nonceCTRHandler nonceLen n b request).run (ok, seen))
  simp only [ProbComp.eval_pure] at hrun
  rw [← hrun]
  dsimp only [StateT.run]
  unfold nonceCTRHandler OracleCodec.functionOracle NonceCipher.cpaOracle
  cases hdec : NonceCipher.unitCPACodec.decodeQuery request with
  | none =>
    rw [ProbOracleComp.run_pure, ProbComp.eval_pure]
    rfl
  | some q =>
    rcases q with ⟨pair, ⟨⟩, nonce⟩
    dsimp only
    by_cases hcond : (ok && nonceCTRValid nonceLen n pair.msg₀ pair.msg₁ &&
        nonceCTRValidNonce nonceLen n nonce && decide (nonce ∉ seen)) = true
    · rw [ite_eq_left hcond, ProbOracleComp.run_map, hks, map_pure, ProbComp.eval_pure]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hpair := hcond.1.1.2
      simp only [nonceCTRValid, blockPairValid, Bool.and_eq_true, beq_iff_eq] at hpair
      have hselDiv : ((pair.select b).length + n - 1) / n = pair.msg₀.length / n := by
        cases b <;>
          simp [MessagePair.select, ← hpair.1.1, div_ceil_eq_div_of_mod_eq_zero hpair.1.2]
      simp [Functor.map, StateT.map, hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2,
        NonceCipher.unitCPACodec, nonceCTRCipher, nonceStreamCipher_encrypt_eq, xorWithStream,
        hselDiv]
    · rw [ite_eq_right hcond, ProbOracleComp.run_pure, ProbComp.eval_pure]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp [Functor.map, StateT.map, hcond, NonceCipher.unitCPACodec]

private noncomputable def nonceCTRIdealOracle (nonceLen : ℕ → ℕ) (n : ℕ)
    (request : Unit × List Bool) : StateT (Bool × List (List Bool)) PMF (List Bool)
  | (ok, seen) =>
    match NonceCipher.unitCPACodec.decodeQuery request with
    | none => PMF.pure ([], (ok, seen))
    | some (pair, _, nonce) =>
      if ok && nonceCTRValid nonceLen n pair.msg₀ pair.msg₁ &&
          nonceCTRValidNonce nonceLen n nonce && decide (nonce ∉ seen) then
        (BitString.uniformList pair.msg₀.length).map fun ct => (true :: ct, (true, nonce :: seen))
      else PMF.pure ([], (false, seen))

private theorem uniformList_map_xorWithStream (msg : List Bool) :
    (BitString.uniformList msg.length).map (xorWithStream msg) =
      BitString.uniformList msg.length := by
  have hcomm (stream : List Bool) :
      List.zipWith Bool.xor msg stream = List.zipWith Bool.xor stream msg :=
    List.ext_getElem (by simp [Nat.min_comm]) fun _ _ _ => by simp [Bool.xor_comm]
  refine (PMF.map_congr_on_support _ _ (fun stream => List.zipWith Bool.xor stream msg)
    fun stream hs => (xorWithStream_eq_zipWith
      (BitString.length_of_mem_support_uniformList hs)).trans (hcomm stream)).trans
    (BitString.uniformList_map_zipWith_xor msg)

section LazyCTR

private abbrev LazyCache (n : ℕ) := RandomOracle.Cache (fun _ : BitString n => BitString n)

private theorem lazyRandomFunctionOracle_of_none {n : ℕ} {query : List Bool} (hq : query.length = n)
    {cache : LazyCache n} (hnone : cache (BitString.ofList n query) = none) :
    lazyRandomFunctionOracle n n query cache =
      (PMF.uniformOfFintype (BitString n)).map fun y =>
        (List.ofFn y, Function.update cache (BitString.ofList n query) (some y)) := by
  classical
  simp only [lazyRandomFunctionOracle, randomFunctionQuery, ite_eq_left hq,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    RandomOracle.answer_of_none _ _ _ hnone, PMF.map_comp]
  rfl

private theorem runWith_ctrKeystreamQueries_lazy {n s : ℕ} (hs : s ≤ n)
    {nonce : List Bool} (hnonce : nonce.length = s) {seen : List (List Bool)}
    (hfresh : nonce ∉ seen) {blocks : ℕ} (hblocks : blocks ≤ 2 ^ (n - s)) {cache : LazyCache n}
    (hcache : ∀ x : BitString n, cache x ≠ none → (List.ofFn x).drop (n - s) ∈ seen) :
    let run := ProbOracleComp.runWith (fun req => lazyRandomFunctionOracle n n req.2)
      (ctrKeystreamQueries n (nonceCTRCounter n s nonce 0) blocks) cache
    (∀ res ∈ run.support,
      ∀ x : BitString n, res.2 x ≠ none → (List.ofFn x).drop (n - s) ∈ nonce :: seen) ∧
      run.map Prod.fst = BitString.uniformList (blocks * n) := by
  classical
  have hloop : ∀ k ≤ blocks,
      let runK := ProbOracleComp.runWith (fun req => lazyRandomFunctionOracle n n req.2)
        (OracleComp.iterate k (ctrKeystreamStep n (nonceCTRCounter n s nonce 0)) (0, [])) cache
      (∀ res ∈ runK.support, res.1.1 = k ∧ res.1.2.length = k * n ∧
        ∀ x : BitString n, res.2 x ≠ none →
          (List.ofFn x).drop (n - s) ∈ seen ∨
            ((List.ofFn x).drop (n - s) = nonce ∧
              BitString.lsbValue ((List.ofFn x).take (n - s)) < k)) ∧
        runK.map (fun res => res.1.2) = BitString.uniformList (k * n) := by
    intro k hk
    induction k with
    | zero =>
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
        zero_mul, BitString.uniformList_zero, PMF.pure_map, and_true]
      rintro _ rfl
      exact ⟨rfl, rfl, fun x hx => Or.inl (hcache x hx)⟩
    | succ k ih =>
      obtain ⟨hsupp, hlaw⟩ := ih (Nat.le_of_succ_le hk)
      have hkPow : k < 2 ^ (n - s) := lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans hblocks)
      let xk := BitString.ofList n (nonceCTRCounter n s nonce k)
      have hxkOfFn : List.ofFn xk = BitString.lowBits (n - s) k ++ nonce :=
        BitString.ofFn_ofList (length_nonceCTRCounter hs hnonce k)
      have hxkDrop : (List.ofFn xk).drop (n - s) = nonce :=
        hxkOfFn ▸ List.drop_left' (BitString.length_lowBits (n - s) k)
      have hxkTake : BitString.lsbValue ((List.ofFn xk).take (n - s)) = k := by
        rw [hxkOfFn, List.take_left' (BitString.length_lowBits (n - s) k),
          BitString.lsbValue_lowBits hkPow]
      have hstep {mid} (hmid : mid ∈ (ProbOracleComp.runWith
          (fun req => lazyRandomFunctionOracle n n req.2)
          (OracleComp.iterate k (ctrKeystreamStep n (nonceCTRCounter n s nonce 0)) (0, []))
          cache).support) :
          ProbOracleComp.runWith (fun req => lazyRandomFunctionOracle n n req.2)
            (ctrKeystreamStep n (nonceCTRCounter n s nonce 0) mid.1) mid.2 =
          (PMF.uniformOfFintype (BitString n)).map fun y =>
            ((k + 1, mid.1.2 ++ List.ofFn y), Function.update mid.2 xk (some y)) := by
        obtain ⟨hidx, _, hmidCache⟩ := hsupp _ hmid
        have hnone : mid.2 xk = none := by
          by_contra hne
          rcases hmidCache xk hne with hmem | ⟨_, hlt⟩
          · exact hfresh (hxkDrop ▸ hmem)
          · exact Nat.lt_irrefl k (hxkTake ▸ hlt)
        simp only [ctrKeystreamStep, hidx, ctrWordCounter_nonceCTRCounter_zero hs hnonce hkPow,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          lazyRandomFunctionOracle_of_none (length_nonceCTRCounter hs hnonce k) hnone,
          PMF.map_comp, Function.comp_def]
        exact congrArg ((PMF.uniformOfFintype (BitString n)).map ·) (funext fun y => by
          simp [Prod.map, List.take_of_length_le (List.length_ofFn (f := y)).le, xk])
      dsimp only
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind]
      refine ⟨fun res hres => ?_, ?_⟩
      · obtain ⟨mid, hmid, hresMid⟩ := (PMF.mem_support_bind_iff _ _ _).mp hres
        rw [hstep hmid, PMF.mem_support_map_iff] at hresMid
        obtain ⟨y, -, rfl⟩ := hresMid
        obtain ⟨_, hstreamLen, hmidCache⟩ := hsupp mid hmid
        refine ⟨rfl, by simp [hstreamLen, Nat.succ_mul], fun x hx => ?_⟩
        dsimp only at hx
        by_cases hxx : x = xk
        · exact hxx ▸ Or.inr ⟨hxkDrop, hxkTake ▸ Nat.lt_succ_self k⟩
        · rw [Function.update_of_ne hxx] at hx
          exact (hmidCache x hx).imp_right fun ⟨hd, hlt⟩ => ⟨hd, Nat.lt_succ_of_lt hlt⟩
      · rw [PMF.map_bind, Nat.succ_mul, BitString.uniformList_add, ← hlaw, PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun mid hmid => ?_
        rw [Function.comp_apply, hstep hmid]
        simp [BitString.uniformList, PMF.map_comp, Function.comp_def]
  obtain ⟨hsupp, hlaw⟩ := hloop blocks le_rfl
  dsimp only [ctrKeystreamQueries]
  rw [ProbOracleComp.runWith_map]
  refine ⟨fun res hres x hx => ?_, by
    simpa only [PMF.map_comp, Function.comp_def, Prod.map] using hlaw⟩
  obtain ⟨mid, hmid, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres
  exact ((hsupp mid hmid).2.2 x hx).elim (List.mem_cons_of_mem _) fun ⟨hd, _⟩ =>
    hd ▸ List.mem_cons_self

private theorem eval_prfIdealGame_nonceCTRSimView {nonceLen : ℕ → ℕ} {n : ℕ} (hs : nonceLen n ≤ n)
    (adversary : OracleDistinguisher) (b : Bool) :
    ProbComp.eval (prfIdealGame id id (nonceCTRSimView nonceLen adversary b) n) =
      (ProbOracleComp.runWith (nonceCTRIdealOracle nonceLen n) (adversary n []) (true, [])).map
        fun (guess, ok, _) => ok && guess := by
  classical
  rw [prfIdealGame_eq_lazy]
  simp only [id_eq, nonceCTRSimView, runWith_norm, pmf_norm]
  let inv (state : (Bool × List (List Bool)) × LazyCache n) : Prop :=
    ∀ x : BitString n, state.2 x ≠ none → (List.ofFn x).drop (n - nonceLen n) ∈ state.1.2
  let jointOracle : Unit × List Bool →
      StateT ((Bool × List (List Bool)) × LazyCache n) PMF (List Bool) :=
    fun q state =>
      (ProbOracleComp.runWith (fun req => lazyRandomFunctionOracle n n req.2)
        ((nonceCTRHandler nonceLen n b q).run state.1) state.2).map
        fun ⟨⟨a, s'⟩, c'⟩ => (a, s', c')
  have hstep : ∀ q state, inv state →
      (∀ a state', (a, state') ∈ (jointOracle q state).support → inv state') ∧
      (jointOracle q state).map (fun (a, state') => (a, state'.1)) =
        nonceCTRIdealOracle nonceLen n q state.1 := by
    rintro request ⟨⟨ok, seen⟩, cache⟩ hinv
    dsimp only [jointOracle, nonceCTRHandler, nonceCTRIdealOracle, StateT.run]
    cases hdec : NonceCipher.unitCPACodec.decodeQuery request with
    | none =>
      simp only [runWith_norm, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq, and_true]
      exact fun _ _ h => h.2.symm ▸ hinv
    | some q =>
      rcases q with ⟨pair, ⟨⟩, nonce⟩
      dsimp only
      split_ifs with hcond
      · simp only [Bool.and_eq_true, nonceCTRValid, blockPairValid, nonceCTRValidNonce,
          beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨_, ⟨hlenPair, hmod⟩, hblocks⟩, hnonceLen⟩, hfresh⟩
        obtain ⟨hsuppKs, hlawKs⟩ :=
          runWith_ctrKeystreamQueries_lazy hs hnonceLen hfresh hblocks hinv
        have hselLen : (pair.select b).length = pair.msg₀.length := by
          cases b <;> simp [MessagePair.select, hlenPair]
        have hmulBlocks := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
        simp only [runWith_norm, pmf_norm, Function.comp_def, Prod.map, id_eq]
        refine ⟨fun _ _ hmem => ?_, ?_⟩
        · obtain ⟨ksRes, hksRes, ⟨⟩⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
          exact hsuppKs ksRes hksRes
        · rw [← hselLen, ← uniformList_map_xorWithStream (pair.select b), PMF.map_comp]
          simpa only [PMF.map_comp, Function.comp_def, hmulBlocks, hselLen, xorWithStream] using
            congrArg (PMF.map fun s =>
              (true :: xorWithStream (pair.select b) s, (true, nonce :: seen))) hlawKs
      · simp only [runWith_norm, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq, and_true]
        exact fun _ _ h => h.2.symm ▸ hinv
  have hsim := ProbOracleComp.runWith_map_state_of_invariant jointOracle
    (nonceCTRIdealOracle nonceLen n) Prod.fst inv (fun q s hs => (hstep q s hs).1)
    (fun q s hs => (hstep q s hs).2) (adversary n []) ((true, []), fun _ => none)
    (fun _ hx => (hx rfl).elim)
  exact (PMF.bind_pure_comp _ _).trans (by
    simpa only [PMF.map_comp, Function.comp_def, jointOracle] using
      congrArg (PMF.map fun (guess, ok, _) => ok && guess) hsim)

end LazyCTR

private theorem eval_prfGame_nonceCTRToPRF_eq_bind {nonceLen : ℕ → ℕ}
    (adversary : OracleDistinguisher) (n : ℕ) {α : Type} (setup : ProbComp α)
    (oracleOf : α → Unit × List Bool → List Bool) :
    ProbComp.eval (do
      let x ← setup
      (nonceCTRToPRF nonceLen adversary n []).run fun req => pure (oracleOf x req)) =
    (PMF.uniformOfFintype Bool).bind fun b =>
      (ProbComp.eval (do
        let x ← setup
        (nonceCTRSimView nonceLen adversary b n []).run fun req => pure (oracleOf x req))).map
        (· == b) := by
  simp only [nonceCTRToPRF, ProbComp.eval_uniform, runWith_norm, pmf_norm]
  rw [PMF.bind_comm]

/-- In the ideal PRF world, `nonceCTRToPRF` outputs a uniform bit whenever `nonceLen n ≤ n`. -/
theorem eval_prfIdealGame_nonceCTRToPRF {nonceLen : ℕ → ℕ} {n : ℕ} (hs : nonceLen n ≤ n)
    (adversary : OracleDistinguisher) :
    ProbComp.eval (prfIdealGame id id (nonceCTRToPRF nonceLen adversary) n) =
      PMF.uniformOfFintype Bool := by
  rw [prfIdealGame, eval_prfGame_nonceCTRToPRF_eq_bind]
  refine (congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun b => ?_)).trans
    (Game.uniform_bool_bind_map_beq_const
      ((ProbOracleComp.runWith (nonceCTRIdealOracle nonceLen n)
        (adversary n []) (true, [])).map fun (guess, ok, _) => ok && guess))
  exact congrArg (PMF.map (· == b)) (eval_prfIdealGame_nonceCTRSimView hs adversary b)

/-- In the real PRF world for an arbitrary key sampler `sampleKey`, `nonceCTRToPRF` outputs
`true` with `adversary`'s bit-guessing law whenever every supported key maps `n`-bit inputs to
`n`-bit outputs. -/
theorem eval_prfRealGame_nonceCTRToPRF_of_keyGen
    {family : List Bool → List Bool → List Bool} {sampleKey : ProbComp (List Bool)}
    {nonceLen : ℕ → ℕ} {n : ℕ}
    (hlen : ∀ k ∈ (ProbComp.eval sampleKey).support, ∀ query, query.length = n →
      (family k query).length = n)
    (adversary : OracleDistinguisher) :
    ProbComp.eval (do
      let k ← sampleKey
      (nonceCTRToPRF nonceLen adversary n []).run fun req =>
        pure (prfOracle family n k req.2)) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
          sampleKey (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
          (NonceCipher.unitCPACodec.adapt (adversary n [])) b)).map (· == b) := by
  rw [eval_prfGame_nonceCTRToPRF_eq_bind]
  exact congrArg _ (funext fun b =>
    congrArg (PMF.map (· == b)) (eval_prfRealGame_nonceCTRSimView_of_keyGen hlen adversary b))

/-- **Key-schedule-generalized CPA-to-PRF advantage identity for nonce-based counter mode:** for
any key sampler `sampleKey` whose supported keys map `n`-bit inputs to `n`-bit outputs, the
two-world CPA advantage of `nonceCTRCipher` equals `2` times the distinguishing advantage of
`nonceCTRToPRF` between `sampleKey`-keyed `prfOracle` and `prfIdealGame id id`. -/
theorem advantage_cpaExperiment_nonceCTRCipher_eq_two_mul_of_keyGen
    {family : List Bool → List Bool → List Bool} {sampleKey : ProbComp (List Bool)}
    {nonceLen : ℕ → ℕ} {n : ℕ}
    (hlen : ∀ k ∈ (ProbComp.eval sampleKey).support, ∀ query, query.length = n →
      (family k query).length = n)
    (hs : nonceLen n ≤ n) (adversary : OracleDistinguisher) :
    Game.advantage
      (ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        sampleKey (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) false))
      (ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        sampleKey (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) true)) =
    2 * Game.advantage
      (ProbComp.eval (do
        let k ← sampleKey
        (nonceCTRToPRF nonceLen adversary n []).run fun req =>
          pure (prfOracle family n k req.2)))
      (ProbComp.eval (prfIdealGame id id (nonceCTRToPRF nonceLen adversary) n)) := by
  rw [eval_prfRealGame_nonceCTRToPRF_of_keyGen hlen adversary,
    eval_prfIdealGame_nonceCTRToPRF hs adversary]
  exact Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq fun b =>
    ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
      sampleKey (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
      (NonceCipher.unitCPACodec.adapt (adversary n [])) b)

section NonceCTRBounds

variable {family : List Bool → List Bool → List Bool}
  (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
  {nonceLen : ℕ → ℕ} {n : ℕ}
include hlen

/-- In the real PRF world, `nonceCTRToPRF` outputs `true` with `adversary`'s bit-guessing law. -/
theorem eval_prfRealGame_nonceCTRToPRF (adversary : OracleDistinguisher) :
    ProbComp.eval (prfRealGame id family (nonceCTRToPRF nonceLen adversary) n) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
          (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
          (NonceCipher.unitCPACodec.adapt (adversary n [])) b)).map (· == b) :=
  eval_prfRealGame_nonceCTRToPRF_of_keyGen (fun k hk query hq => by
    have hkLen := BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hk)
    exact (hlen k query (hq.trans hkLen.symm)).trans hkLen) adversary

/-- **Exact CPA-to-PRF advantage identity for nonce-based counter mode** ([BonehShoup2023],
Theorem 5.6, `(5.32)`, p. 204): two-world CPA advantage equals `2` times the PRF advantage of
`nonceCTRToPRF`. -/
theorem advantage_cpaExperiment_nonceCTRCipher_eq_two_mul
    (hs : nonceLen n ≤ n) (adversary : OracleDistinguisher) :
    Game.advantage
      (ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) false))
      (ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) true)) =
    2 * Game.advantage
      (ProbComp.eval (prfRealGame id family (nonceCTRToPRF nonceLen adversary) n))
      (ProbComp.eval (prfIdealGame id id (nonceCTRToPRF nonceLen adversary) n)) :=
  advantage_cpaExperiment_nonceCTRCipher_eq_two_mul_of_keyGen (fun k hk query hq => by
    have hkLen := BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hk)
    exact (hlen k query (hq.trans hkLen.symm)).trans hkLen) hs adversary

end NonceCTRBounds

/-- **Nonce-based counter mode is CPA-secure for a pseudorandom function** ([BonehShoup2023],
Section 5.5.2, Theorem 5.6, pp. 203–204). -/
theorem PseudorandomFunction.indcpa_nonceCTR {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) {nonceLen : ℕ → ℕ}
    (hnonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hle : ∀ n, nonceLen n ≤ n) :
    NonceCipher.INDCPA (fun n => nonceCTRCipher family n (nonceLen n))
      BitString.sampleList (nonceCTRValid nonceLen) (nonceCTRValidNonce nonceLen) :=
  fun adversary hadversary =>
    ((hprf.secure (nonceCTRToPRF nonceLen adversary)
      (isOraclePPT_nonceCTRToPRF hnonceLen hadversary)).const_mul 2).congr fun n =>
      (advantage_cpaExperiment_nonceCTRCipher_eq_two_mul hprf.length_eq (hle n) adversary).symm

/-! ### Counter-overlap attack on unscaled nonce-based counter mode -/

/-- Unscaled nonce-based counter mode ([BonehShoup2023], §5.5.2, p. 203): uses the `n`-bit nonce
directly as the initial counter (`x := N`). -/
@[expose]
def unscaledNonceCTRCipher (family : List Bool → List Bool → List Bool) (n : ℕ) :
    NonceCipher (List Bool) (List Bool) Unit (List Bool) (List Bool) :=
  nonceStreamCipher family n (fun nonce => nonce)

/-- Concrete two-query counter-overlap CPA distinguisher against `unscaledNonceCTRCipher`
([BonehShoup2023], §5.5.2, p. 203). -/
@[expose]
def unscaledNonceCTRAdversary : OracleDistinguisher :=
  fun n _ => do
    let z2 := List.replicate (2 * n) false
    let m1 := List.replicate n true ++ List.replicate n false
    let q₀ := delimit z2 ++ delimit z2 ++ BitString.lowBits n 0
    let q₁ := delimit z2 ++ delimit m1 ++ BitString.lowBits n 1
    let r₁ ← List.take (2 * n + 1) <$> ProbOracleComp.query ((), q₀)
    let r₂ ← List.take (2 * n + 1) <$> ProbOracleComp.query ((), q₁)
    return ((r₂.drop 1).take n == (r₁.drop 1).drop n)

/-- `unscaledNonceCTRAdversary` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_unscaledNonceCTRAdversary :
    IsOraclePPT encBool unscaledNonceCTRAdversary := by
  realize_ppt [unscaledNonceCTRAdversary]

/-- `unscaledNonceCTRAdversary` makes at most `2` CPA oracle queries on every input. -/
theorem isQueryBounded_unscaledNonceCTRAdversary (n : ℕ) (aux : List Bool) :
    (unscaledNonceCTRAdversary n aux).IsQueryBounded 2 :=
  ProbOracleComp.isCostBounded_query_map_bind fun _ =>
    ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

private theorem unitCPACodec_cpaOracle_call {family : List Bool → List Bool → List Bool} {n : ℕ}
    {k : List Bool} {b : Bool} (m₀ m₁ nonce : List Bool) (seen : List (List Bool))
    (hv : blockPairValid n m₀ m₁ = true) (hvn' : nonceCTRValidNonce id n nonce = true)
    (hfresh : nonce ∉ seen) :
    NonceCipher.unitCPACodec.functionOracle (m := StateT (Bool × List (List Bool)) PMF)
      (fun q state => ProbComp.eval ((unscaledNonceCTRCipher family n).cpaOracle
        (blockPairValid n) (nonceCTRValidNonce id n) k b q state))
      ((), delimit m₀ ++ delimit m₁ ++ nonce) (true, seen) =
      PMF.pure (true :: (unscaledNonceCTRCipher family n).encrypt k
        ((MessagePair.mk m₀ m₁).select b) () nonce, (true, nonce :: seen)) := by
  have hcall := congrFun (NonceCipher.unitCPACodec.functionOracle_encodeQuery
    (m := StateT (Bool × List (List Bool)) PMF)
    (fun q state => ProbComp.eval ((unscaledNonceCTRCipher family n).cpaOracle
      (blockPairValid n) (nonceCTRValidNonce id n) k b q state))
    (⟨m₀, m₁⟩, (), nonce)) (true, seen)
  rw [show ((), delimit m₀ ++ delimit m₁ ++ nonce) =
      NonceCipher.unitCPACodec.encodeQuery (⟨m₀, m₁⟩, (), nonce) from rfl, hcall]
  simp [NonceCipher.unitCPACodec, NonceCipher.cpaOracle, Functor.map, StateT.map,
    hv, hvn', hfresh, ProbComp.eval_pure]

private theorem unscaledNonceCTR_encrypt_twoBlocks {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) {k : List Bool} (hkLen : k.length = n) {j : ℕ} (hj : j < 2 ^ n)
    (headBit : Bool) :
    (unscaledNonceCTRCipher family n).encrypt k
        (List.replicate n headBit ++ List.replicate n false) () (BitString.lowBits n j) =
      (if headBit then List.zipWith Bool.xor (List.replicate n true)
          (family k (BitString.lowBits n j))
        else family k (BitString.lowBits n j)) ++ family k (BitString.lowBits n (j + 1)) := by
  have hyLen (i : ℕ) : (family k (BitString.lowBits n i)).length = n :=
    (hlen k _ ((BitString.length_lowBits n i).trans hkLen.symm)).trans hkLen
  have hdiv2 : (2 * n + n - 1) / n = 2 := by
    rw [div_ceil_eq_div_of_mod_eq_zero (Nat.mul_mod_left 2 n), Nat.mul_div_left 2 hn]
  have hmLen : (List.replicate n headBit ++ List.replicate n false).length = 2 * n := by
    simp [Nat.two_mul]
  have hks : ctrWordKeystream family n k (BitString.lowBits n j) 2 =
      family k (BitString.lowBits n j) ++ family k (BitString.lowBits n (j + 1)) := by
    simp [ctrWordKeystream, List.range_succ, ctrWordCounter, BitString.lsbValue_lowBits hj]
  have hksLen : (family k (BitString.lowBits n j) ++
      family k (BitString.lowBits n (j + 1))).length =
      (List.replicate n headBit ++ List.replicate n false).length := by
    simp [hyLen]
  have hzero (w : List Bool) (hw : w.length = n) :
      List.zipWith Bool.xor (List.replicate n false) w = w :=
    hw ▸ BitString.zipWith_xor_replicate_false_left w
  rw [unscaledNonceCTRCipher, nonceStreamCipher_encrypt_eq, hmLen, hdiv2, hks,
    xorWithStream_eq_zipWith hksLen, List.zipWith_append (by simp [hyLen]),
    hzero _ (hyLen (j + 1))]
  cases headBit
  · simp [hzero _ (hyLen j)]
  · rfl

private theorem eval_unscaledNonceCTRAdversary
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    ProbComp.eval ((unscaledNonceCTRCipher family n).cpaExperiment
      (BitString.sampleList n) (blockPairValid n) (nonceCTRValidNonce id n)
      (NonceCipher.unitCPACodec.adapt (unscaledNonceCTRAdversary n [])) b) =
    PMF.pure (!b) := by
  have htwoPow : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  have hnonceNe : BitString.lowBits n 1 ≠ BitString.lowBits n 0 := fun heq => by
    have hval := congrArg BitString.lsbValue heq
    rw [BitString.lsbValue_lowBits htwoPow,
      BitString.lsbValue_lowBits (Nat.two_pow_pos n)] at hval
    omega
  let z2 := List.replicate (2 * n) false
  let m1 := List.replicate n true ++ List.replicate n false
  have hz2Eq : z2 = List.replicate n false ++ List.replicate n false := by
    simp only [z2, Nat.two_mul, List.replicate_add]
  have hv0 : blockPairValid n z2 z2 = true := by simp [blockPairValid, z2, Nat.mul_mod_left]
  have hv1 : blockPairValid n z2 m1 = true := by simp [blockPairValid, z2, m1, Nat.two_mul]
  have hvn (j : ℕ) : nonceCTRValidNonce id n (BitString.lowBits n j) = true := by
    simp [nonceCTRValidNonce]
  rw [NonceCipher.eval_cpaExperiment]
  refine (PMF.bind_congr_on_support _ _ _ fun k hk => ?_).trans (PMF.bind_const _ _)
  have hkLen := BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hk)
  have hyLen (i : ℕ) : (family k (BitString.lowBits n i)).length = n :=
    (hlen k _ ((BitString.length_lowBits n i).trans hkLen.symm)).trans hkLen
  have hrTake (u v : List Bool) (hu : u.length = n) (hv : v.length = n) :
      ((true :: (u ++ v)).take (2 * n + 1)).drop 1 = u ++ v := by
    rw [List.take_of_length_le (by simp [hu, hv, Nat.two_mul]), List.drop_succ_cons, List.drop_zero]
  rw [NonceCipher.unitCPACodec.runWith_adapt]
  simp only [unscaledNonceCTRAdversary, runWith_norm]
  rw [unitCPACodec_cpaOracle_call z2 z2 (BitString.lowBits n 0) [] hv0 (hvn 0) List.not_mem_nil,
    show (MessagePair.mk z2 z2).select b = z2 by cases b <;> rfl, hz2Eq,
    unscaledNonceCTR_encrypt_twoBlocks hlen hn hkLen (Nat.two_pow_pos n) false]
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
  rw [unitCPACodec_cpaOracle_call z2 m1 (BitString.lowBits n 1) [BitString.lowBits n 0]
    hv1 (hvn 1) (mt List.mem_singleton.mp hnonceNe)]
  simp only [PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
  rw [hrTake _ _ (hyLen 0) (hyLen 1), List.drop_left' (hyLen 0)]
  cases b
  · dsimp only [MessagePair.select, cond]
    rw [hz2Eq, unscaledNonceCTR_encrypt_twoBlocks hlen hn hkLen htwoPow false,
      ite_eq_right Bool.false_ne_true, hrTake _ _ (hyLen 1) (hyLen 2), List.take_left' (hyLen 1)]
    simp
  · dsimp only [MessagePair.select, cond, m1]
    have hne : List.zipWith Bool.xor (List.replicate n true) (family k (BitString.lowBits n 1)) ≠
        family k (BitString.lowBits n 1) := by
      simpa only [hyLen 1] using BitString.zipWith_xor_replicate_true_ne_left
        (family k (BitString.lowBits n 1)) (List.ne_nil_of_length_pos ((hyLen 1).symm ▸ hn))
    rw [unscaledNonceCTR_encrypt_twoBlocks hlen hn hkLen htwoPow true, ite_eq_left rfl,
      hrTake _ _ (by simp [hyLen]) (hyLen 2), List.take_left' (by simp [hyLen]),
      beq_eq_false_iff_ne.mpr hne]
    simp

/-- At every `n ≥ 1`, `unscaledNonceCTRAdversary` achieves CPA advantage `1` against
`unscaledNonceCTRCipher`. -/
theorem advantage_cpaExperiment_unscaledNonceCTRAdversary
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval ((unscaledNonceCTRCipher family n).cpaExperiment
        (BitString.sampleList n) (blockPairValid n) (nonceCTRValidNonce id n)
        (NonceCipher.unitCPACodec.adapt (unscaledNonceCTRAdversary n [])) false))
      (ProbComp.eval ((unscaledNonceCTRCipher family n).cpaExperiment
        (BitString.sampleList n) (blockPairValid n) (nonceCTRValidNonce id n)
        (NonceCipher.unitCPACodec.adapt (unscaledNonceCTRAdversary n [])) true)) = 1 := by
  rw [eval_unscaledNonceCTRAdversary hlen hn false, eval_unscaledNonceCTRAdversary hlen hn true,
    Game.advantage]
  simp [Game.succProbability]

/-- **Unscaled nonce-based counter mode is not CPA-secure** ([BonehShoup2023], §5.5.2, p. 203). -/
theorem not_indcpa_unscaledNonceCTRCipher {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length) :
    ¬ NonceCipher.INDCPA (fun n => unscaledNonceCTRCipher family n)
        BitString.sampleList blockPairValid (nonceCTRValidNonce id) := fun hcpa =>
  not_negligible_const one_ne_zero
    (((hcpa unscaledNonceCTRAdversary isOraclePPT_unscaledNonceCTRAdversary).shift 1).congr fun n =>
      advantage_cpaExperiment_unscaledNonceCTRAdversary hlen (Nat.succ_pos n))

end Cslib.Crypto
