/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.Signature.Bridge
public import CslibFrontier.Crypto.Computational.Signature.MultiKey
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-time multi-key signature reduction witness

This module provides a uniform strict oracle-PPT word-level realization of
`Cslib.Crypto.Signature.singleKeyOfMultiKeyForger`
(`CslibFrontier/Crypto/Computational/Signature/MultiKey.lean`) for any `WordSignatureScheme` and
any unary polynomial-time user-count schedule `count : ℕ → ℕ`, together with its exact
dyadic-scaled success-probability equality and asymptotic multi-key EUF-CMA security theorem.

Because `IsOraclePPT` fixes a finite oracle operation type, a `WordMultiKeyForger` queries the
single `Unit` word port with `WordMultiKeySignQuery` words (framed unary `slot`, then raw `msg`
bits), decoded totally by `wordMultiKeySignQueryDecoder`, and receives the `count n` public keys
encoded with `encList encBits`. Out-of-range signing queries (`slot ≥ count n`) return `[]`
without signing or logging, and out-of-range forgery outputs (`out.slot ≥ count n`) are rejected
by `multiKeyEufCmaWordGame` (so `count n = 0` always outputs `false`).

Because strict-PPT machines flip fair coins, `singleKeyOfMultiKeyForgerWord` draws its guessed
slot from `ProbComp.sampleDyadicIndex (count n)` (uniform on `Fin (dyadicSize (count n))`, where
`count n < dyadicSize (count n) ≤ 2 * (count n + 1)`). On inactive padding slots
`guess ≥ count n`, it queries `[]` once (reading `0` reply bits) and outputs `([], [])`, which
`WordSignatureScheme.eufCmaGame` always rejects as non-fresh without any assumption on `S.verify`.
Thus `mul_uniform_eq_padded_ite` gives an exact dyadic-scaled equality with the typed
`singleKeyOfMultiKeyForger` experiment whenever `count n = m + 1` and `sigBound` bounds `S.sign`
output lengths.

## Main definitions

* `Cslib.Crypto.Signature.WordMultiKeySignQuery`,
  `Cslib.Crypto.Signature.encWordMultiKeySignQuery`,
  `Cslib.Crypto.Signature.wordMultiKeySignQueryDecoder`: single-port multi-key signing query,
  framed encoding, and total decoder.
* `Cslib.Crypto.Signature.WordMultiKeyForgery`,
  `Cslib.Crypto.Signature.encWordMultiKeyForgery`: word-level multi-key forgery candidate and
  encoding.
* `Cslib.Crypto.Signature.WordMultiKeyForger`,
  `Cslib.Crypto.Signature.WordMultiKeyForger.toTyped`: word-level multi-key forger and its typed
  adapter at `m + 1` keys (clamping out-of-range output slots to `0`, which does not affect
  `singleKeyOfMultiKeyForger`'s `(out.msg, out.sig)` output).
* `Cslib.Crypto.Signature.multiKeySigningOracle`,
  `Cslib.Crypto.Signature.multiKeyEufCmaWordGame`: word-level `count n`-key EUF-CMA oracle and
  experiment for `WordSignatureScheme`.
* `Cslib.Crypto.Signature.wordSlotSignHandler`,
  `Cslib.Crypto.Signature.singleKeyOfMultiKeyForgerWord`: stateless word-level slot handler and
  dyadic-sampled single-key EUF-CMA reduction.

## Main results

* `Cslib.Crypto.Signature.isOraclePPT_singleKeyOfMultiKeyForgerWord`: uniform strict `IsOraclePPT`
  certificate for `singleKeyOfMultiKeyForgerWord`.
* `Cslib.Crypto.Signature.succProbability_eufCmaGame_singleKeyOfMultiKeyForgerWord_eq`: exact
  dyadic-scaled success-probability equality with `singleKeyOfMultiKeyForger`.
* `Cslib.Crypto.Signature.succProbability_multiKeyEufCmaWordGame_le`: concrete word-level
  multi-key EUF-CMA bound with factor `dyadicSize (count n)` (including `count n = 0`).
* `Cslib.Crypto.Signature.negligible_multiKeyEufCmaWordGame_of_eufCma`: asymptotic multi-key
  EUF-CMA security from `WordSignatureScheme.EUFCMA` for any unary polynomial-time `count`.

## References

Original word-level strict-PPT certification of `Signature.singleKeyOfMultiKeyForger` over
`WordSignatureScheme.EUFCMA` ([BonehShoup2023], Section 13.1, Attack Game 13.1 and
Definition 13.2, pp. 529–530).
-/

public section

namespace Cslib.Crypto.Signature

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Word-level encodings and adversary interface -/

/-- Word-level multi-key signing query `(slot, msg)` carried on the single `Unit` oracle port. -/
structure WordMultiKeySignQuery where
  /-- Target signer slot index (encoded in unary). -/
  slot : ℕ
  /-- Message bit string to sign. -/
  msg : List Bool
  deriving DecidableEq

/-- Framed encoding and total decoder for `WordMultiKeySignQuery` (framed unary `slot`, then raw
`msg` bits). -/
dec_structure encWordMultiKeySignQuery wordMultiKeySignQueryDecoder : WordMultiKeySignQuery where
  slot : Decoder.unary, msg : Decoder.bits

attribute [fun_prop] encWordMultiKeySignQuery_slot_polyTime encWordMultiKeySignQuery_msg_polyTime
  encWordMultiKeySignQuery_mk_polyTime

/-- Word-level multi-key forgery candidate `(slot, msg, sig)`. -/
structure WordMultiKeyForgery where
  /-- Target signer slot index (encoded in unary). -/
  slot : ℕ
  /-- Forged message bit string. -/
  msg : List Bool
  /-- Candidate signature bit string. -/
  sig : List Bool
  deriving DecidableEq

/-- Framed encoding for `WordMultiKeyForgery` (framed unary `slot`, framed `msg`, raw `sig`). -/
enc_structure encWordMultiKeyForgery : WordMultiKeyForgery where
  slot : encUnary, msg : encBits, sig : encBits

attribute [fun_prop] encWordMultiKeyForgery_slot_polyTime encWordMultiKeyForgery_msg_polyTime
  encWordMultiKeyForgery_sig_polyTime encWordMultiKeyForgery_mk_polyTime

/-- Adaptive word-level multi-key EUF-CMA forger receiving unary `n` and `encList encBits pks`. -/
abbrev WordMultiKeyForger : Type :=
  ℕ → List Bool → FunctionOracleComp Unit WordMultiKeyForgery

/-- Adapt a `WordMultiKeyForger` to a typed `(m + 1)`-key `MultiKeyForger` at security parameter
`n`. Out-of-range signing queries (`q.slot ≥ m + 1`) return `[]` locally without querying the
typed oracle; out-of-range output slots (`out.slot ≥ m + 1`) are mapped to slot `0` while keeping
`(out.msg, out.sig)` intact. -/
@[expose] def WordMultiKeyForger.toTyped (A : WordMultiKeyForger) (n m : ℕ) :
    MultiKeyForger (m + 1) (List Bool) (List Bool) (List Bool) :=
  fun pks => do
    let out ← ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        let q := wordMultiKeySignQueryDecoder.decode req.2
        if h : q.slot < m + 1 then ProbOracleComp.query ⟨⟨q.slot, h⟩, q.msg⟩
        else pure [])
      (A n (encList encBits (List.ofFn pks)))
    return ⟨if h : out.slot < m + 1 then ⟨out.slot, h⟩ else 0, out.msg, out.sig⟩

/-! ### Word-level multi-key EUF-CMA experiment and reduction -/

/-- Stateful multi-key signing oracle for `WordSignatureScheme`: decodes `(slot, msg)` from
`req.2`, signs under `keys[slot]` and logs `(slot, msg)` when `slot < keys.length`, and returns
`[]` without signing or logging otherwise. -/
@[expose] def multiKeySigningOracle (S : WordSignatureScheme)
    (keys : List (List Bool × List Bool)) (req : Unit × List Bool) :
    StateT (List (ℕ × List Bool)) ProbComp (List Bool) :=
  fun queried =>
    let q := wordMultiKeySignQueryDecoder.decode req.2
    if q.slot < keys.length then do
      let sig ← S.sign (keys.getD q.slot ([], [])).2 q.msg
      return (sig, (q.slot, q.msg) :: queried)
    else
      pure ([], queried)

/-- Word-level `count n`-key EUF-CMA experiment for `WordSignatureScheme`. Out-of-range forgery
slots (`out.slot ≥ count n`, including every output when `count n = 0`) are rejected. -/
@[expose] def multiKeyEufCmaWordGame (S : WordSignatureScheme) (count : ℕ → ℕ)
    (A : WordMultiKeyForger) (n : ℕ) : ProbComp Bool := do
  let keys ← OracleComp.replicate (count n) (S.keyGen n)
  let (out, queried) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (multiKeySigningOracle S keys))
    (A n (encList encBits (keys.map Prod.fst)))).run []
  return decide (out.slot < keys.length) &&
    !queried.contains (out.slot, out.msg) &&
    S.verify (keys.getD out.slot ([], [])).1 out.msg out.sig

/-- Stateless word-level signing-oracle handler embedding the external challenger at slot `guess`
(truncating replies to `sigBound n q.msg.length` bits) and answering all other in-range slots
`< numKeys` locally from `otherKeys`. Out-of-range slots return `[]`. -/
@[expose] def wordSlotSignHandler (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ)
    (n numKeys guess : ℕ) (otherKeys : List (List Bool × List Bool))
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := wordMultiKeySignQueryDecoder.decode req.2
  if q.slot < numKeys then
    if q.slot = guess then
      List.take (sigBound n q.msg.length) <$> ProbOracleComp.query ((), q.msg)
    else
      let idx := if q.slot < guess then q.slot else q.slot - 1
      ProbOracleComp.sample (S.sign (otherKeys.getD idx ([], [])).2 q.msg)
  else
    pure []

/-- Word-level strict-PPT realization of `singleKeyOfMultiKeyForger`: draws `guess` uniformly from
`Fin (dyadicSize (count n))`, embeds the challenge `pk` at slot `guess` among `count n - 1`
freshly generated local key pairs when `guess < count n`, and on padding indices
`guess ≥ count n` queries `[]` (reading `0` reply bits) and returns `([], [])` so `eufCmaGame`
unconditionally rejects. -/
@[expose] noncomputable def singleKeyOfMultiKeyForgerWord (S : WordSignatureScheme)
    (count : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ) (A : WordMultiKeyForger) : Cslib.Crypto.Forger :=
  fun n pk => do
    let guess ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (count n))
    if guess < count n then
      let otherKeys ← ProbOracleComp.sample (OracleComp.replicate (count n - 1) (S.keyGen n))
      let otherPks := otherKeys.map Prod.fst
      let pks := otherPks.take guess ++ pk :: otherPks.drop guess
      let out ← ProbOracleComp.simulate
        (wordSlotSignHandler S sigBound n (count n) guess otherKeys)
        (A n (encList encBits pks))
      return (out.msg, out.sig)
    else do
      let _ ← List.take 0 <$> ProbOracleComp.query ((), [])
      return ([], [])

/-! ### Uniform strict oracle-PPT certificate -/

/-- `singleKeyOfMultiKeyForgerWord` is uniformly strict oracle-PPT whenever `count` and `sigBound`
are unary polynomial-time computable and `A` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_singleKeyOfMultiKeyForgerWord (S : WordSignatureScheme)
    {count : ℕ → ℕ} {sigBound : ℕ → ℕ → ℕ} {A : WordMultiKeyForger}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hA : IsOraclePPT encWordMultiKeyForgery A) :
    IsOraclePPT (encProd encBits encBits)
      (singleKeyOfMultiKeyForgerWord S count sigBound A) := by
  let callerEnc : ((ℕ × List Bool) × ℕ) × List (List Bool × List Bool) ↪ List Bool :=
    encProd (encProd (encProd encUnary encBits) encUnary) (encList (encProd encBits encBits))
  have hSim : IsOraclePPTOn callerEnc encWordMultiKeyForgery (fun c =>
      ProbOracleComp.simulate
        (wordSlotSignHandler S sigBound c.1.1.1 (count c.1.1.1) c.1.2 c.2)
        (A c.1.1.1 (encList encBits
          ((c.2.map Prod.fst).take c.1.2 ++ c.1.1.2 :: (c.2.map Prod.fst).drop c.1.2)))) :=
    hA.isOraclePPTOn_simulate (input := callerEnc) (operationEncoding := encUnit)
      (prepare := fun c => (c.1.1.1, encList encBits
        ((c.2.map Prod.fst).take c.1.2 ++ c.1.1.2 :: (c.2.map Prod.fst).drop c.1.2)))
      (by
        dsimp only [callerEnc]
        realize_ppt)
      (by
        dsimp only [callerEnc, encStatelessHandlerCall, wordSlotSignHandler]
        realize_ppt)
  have hDyad : IsPPTOn (encProd encUnary encBits) encUnary
      (fun p : ℕ × List Bool => ProbComp.sampleDyadicIndex (count p.1)) :=
    isPPTOn_sampleDyadicIndex (hcount.comp (ComputableInPolyTime.fst _ _))
  have _ := S.keyGen_ppt
  realize_ppt [singleKeyOfMultiKeyForgerWord]

/-! ### Exact dyadic-scaled law equality with `singleKeyOfMultiKeyForger` -/

private theorem getD_ofFn {α : Type} {k : ℕ} (f : Fin k → α) (i : ℕ) (hi : i < k) (d : α) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem fin_eq_succAbove_of_lt {m : ℕ} (guess : Fin (m + 1)) {i : ℕ}
    (hlt : i < guess.val) (hi : i < m + 1) :
    (⟨i, hi⟩ : Fin (m + 1)) = guess.succAbove ⟨i, by omega⟩ := by
  ext; simp [Fin.succAbove, Fin.lt_def, hlt]

private theorem fin_eq_succAbove_of_gt {m : ℕ} (guess : Fin (m + 1)) {i : ℕ}
    (hgt : guess.val < i) (hi : i < m + 1) :
    (⟨i, hi⟩ : Fin (m + 1)) = guess.succAbove ⟨i - 1, by omega⟩ := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
    ite_eq_right (by omega : ¬ i - 1 < guess.val), Fin.val_succ]
  omega

private theorem take_append_cons_drop_ofFn {α : Type} {m : ℕ}
    (guess : Fin (m + 1)) (x : α) (f : Fin m → α) :
    (List.ofFn f).take guess.val ++ x :: (List.ofFn f).drop guess.val =
      List.ofFn (guess.insertNth x f) := by
  have hle : guess.val ≤ m := Nat.lt_succ_iff.mp guess.isLt
  refine List.ext_getElem (by simp [Nat.min_eq_left hle]; omega) fun i hi₁ hi₂ => ?_
  have him : i < m + 1 := by simpa only [List.length_ofFn] using hi₂
  simp only [List.getElem_ofFn]
  by_cases hlt : i < guess.val
  · rw [List.getElem_append_left (by simp [Nat.min_eq_left hle, hlt]), List.getElem_take,
      List.getElem_ofFn, fin_eq_succAbove_of_lt guess hlt him, Fin.insertNth_apply_succAbove]
  · rw [List.getElem_append_right (by simp [Nat.min_eq_left hle]; omega)]
    simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hle]
    by_cases heq : i = guess.val
    · subst heq
      simp
    · have hsub : i - guess.val = (i - 1 - guess.val) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn,
        fin_eq_succAbove_of_gt guess (by omega) him, Fin.insertNth_apply_succAbove]
      exact congrArg f (Fin.ext (by dsimp only; omega))

private noncomputable def wordSlotGame (S : WordSignatureScheme) (A : WordMultiKeyForger)
    (n m : ℕ) (guess : Fin (m + 1)) : Game :=
  ProbComp.eval do
    let (pk, sk) ← S.keyGen n
    let otherKeys ← OracleComp.replicateFin m (S.keyGen n)
    let (out, log) ← (ProbOracleComp.simulate
      (slotSignHandler (S.toScheme n) guess otherKeys)
      (A.toTyped n m (guess.insertNth pk fun j => (otherKeys j).1))).runLog (S.sign sk)
    return S.verify pk out.msg out.sig && freshMessage out.msg out.sig log

private theorem eval_typed_singleKey_eq_uniform (S : WordSignatureScheme)
    (A : WordMultiKeyForger) (n m : ℕ) :
    ProbComp.eval ((S.toScheme n).eufCmaExperiment
        (singleKeyOfMultiKeyForger (S.toScheme n) m (A.toTyped n m))) =
      (PMF.uniformOfFintype (Fin (m + 1))).bind (wordSlotGame S A n m) := by
  simp only [Scheme.eufCmaExperiment, forgeExperiment, singleKeyOfMultiKeyForger,
    WordSignatureScheme.toScheme_keyGen, WordSignatureScheme.toScheme_sign,
    WordSignatureScheme.toScheme_verify,
    show ∀ sk : List Bool, Signer.ofSign S.sign sk = fun _ msg => some (S.sign sk msg)
      from fun _ => rfl,
    ProbOracleComp.runLogWith_some, ProbOracleComp.runLog, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind,
    StateT.run_lift, StateT.run_pure, pmf_norm, ProbComp.eval_unifFin]
  pmf_swap with g
  simp only [wordSlotGame, ProbOracleComp.runLog, pmf_norm]

private theorem runWith_wordSlotSignHandler_eq (S : WordSignatureScheme)
    {sigBound : ℕ → ℕ → ℕ} {n m : ℕ} (sk : List Bool)
    (hsig : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    (guess : Fin (m + 1)) (otherKeys : Fin m → List Bool × List Bool)
    (prog : FunctionOracleComp Unit WordMultiKeyForgery) :
    (ProbOracleComp.runWith
      (fun req log => ProbOracleComp.runWith
        (fun msg (l : List (List Bool × List Bool)) =>
          (ProbComp.eval (S.sign sk msg)).bind fun r => PMF.pure (r, l ++ [(msg, r)]))
        (let q := wordMultiKeySignQueryDecoder.decode req.2
         if h : q.slot < m + 1 then
           slotSignHandler (S.toScheme n) guess otherKeys ⟨⟨q.slot, h⟩, q.msg⟩
         else pure []) log)
      prog []).map (fun (out, log) => (out, (log.map Prod.fst).reverse)) =
    ProbOracleComp.runWith
      (fun req queried => ProbOracleComp.runWith
        (fun r qd => ProbComp.eval (S.signingOracle sk r qd))
        (wordSlotSignHandler S sigBound n (m + 1) guess.val (List.ofFn otherKeys) req) queried)
      prog [] := by
  refine ProbOracleComp.runWith_map_state _ _
    (fun log : List (List Bool × List Bool) => (log.map Prod.fst).reverse)
    (fun req log => ?_) prog []
  dsimp only [wordSlotSignHandler]
  set q := wordMultiKeySignQueryDecoder.decode req.2
  by_cases hlt : q.slot < m + 1
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]
    by_cases heq : q.slot = guess.val
    · simp only [heq, ↓reduceIte, slotSignHandler, Fin.insertNth_apply_same,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_map, WordSignatureScheme.signingOracle,
        SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, pmf_norm, PMF.map_bind,
        PMF.pure_map, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun sig hmem => ?_
      simp only [Prod.map_apply, id_eq, List.take_of_length_le (hsig q.msg sig hmem)]
    · simp only [heq, ↓reduceIte]
      by_cases hbelow : q.slot < guess.val
      · simp only [fin_eq_succAbove_of_lt guess hbelow hlt, hbelow, ↓reduceIte, slotSignHandler,
          Fin.insertNth_apply_succAbove, WordSignatureScheme.toScheme_sign,
          ProbOracleComp.runWith_sample, getD_ofFn otherKeys q.slot (by omega), pmf_norm,
          PMF.map_comp, Function.comp_def]
      · simp only [fin_eq_succAbove_of_gt guess (by omega) hlt, hbelow, ↓reduceIte, slotSignHandler,
          Fin.insertNth_apply_succAbove, WordSignatureScheme.toScheme_sign,
          ProbOracleComp.runWith_sample, getD_ofFn otherKeys (q.slot - 1) (by omega), pmf_norm,
          PMF.map_comp, Function.comp_def]
  · simp only [hlt, ↓reduceDIte, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem eval_word_singleKey_eq_uniform (S : WordSignatureScheme)
    (count : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ) (A : WordMultiKeyForger)
    {n m : ℕ} (hcount : count n = m + 1)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length) :
    ProbComp.eval (S.eufCmaGame (singleKeyOfMultiKeyForgerWord S count sigBound A) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (count n)))).bind fun i =>
        if hi : i.val < m + 1 then wordSlotGame S A n m ⟨i.val, hi⟩ else PMF.pure false := by
  simp only [WordSignatureScheme.eufCmaGame, singleKeyOfMultiKeyForgerWord,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbComp.eval_sampleDyadicIndex, pmf_norm]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun i _ => ?_
  by_cases hi : i.val < m + 1
  · simp only [hi, hcount, Nat.add_sub_cancel, ↓reduceIte, ↓reduceDIte, wordSlotGame,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_simulate, ← OracleComp.map_ofFn_replicateFin, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys =>
      Probability.PMF.bind_congr_on_support _ _ _ fun otherKeys _ => ?_
    have hpks :
        ((List.ofFn otherKeys).map Prod.fst).take i.val ++
          pk :: ((List.ofFn otherKeys).map Prod.fst).drop i.val =
        List.ofFn ((⟨i.val, hi⟩ : Fin (m + 1)).insertNth pk fun j => (otherKeys j).1) := by
      rw [List.map_ofFn]
      exact take_append_cons_drop_ofFn ⟨i.val, hi⟩ pk (fun j => (otherKeys j).1)
    rw [hpks, ← runWith_wordSlotSignHandler_eq S sk (hsigBound (pk, sk) hkeys) ⟨i.val, hi⟩
      otherKeys, PMF.bind_map]
    simp only [WordMultiKeyForger.toTyped, ProbOracleComp.runLog, ProbOracleComp.eval_runState,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure, ProbOracleComp.runWith_simulate, ProbComp.eval_map,
      ← PMF.bind_pure_comp, Function.comp_def, pmf_norm]
    have hstep :
        (fun (req : Unit × List Bool) (log : List (List Bool × List Bool)) =>
          ProbOracleComp.runWith
            (fun q l => ProbOracleComp.runWith (fun msg l' => (ProbComp.eval (S.sign sk msg)).bind
              fun r => PMF.pure (r, l' ++ [(msg, r)]))
              (slotSignHandler (S.toScheme n) ⟨i.val, hi⟩ otherKeys q) l)
            (if h : (wordMultiKeySignQueryDecoder.decode req.2).slot < m + 1 then
              ProbOracleComp.query ⟨⟨_, h⟩, (wordMultiKeySignQueryDecoder.decode req.2).msg⟩
            else pure []) log) =
        (fun (req : Unit × List Bool) (log : List (List Bool × List Bool)) =>
          ProbOracleComp.runWith (fun msg l' => (ProbComp.eval (S.sign sk msg)).bind
            fun r => PMF.pure (r, l' ++ [(msg, r)]))
            (if h : (wordMultiKeySignQueryDecoder.decode req.2).slot < m + 1 then
              slotSignHandler (S.toScheme n) ⟨i.val, hi⟩ otherKeys
                ⟨⟨_, h⟩, (wordMultiKeySignQueryDecoder.decode req.2).msg⟩
            else pure []) log) := by
      funext req log; split_ifs <;> simp [ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
    rw [hstep]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨out, log⟩ _ => ?_
    simp only [freshMessage, List.contains_eq_mem]
    cases S.verify pk out.msg out.sig <;> by_cases hm : out.msg ∈ log.map Prod.fst <;> simp [hm]
  · have hi' : ¬ i.val < count n := by omega
    simp only [hi, hi', ↓reduceIte, ↓reduceDIte, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
      SignatureScheme.signingOracleOn, Prod.map_apply, id_eq, pmf_norm, List.contains_cons,
      beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_and, PMF.bind_const]

/-- Exact dyadic-scaled success-probability equality between `singleKeyOfMultiKeyForger` (at
`S.toScheme n`, `m` extra keys, and `A.toTyped n m`) and `singleKeyOfMultiKeyForgerWord` (in
`S.eufCmaGame`), whenever `count n = m + 1` and `sigBound` bounds `S.sign` output lengths. -/
theorem succProbability_eufCmaGame_singleKeyOfMultiKeyForgerWord_eq
    (S : WordSignatureScheme) (count : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (A : WordMultiKeyForger) {n m : ℕ} (hcount : count n = m + 1)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length) :
    ((m + 1 : ℕ) : ℝ) *
        (Experiment.succProbability
          ((S.toScheme n).eufCmaExperiment
            (singleKeyOfMultiKeyForger (S.toScheme n) m (A.toTyped n m))) : ℝ) =
      ((dyadicSize (count n) : ℕ) : ℝ) *
        (Game.succProbability
          (ProbComp.eval
            (S.eufCmaGame (singleKeyOfMultiKeyForgerWord S count sigBound A) n)) : ℝ) := by
  let f (j : ℕ) : ℝ :=
    if hj : j < m + 1 then (Game.succProbability (wordSlotGame S A n m ⟨j, hj⟩) : ℝ) else 0
  have hterm₁ (j : Fin (m + 1)) :
      (Game.succProbability (wordSlotGame S A n m j) : ℝ) = f j.val := by
    simp only [f, j.isLt, ↓reduceDIte]
  have hterm₂ (j : Fin (dyadicSize (count n))) :
      (Game.succProbability
        (if hj : j.val < m + 1 then wordSlotGame S A n m ⟨j.val, hj⟩ else PMF.pure false) : ℝ) =
      if j.val < m + 1 then f j.val else 0 := by
    by_cases hj : j.val < m + 1 <;>
      simp only [f, hj, ↓reduceDIte, ↓reduceIte, Game.succProbability, PMF.pure_apply,
        Bool.true_eq_false, ENNReal.toNNReal_zero, NNReal.coe_zero]
  simp_rw [Experiment.succProbability, eval_typed_singleKey_eq_uniform,
    eval_word_singleKey_eq_uniform S count sigBound A hcount hsigBound,
    Game.succProbability_uniform, Fintype.card_fin]
  simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, hterm₁, hterm₂]
  exact mul_uniform_eq_padded_ite (m + 1) (dyadicSize (count n)) (Nat.succ_pos m)
    (hcount ▸ (lt_dyadicSize (count n)).le) f

/-! ### Concrete and asymptotic word-level multi-key EUF-CMA bounds -/

private theorem succProbability_multiKeyEufCmaWordGame_le_typed
    (S : WordSignatureScheme) (count : ℕ → ℕ) (A : WordMultiKeyForger)
    {n m : ℕ} (hcount : count n = m + 1) :
    Game.succProbability (ProbComp.eval (multiKeyEufCmaWordGame S count A n)) ≤
      Experiment.succProbability
        (multiKeyEufCmaExperiment (S.toScheme n) (m + 1) (A.toTyped n m)) := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [multiKeyEufCmaWordGame, multiKeyEufCmaExperiment, hcount,
    ← OracleComp.map_ofFn_replicateFin, WordSignatureScheme.toScheme_keyGen,
    WordSignatureScheme.toScheme_sign, WordSignatureScheme.toScheme_verify,
    ProbOracleComp.eval_run_interpret_eq_runWith, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun keys _ => ?_
  let pks : Fin (m + 1) → List Bool := fun k => (keys k).1
  rw [show (List.ofFn keys).map Prod.fst = List.ofFn pks by rw [List.map_ofFn]; rfl]
  let rep (log : List (MultiKeySignQuery (m + 1) (List Bool) × List Bool)) :
      List (ℕ × List Bool) :=
    (log.map fun p => (p.1.slot.val, p.1.msg)).reverse
  let typedStep (q : MultiKeySignQuery (m + 1) (List Bool))
      (log : List (MultiKeySignQuery (m + 1) (List Bool) × List Bool)) :=
    (ProbComp.eval (S.sign (keys q.slot).2 q.msg)).bind fun r => PMF.pure (r, log ++ [(q, r)])
  have hsim := ProbOracleComp.runWith_map_state rep
    (oracle := fun (req : Unit × List Bool) log =>
      ProbOracleComp.runWith typedStep
        (let q := wordMultiKeySignQueryDecoder.decode req.2
         if h : q.slot < m + 1 then ProbOracleComp.query ⟨⟨q.slot, h⟩, q.msg⟩ else pure []) log)
    (oracle' := fun req queried =>
      ProbComp.eval (multiKeySigningOracle S (List.ofFn keys) req queried))
    (fun req log => by
      dsimp only [multiKeySigningOracle]
      set q := wordMultiKeySignQueryDecoder.decode req.2
      by_cases h : q.slot < m + 1
      · simp only [h, List.length_ofFn, ↓reduceDIte, ↓reduceIte, ProbOracleComp.runWith_query,
          typedStep, getD_ofFn keys q.slot h, pmf_norm,
          PMF.map_bind, PMF.pure_map, rep, List.map_append, List.map_cons, List.map_nil,
          List.reverse_append, List.reverse_singleton, List.singleton_append]
      · simp only [h, List.length_ofFn, ↓reduceDIte, ↓reduceIte, ProbOracleComp.runWith_pure,
          pmf_norm, PMF.pure_map])
    (A n (encList encBits (List.ofFn pks))) []
  simp only [WordMultiKeyForger.toTyped, ProbOracleComp.runLog, ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_simulate,
    ProbComp.eval_map, ← PMF.bind_pure_comp, Function.comp_def, pmf_norm]
  rw [show ([] : List (ℕ × List Bool)) = rep [] from rfl, ← hsim, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨out, log⟩ _ => ?_
  simp only [Function.comp_apply, List.length_ofFn, PMF.pure_apply]
  by_cases hslot : out.slot < m + 1
  · have hmem : (rep log).contains (out.slot, out.msg) =
        decide (⟨⟨out.slot, hslot⟩, out.msg⟩ ∈ log.map Prod.fst) := by
      simp only [rep, List.contains_eq_mem, List.mem_reverse, List.mem_map]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨⟨⟨s, msg⟩, σ⟩, hp, heq⟩
        simp only [Prod.mk.injEq] at heq
        exact ⟨⟨⟨s, msg⟩, σ⟩, hp, by
          simp [MultiKeySignQuery.mk.injEq, Fin.ext_iff, heq.1, heq.2]⟩
      · rintro ⟨⟨⟨s, msg⟩, σ⟩, hp, heq⟩
        simp only [MultiKeySignQuery.mk.injEq] at heq
        exact ⟨⟨⟨s, msg⟩, σ⟩, hp, by simp [heq.1, heq.2]⟩
    simp only [hslot, ↓reduceDIte, decide_true, Bool.true_and, hmem,
      getD_ofFn keys out.slot hslot, decide_not, Bool.and_comm]
    exact le_rfl
  · simp [hslot]

/-- Concrete word-level multi-key EUF-CMA bound for every `n : ℕ` (including `count n = 0`), with
dyadic loss factor `dyadicSize (count n) ≤ 2 * (count n + 1)`. -/
theorem succProbability_multiKeyEufCmaWordGame_le
    (S : WordSignatureScheme) (count : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (A : WordMultiKeyForger) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length) :
    (Game.succProbability (ProbComp.eval (multiKeyEufCmaWordGame S count A n)) : ℝ) ≤
      ((dyadicSize (count n) : ℕ) : ℝ) *
        (Game.succProbability
          (ProbComp.eval
            (S.eufCmaGame (singleKeyOfMultiKeyForgerWord S count sigBound A) n)) : ℝ) := by
  cases hcount : count n with
  | zero =>
    have hzero : ProbComp.eval (multiKeyEufCmaWordGame S count A n) = PMF.pure false := by
      simp only [multiKeyEufCmaWordGame, hcount, OracleComp.replicate_zero, List.length_nil,
        Nat.not_lt_zero, decide_false, Bool.false_and, pmf_norm, PMF.bind_const]
    rw [hzero]
    simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toNNReal_zero, NNReal.coe_zero]
    positivity
  | succ m =>
    have h1 : (Game.succProbability (ProbComp.eval (multiKeyEufCmaWordGame S count A n)) : ℝ) ≤
        (Experiment.succProbability
          (multiKeyEufCmaExperiment (S.toScheme n) (m + 1) (A.toTyped n m)) : ℝ) :=
      succProbability_multiKeyEufCmaWordGame_le_typed S count A hcount
    have h2 : (Experiment.succProbability
          (multiKeyEufCmaExperiment (S.toScheme n) (m + 1) (A.toTyped n m)) : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) *
          (Experiment.succProbability
            ((S.toScheme n).eufCmaExperiment
              (singleKeyOfMultiKeyForger (S.toScheme n) m (A.toTyped n m))) : ℝ) := by
      exact_mod_cast multiKeyEufCma_succProbability_le (S.toScheme n) m (A.toTyped n m)
    have h3 := succProbability_eufCmaGame_singleKeyOfMultiKeyForgerWord_eq
      S count sigBound A hcount hsigBound
    rw [hcount] at h3
    exact h1.trans (h2.trans_eq h3)

/-- Asymptotic word-level multi-key EUF-CMA security step: if `S : WordSignatureScheme` satisfies
`S.EUFCMA` and `count` is unary polynomial-time computable, every uniform strict oracle-PPT
`WordMultiKeyForger` has negligible winning probability in `multiKeyEufCmaWordGame S count`. -/
theorem negligible_multiKeyEufCmaWordGame_of_eufCma
    (S : WordSignatureScheme) (hEUF : S.EUFCMA)
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary)
    (A : WordMultiKeyForger) (hA : IsOraclePPT encWordMultiKeyForgery A) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (multiKeyEufCmaWordGame S count A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := S.toSignatureScheme.exists_sign_length_bound
  have hsingle := hEUF.negligible
    (singleKeyOfMultiKeyForgerWord S count sigBound A)
    (isOraclePPT_singleKeyOfMultiKeyForgerWord S hcount hsigPoly hA)
  have hle : ∀ n,
      (Game.succProbability (ProbComp.eval (multiKeyEufCmaWordGame S count A n)) : ℝ) ≤
        ((dyadicSize (count n) : ℕ) : ℝ) *
          (Game.succProbability
            (ProbComp.eval
              (S.eufCmaGame (singleKeyOfMultiKeyForgerWord S count sigBound A) n)) : ℝ) :=
    fun n => succProbability_multiKeyEufCmaWordGame_le S count sigBound A n (hsigLen n)
  negligible using hle

end Cslib.Crypto.Signature
