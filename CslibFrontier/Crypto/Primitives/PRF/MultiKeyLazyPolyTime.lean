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
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
public import CslibFrontier.Crypto.Primitives.PRF.MultiKeyLazy
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time multi-key lazy-cache PRF reduction witness

This module provides a uniform strict oracle-PPT word-level realization of
`Cslib.Crypto.PRF.multiKeyPrfReduction` (`CslibFrontier/Crypto/Primitives/PRF/MultiKeyLazy.lean`)
over `Cslib.Crypto.PseudorandomFunctionOn` (arbitrary parameter-indexed valid input domains
`valid : ℕ → List Bool → Bool`, including infinite domains, with unary polynomial-time output width
`outLen` and slot bound `Q`).

Because `IsOraclePPT` fixes a finite oracle operation type, a `WordMultiKeyPrfDistinguisher`
queries the single `Unit` word port with `WordMultiKeyPrfQuery` words (framed unary `slot`, then
raw `input` bits), decoded totally by `wordMultiKeyPrfQueryDecoder`. Requests with `slot ≥ Q n` or
`valid n input = false` receive `[]` locally without querying the external oracle or mutating state.

Because strict-PPT machines flip fair coins, `multiKeyPrfReductionWord` draws its challenge slot
from `ProbComp.sampleDyadicIndex (Q n)` (uniform on `Fin (dyadicSize (Q n))`, where
`Q n < dyadicSize (Q n) ≤ 2 * (Q n + 1)`). On active slots `slotStar < Q n`, it delegates directly
to `multiKeyPrfReduction` adapted through word codecs (normalizing external oracle replies to
`outLen n` bits via `BitString.ofList`, and answering valid requests via `wordPrfEval`). On
inactive padding slots `slotStar ≥ Q n`, it returns `false` immediately in both worlds, giving an
exact dyadic-scaled advantage equality against `multiKeyPrfReduction` across both real and ideal
worlds. (`wordSlotPrfHandler` is retained as a public word-level slot handler.)

## Main definitions

* `Cslib.Crypto.PRF.WordMultiKeyPrfQuery`,
  `Cslib.Crypto.PRF.encWordMultiKeyPrfQuery`,
  `Cslib.Crypto.PRF.wordMultiKeyPrfQueryDecoder`: single-port multi-key PRF query, framed
  encoding, and total decoder.
* `Cslib.Crypto.PRF.WordMultiKeyPrfDistinguisher`,
  `Cslib.Crypto.PRF.wordPrfEval`,
  `Cslib.Crypto.PRF.WordMultiKeyPrfDistinguisher.toTyped`: word-level multi-key PRF distinguisher,
  fixed-width `BitString` view of `family`, and typed adapter satisfying `slot < Q n` and
  `valid n input = true`.
* `Cslib.Crypto.PRF.WordMultiKeyPrfState`,
  `Cslib.Crypto.PRF.multiKeyPrfWordOracle`,
  `Cslib.Crypto.PRF.multiKeyPrfWordGame`: word-level lazy multi-key PRF state, oracle, and
  experiment (`ideal = false` real vs. `ideal = true` independent lazy uniform random functions).
* `Cslib.Crypto.PRF.wordSlotPrfHandler`,
  `Cslib.Crypto.PRF.multiKeyPrfReductionWord`: stateful lazy word-level slot handler and
  dyadic-sampled single-key PRF reduction.

## Main results

* `Cslib.Crypto.PRF.isQueryBounded_multiKeyPrfReductionWord`: 1-to-1 external query preservation.
* `Cslib.Crypto.PRF.isOraclePPT_multiKeyPrfReductionWord`: uniform strict `IsOraclePPT`
  certificate for `multiKeyPrfReductionWord`.
* `Cslib.Crypto.PRF.eval_multiKeyPrfWordGame_eq_typed`: exact `PMF` law equality between
  `multiKeyPrfWordGame` and `multiKeyPrfExperiment` for both worlds.
* `Cslib.Crypto.PRF.advantage_prfGameOn_multiKeyPrfReductionWord_eq`: exact dyadic-scaled
  advantage equality between `multiKeyPrfReduction` and `multiKeyPrfReductionWord` across both
  worlds (including `Q n = 0`).
* `Cslib.Crypto.PRF.advantage_multiKeyPrfWordGame_eq`: exact `dyadicSize (Q n)`-factor
  word-level multi-key PRF identity.
* `Cslib.Crypto.PRF.negligible_multiKeyPrfWordGame_of_prf`,
  `Cslib.Crypto.PRF.negligible_multiKeyPrfWordGame_of_prfOver`: asymptotic multi-key lazy PRF
  security from `PseudorandomFunctionOn` and `PseudorandomFunctionOver`.

## References

Original word-level strict-PPT certification of `PRF.multiKeyPrfReduction` over
`PseudorandomFunctionOn` ([BonehShoup2023], Attack Game 4.2, Definitions 4.2 and 4.4, and
Exercise 4.26, pp. 132–141 and 174–175).
-/

public section

namespace Cslib.Crypto.PRF

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Word-level encodings and adversary interface -/

/-- Word-level multi-key PRF query `(slot, input)` carried on the single `Unit` oracle port. -/
structure WordMultiKeyPrfQuery where
  /-- Key-slot index (encoded in unary). -/
  slot : ℕ
  /-- PRF input bit string. -/
  input : List Bool
  deriving DecidableEq

/-- Framed encoding and total decoder for `WordMultiKeyPrfQuery` (framed unary `slot`, then raw
`input` bits). -/
dec_structure encWordMultiKeyPrfQuery wordMultiKeyPrfQueryDecoder : WordMultiKeyPrfQuery where
  slot : Decoder.unary, input : Decoder.bits

attribute [fun_prop] encWordMultiKeyPrfQuery_slot_polyTime encWordMultiKeyPrfQuery_input_polyTime
  encWordMultiKeyPrfQuery_mk_polyTime

/-- Adaptive word-level multi-key PRF distinguisher querying `WordMultiKeyPrfQuery` words on the
single `Unit` oracle port. -/
abbrev WordMultiKeyPrfDistinguisher : Type := OracleDistinguisher

/-- View a word-level keyed function `family` as outputting `BitString outWidth` words. -/
@[expose] def wordPrfEval (family : List Bool → List Bool → List Bool) (outWidth : ℕ)
    (key input : List Bool) : BitString outWidth :=
  BitString.ofList outWidth (family key input)

/-- Adapt a `WordMultiKeyPrfDistinguisher` to the typed `MultiKeyPrfQuery (List Bool)` interface at
security parameter `n`. Queries with `slot ≥ Q n` or `valid n input = false` return `[]` locally
without calling the typed oracle, so every typed query satisfies `slot < Q n` and
`valid n input = true`. -/
@[expose] def WordMultiKeyPrfDistinguisher.toTyped (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (P : WordMultiKeyPrfDistinguisher) (n : ℕ) :
    ProbOracleComp (fun _ : MultiKeyPrfQuery (List Bool) => BitString (outLen n)) Bool :=
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      let q := wordMultiKeyPrfQueryDecoder.decode req.2
      if q.slot < Q n && valid n q.input then
        List.ofFn <$> ProbOracleComp.query ⟨q.slot, q.input⟩
      else pure [])
    (P n [])

/-- Every query emitted by `WordMultiKeyPrfDistinguisher.toTyped` targets a slot `< Q n`. -/
theorem WordMultiKeyPrfDistinguisher.toTyped_queriesSatisfy_slot
    (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ) (P : WordMultiKeyPrfDistinguisher) (n : ℕ) :
    (P.toTyped valid outLen Q n).QueriesSatisfy fun q => q.slot < Q n := by
  refine ProbOracleComp.queriesSatisfy_simulate (fun req => ?_) (P n [])
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.QueriesSatisfy.query h.1)
  · exact OracleComp.QueriesSatisfy.pure []

/-- Every query emitted by `WordMultiKeyPrfDistinguisher.toTyped` satisfies `valid n q.input`. -/
theorem WordMultiKeyPrfDistinguisher.toTyped_queriesSatisfy_valid
    (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ) (P : WordMultiKeyPrfDistinguisher) (n : ℕ) :
    (P.toTyped valid outLen Q n).QueriesSatisfy fun q => valid n q.input = true := by
  refine ProbOracleComp.queriesSatisfy_simulate (fun req => ?_) (P n [])
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.QueriesSatisfy.query h.2)
  · exact OracleComp.QueriesSatisfy.pure []

/-! ### Word-level lazy multi-key PRF state, experiment, and reduction -/

/-- Lazy state for word-level multi-key PRF experiments and hybrid reductions: lazily sampled
`n`-bit real keys per slot and lazily sampled `outLen n`-bit ideal outputs per `(slot, input)`. -/
structure WordMultiKeyPrfState where
  /-- Lazily sampled real PRF keys indexed by slot. -/
  keys : List (ℕ × List Bool)
  /-- Lazily sampled ideal random-function outputs indexed by `(slot, input)`. -/
  caches : List (WordMultiKeyPrfQuery × List Bool)
  deriving DecidableEq

/-- Internal framed encoding of `WordMultiKeyPrfState`. -/
private enc_structure encWordMultiKeyPrfState : WordMultiKeyPrfState where
  keys : (encMemoCache encUnary encBits),
  caches : (encMemoCache encWordMultiKeyPrfQuery encBits)

attribute [fun_prop] encWordMultiKeyPrfState_keys_polyTime encWordMultiKeyPrfState_caches_polyTime
  encWordMultiKeyPrfState_mk_polyTime

/-- Stateful word-level multi-key PRF oracle (`ideal = false` real lazily sampled `n`-bit keys
evaluated under `family`, `ideal = true` independent lazy uniform `outLen n`-bit caches). Out-of-
range slots (`slot ≥ Q n`) and invalid inputs (`valid n input = false`) return `[]`. -/
@[expose] noncomputable def multiKeyPrfWordOracle (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool) (ideal : Bool) (n : ℕ)
    (req : Unit × List Bool) (st : WordMultiKeyPrfState) :
    ProbComp (List Bool × WordMultiKeyPrfState) :=
  let q := wordMultiKeyPrfQueryDecoder.decode req.2
  if q.slot < Q n && valid n q.input then
    if ideal then do
      let (y, caches') ← memoize (fun _ => BitString.sampleList (outLen n)) q st.caches
      return (y, ⟨st.keys, caches'⟩)
    else do
      let (k, keys') ← memoize (fun _ => BitString.sampleList n) q.slot st.keys
      return ((family k q.input).take (outLen n), ⟨keys', st.caches⟩)
  else
    pure ([], st)

/-- Word-level adaptive `Q n`-key lazy PRF experiment (`ideal = false` real vs. `ideal = true`
independent lazy uniform random functions). -/
@[expose] noncomputable def multiKeyPrfWordGame (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (P : WordMultiKeyPrfDistinguisher) (ideal : Bool) (n : ℕ) : ProbComp Bool :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (multiKeyPrfWordOracle valid outLen Q family ideal n))
    (P n [])).run ⟨[], []⟩

/-- Stateful lazy word-level PRF hybrid handler embedding the external single-key PRF oracle at
`slotStar`: valid in-range slots `< slotStar` use a lazy uniform `outLen n`-bit cache, slot
`slotStar` forwards `q.input` to the external oracle (capped at `outLen n` bits), and slots
`> slotStar` lazily sample `n`-bit real keys evaluated under `family` (capped at `outLen n` bits).
Out-of-range or invalid requests return `[]` locally. -/
@[expose] noncomputable def wordSlotPrfHandler (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (n slotStar : ℕ) (req : Unit × List Bool) (st : WordMultiKeyPrfState) :
    FunctionOracleComp Unit (List Bool × WordMultiKeyPrfState) :=
  let q := wordMultiKeyPrfQueryDecoder.decode req.2
  if q.slot < Q n && valid n q.input then
    if q.slot < slotStar then do
      let (y, caches') ←
        ProbOracleComp.sample (memoize (fun _ => BitString.sampleList (outLen n)) q st.caches)
      return (y, ⟨st.keys, caches'⟩)
    else if q.slot = slotStar then do
      let y ← List.take (outLen n) <$> ProbOracleComp.query ((), q.input)
      return (y, st)
    else do
      let (k, keys') ←
        ProbOracleComp.sample (memoize (fun _ => BitString.sampleList n) q.slot st.keys)
      return ((family k q.input).take (outLen n), ⟨keys', st.caches⟩)
  else
    pure ([], st)

/-- Word-level strict oracle-PPT realization of `multiKeyPrfReduction`: draws `slotStar` uniformly
from `Fin (dyadicSize (Q n))`; on active indices `slotStar < Q n`, runs the canonical
`multiKeyPrfReduction` adapted through word codecs on `P n aux`, and on padding indices
`slotStar ≥ Q n`, returns `false` without querying the external oracle. -/
@[expose] noncomputable def multiKeyPrfReductionWord (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (P : WordMultiKeyPrfDistinguisher) : OracleDistinguisher :=
  fun n aux => do
    let slotStar ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q n))
    if slotStar < Q n then
      ProbOracleComp.simulate
        (fun x : List Bool => BitString.ofList (outLen n) <$> ProbOracleComp.query ((), x))
        (multiKeyPrfReduction (BitString.sampleList n) (wordPrfEval family (outLen n)) (Q n)
          (ProbOracleComp.simulate
            (fun req : Unit × List Bool =>
              let q := wordMultiKeyPrfQueryDecoder.decode req.2
              if q.slot < Q n && valid n q.input then
                List.ofFn <$> ProbOracleComp.query ⟨q.slot, q.input⟩
              else pure [])
            (P n aux)))
    else
      pure false

/-! ### Query-budget and uniform strict oracle-PPT certificates -/

/-- `multiKeyPrfReductionWord` preserves any external query budget `qEval`. -/
theorem isQueryBounded_multiKeyPrfReductionWord (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (P : WordMultiKeyPrfDistinguisher) {n qEval : ℕ} {aux : List Bool}
    (hP : (P n aux).IsQueryBounded qEval) :
    (multiKeyPrfReductionWord valid outLen Q family P n aux).IsQueryBounded qEval := by
  refine ProbOracleComp.isCostBounded_sample_bind fun slotStar => ?_
  split_ifs
  · refine ProbOracleComp.isCostBounded_simulate (fun x =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      (multiKeyPrfReduction_queryBound _ _ _ (hP.simulate fun req => ?_))
    dsimp only
    split_ifs
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    · exact .pure _ 1
  · exact .pure false qEval

private noncomputable def wordSlotPrfHandlerPad (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (n slotStar : ℕ) (req : Unit × List Bool) (st : WordMultiKeyPrfState) :
    FunctionOracleComp Unit (List Bool × WordMultiKeyPrfState) :=
  let q := wordMultiKeyPrfQueryDecoder.decode req.2
  if q.slot < Q n && valid n q.input then
    if q.slot < slotStar then do
      let (y, caches') ←
        ProbOracleComp.sample (memoize (fun _ => BitString.sampleList (outLen n)) q st.caches)
      return (y, ⟨st.keys, caches'⟩)
    else if q.slot = slotStar then do
      let y ← List.take (outLen n) <$> ProbOracleComp.query ((), q.input)
      return (BitString.listRow (outLen n) 0 y, st)
    else do
      let (k, keys') ←
        ProbOracleComp.sample (memoize (fun _ => BitString.sampleList n) q.slot st.keys)
      return (BitString.listRow (outLen n) 0 (family k q.input), ⟨keys', st.caches⟩)
  else
    pure ([], st)

private noncomputable def multiKeyPrfReductionWordBody (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (P : WordMultiKeyPrfDistinguisher) : OracleDistinguisher :=
  fun n aux => do
    let slotStar ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (Q n))
    if slotStar < Q n then
      Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (wordSlotPrfHandlerPad valid outLen Q family n slotStar))
        (P n aux)).run ⟨[], []⟩
    else
      pure false

private lemma wordMultiKeyPrfQuery_decode_slot_le (w : List Bool) :
    (wordMultiKeyPrfQueryDecoder.decode w).slot ≤ w.length := by
  simpa only [wordMultiKeyPrfQueryDecoder, Decoder.unary, Decoder.bits, Decoder.pair, Decoder.map,
    Function.comp_def] using length_undelimit_le w

private lemma wordMultiKeyPrfQuery_decode_input_le (w : List Bool) :
    (wordMultiKeyPrfQueryDecoder.decode w).input.length ≤ w.length := by
  simpa only [wordMultiKeyPrfQueryDecoder, Decoder.unary, Decoder.bits, Decoder.pair, Decoder.map,
    Function.comp_def, id_eq] using length_dropDelimited_le w

private lemma length_encWordMultiKeyPrfQuery_decode_le (w : List Bool) :
    (encWordMultiKeyPrfQuery (wordMultiKeyPrfQueryDecoder.decode w)).length ≤ 3 * w.length + 2 := by
  have hslot := wordMultiKeyPrfQuery_decode_slot_le w
  have hinp := wordMultiKeyPrfQuery_decode_input_le w
  enc_len [encWordMultiKeyPrfQuery_apply]

private lemma wordSlotPrfHandlerPad_bounds (valid : ℕ → List Bool → Bool)
    (outLen Q : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (n slotStar : ℕ) (req : Unit × List Bool) (st : WordMultiKeyPrfState)
    (hcache : ∀ entry ∈ st.caches, entry.2.length ≤ outLen n)
    (res : List Bool × WordMultiKeyPrfState)
    (hres : res ∈ OracleComp.support
      (wordSlotPrfHandlerPad valid outLen Q family n slotStar req st)) :
    (∀ entry ∈ res.2.caches, entry.2.length ≤ outLen n) ∧ res.1.length ≤ outLen n ∧
      (encWordMultiKeyPrfState res.2).length ≤
        (encWordMultiKeyPrfState st).length +
          (16 * req.2.length + 4 * n + 2 * outLen n + 20) := by
  have hslot := wordMultiKeyPrfQuery_decode_slot_le req.2
  have hqlen := length_encWordMultiKeyPrfQuery_decode_le req.2
  simp only [wordSlotPrfHandlerPad] at hres
  split_ifs at hres
  · supp_cases hres with ⟨⟨y, caches'⟩, hm, rfl⟩
    simp only [ProbOracleComp.support_sample, ProbComp.eval_memoize, BitString.eval_sampleList]
      at hm
    obtain ⟨hreply, hcache', hgrowth⟩ := memoize_call_size_le encWordMultiKeyPrfQuery encBits
      (fun _ => BitString.uniformList (outLen n))
      (wordMultiKeyPrfQueryDecoder.decode req.2) st.caches (outLen n) hcache
      (fun _ hw => (BitString.length_of_mem_support_uniformList hw).le) (y, caches') hm
    refine ⟨hcache', hreply, ?_⟩
    enc_len [encWordMultiKeyPrfState_apply] at hgrowth ⊢
  · supp_cases hres
    exact ⟨hcache, (BitString.length_listRow (outLen n) 0 _).le, Nat.le_add_right _ _⟩
  · supp_cases hres with ⟨⟨k, keys'⟩, hm, rfl⟩
    simp only [ProbOracleComp.support_sample, ProbComp.eval_memoize, BitString.eval_sampleList]
      at hm
    have hgrowth := memoize_cache_growth_le encUnary encBits
      (fun _ => BitString.uniformList n)
      (wordMultiKeyPrfQueryDecoder.decode req.2).slot st.keys n
      (fun _ hw => (BitString.length_of_mem_support_uniformList hw).le) (k, keys') hm
    refine ⟨hcache, (BitString.length_listRow (outLen n) 0 _).le, ?_⟩
    enc_len [encWordMultiKeyPrfState_apply] at hgrowth ⊢
  · supp_cases hres
    exact ⟨hcache, Nat.zero_le _, Nat.le_add_right _ _⟩

private theorem isOraclePPT_multiKeyPrfReductionWordBody
    {valid : ℕ → List Bool → Bool} {outLen Q : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {P : WordMultiKeyPrfDistinguisher}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hP : IsOraclePPT encBool P) :
    IsOraclePPT encBool (multiKeyPrfReductionWordBody valid outLen Q family P) := by
  let callerEnc : (ℕ × List Bool) × ℕ ↪ List Bool :=
    encProd (encProd encUnary encBits) encUnary
  let encCall := encHandlerCall callerEnc (encFinEnum Unit) encWordMultiKeyPrfState
  have hhandler : IsOraclePPTOn encCall (encProd encBits encWordMultiKeyPrfState)
      (fun ⟨caller, req, st⟩ =>
        wordSlotPrfHandlerPad valid outLen Q family caller.1.1 caller.2 req st) := by
    dsimp only [encCall, callerEnc, encHandlerCall, wordSlotPrfHandlerPad]
    realize_ppt
  have hrun := hP.on.run_interpret_preprocess_open
    (input := callerEnc) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encWordMultiKeyPrfState)
    (handler := fun caller req st =>
      wordSlotPrfHandlerPad valid outLen Q family caller.1.1 caller.2 req st)
    (prepare := Prod.fst)
    (initial := fun _ => (⟨[], []⟩ : WordMultiKeyPrfState))
    (resources := fun caller req =>
      16 * req.length + 4 * caller.1.1 + 2 * outLen caller.1.1 + 20)
    (by dsimp only [callerEnc]; realize_ppt)
    hhandler
    (.const (⟨[], []⟩ : WordMultiKeyPrfState))
    (fun caller st => ∀ entry ∈ st.caches, entry.2.length ≤ outLen caller.1.1)
    (fun _ => by simp)
    (by dsimp only [callerEnc]; realize_ppt)
    (fun caller req st hst res hres => by
      obtain ⟨hst', hreply, hgrowth⟩ := wordSlotPrfHandlerPad_bounds valid outLen Q family
        caller.1.1 caller.2 req st hst res hres
      exact ⟨hst', by omega, hgrowth⟩)
  have _ : IsOraclePPTOn callerEnc encBool (fun caller =>
      Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (wordSlotPrfHandlerPad valid outLen Q family caller.1.1 caller.2))
        (P caller.1.1 caller.1.2)).run ⟨[], []⟩) :=
    hrun.map (f := Prod.fst) (by realize_ppt)
  have _ : IsPPTOn (encProd encUnary encBits) encUnary
      (fun p : ℕ × List Bool => ProbComp.sampleDyadicIndex (Q p.1)) :=
    isPPTOn_sampleDyadicIndex (hQ.comp (ComputableInPolyTime.fst _ _))
  realize_ppt [multiKeyPrfReductionWordBody]

/-! ### Semantic state bridge and exact law equalities -/

private structure SemMultiState where
  keys : ℕ → Option (List Bool)
  caches : ℕ → List Bool → Option (List Bool)

private def typedToSem {w : ℕ}
    (st : MultiKeyPrfState (List Bool) (List Bool) (BitString w)) : SemMultiState :=
  ⟨fun s => st.keys.lookup s, fun s x => ((st.caches.lookup s).getD []).lookup x |>.map List.ofFn⟩

private def wordToSem (st : WordMultiKeyPrfState) : SemMultiState :=
  ⟨fun s => st.keys.lookup s, fun s x => st.caches.lookup ⟨s, x⟩⟩

private lemma beq_of_decEq_eq {α : Type*} [b : BEq α] [LawfulBEq α] (d : DecidableEq α) :
    @instBEqOfDecidableEq α d = b := by
  have hfn : (fun x y => @decide (x = y) (d x y)) = b.beq := by
    funext x y
    by_cases h : x = y
    · subst h; rw [decide_eq_true rfl]; exact (beq_self_eq_true (a := x)).symm
    · rw [decide_eq_false h]; exact (beq_eq_false_iff_ne.mpr h).symm
  cases b
  exact congrArg BEq.mk hfn

private lemma list_lookup_decEq {β : Type*} (d : DecidableEq (List Bool))
    (x : List Bool) (l : List (List Bool × β)) :
    @List.lookup (List Bool) β (@instBEqOfDecidableEq (List Bool) d) x l =
      List.lookup x l := by
  rw [beq_of_decEq_eq d]

private lemma memoize_decEq {β : Type} (d : DecidableEq (List Bool))
    (f : List Bool → ProbComp β) :
    @memoize (List Bool) β ProbComp _ (@instBEqOfDecidableEq (List Bool) d) f =
      memoize f := by
  rw [beq_of_decEq_eq d]

private lemma typed_caches_update {w : ℕ}
    (caches : List (ℕ × List (List Bool × BitString w))) (slot : ℕ) (x : List Bool)
    (y : BitString w) :
    (fun s z =>
      ((((slot, (x, y) :: (caches.lookup slot).getD []) ::
        caches.filter fun p => p.1 != slot).lookup s).getD []).lookup z |>.map List.ofFn) =
      Function.update (fun s z => ((caches.lookup s).getD []).lookup z |>.map List.ofFn) slot
        (Function.update (fun z => ((caches.lookup slot).getD []).lookup z |>.map List.ofFn) x
          (some (List.ofFn y))) := by
  funext s z
  by_cases hs : s = slot
  · subst hs
    simp only [List.lookup_cons, beq_self_eq_true, Option.getD_some, Function.update_self]
    by_cases hz : z = x
    · subst hz; simp only [beq_self_eq_true, Option.map_some, Function.update_self]
    · simp only [beq_eq_false_iff_ne.mpr hz, Function.update_of_ne hz]
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hs, lookup_filter_bne_eq caches hs,
      Function.update_of_ne hs]

private lemma word_caches_update (caches : List (WordMultiKeyPrfQuery × List Bool))
    (slot : ℕ) (x y : List Bool) :
    (fun s z => ((⟨slot, x⟩, y) :: caches).lookup ⟨s, z⟩) =
      Function.update (fun s z => caches.lookup ⟨s, z⟩) slot
        (Function.update (fun z => caches.lookup ⟨slot, z⟩) x (some y)) := by
  funext s z
  by_cases hs : s = slot
  · subst hs
    by_cases hz : z = x
    · subst hz
      simp only [List.lookup_cons, beq_self_eq_true, Function.update_self]
    · have hne : (⟨s, z⟩ : WordMultiKeyPrfQuery) ≠ ⟨s, x⟩ := fun h => hz (by cases h; rfl)
      simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, Function.update_self,
        Function.update_of_ne hz]
  · have hne : (⟨s, z⟩ : WordMultiKeyPrfQuery) ≠ ⟨slot, x⟩ := fun h => hs (by cases h; rfl)
    simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, Function.update_of_ne hs]

private lemma lookup_cons_eq_update {α β : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (l : List (α × β)) (k : α) (v : β) :
    (fun x => ((k, v) :: l).lookup x) = Function.update (fun x => l.lookup x) k (some v) := by
  funext x
  by_cases hx : x = k
  · subst hx; simp only [List.lookup_cons, beq_self_eq_true, Function.update_self]
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hx, Function.update_of_ne hx]

private noncomputable def semEvalIdeal (w : ℕ) (slot : ℕ) (x : List Bool)
    (fs : SemMultiState) : PMF (List Bool × SemMultiState) :=
  match fs.caches slot x with
  | some y => PMF.pure (y, fs)
  | none => (BitString.uniformList w).bind fun y =>
      PMF.pure (y, SemMultiState.mk fs.keys
        (Function.update fs.caches slot (Function.update (fs.caches slot) x (some y))))

private noncomputable def semEvalReal (n : ℕ) (family : List Bool → List Bool → List Bool)
    (slot : ℕ) (x : List Bool) (fs : SemMultiState) : PMF (List Bool × SemMultiState) :=
  match fs.keys slot with
  | some k => PMF.pure (family k x, fs)
  | none => (BitString.uniformList n).bind fun k =>
      PMF.pure (family k x, SemMultiState.mk (Function.update fs.keys slot (some k)) fs.caches)

private noncomputable def semGameOracle (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (ideal : Bool) (n : ℕ)
    (req : Unit × List Bool) (fs : SemMultiState) : PMF (List Bool × SemMultiState) :=
  let q := wordMultiKeyPrfQueryDecoder.decode req.2
  if q.slot < Q n && valid n q.input then
    if ideal then semEvalIdeal (outLen n) q.slot q.input fs
    else semEvalReal n family q.slot q.input fs
  else PMF.pure ([], fs)

private lemma runWith_map_fst_of_deterministic_inv {Q S₁ S₂ α : Type} {spec : Q → Type}
    (O₁ : (q : Q) → StateT S₁ PMF (spec q))
    (O₂ : (q : Q) → StateT S₂ PMF (spec q))
    (rep : S₁ → S₂) (inv : S₁ → Prop)
    (hinv : ∀ q s, inv s → ∀ a s', (a, s') ∈ (O₁ q s).support → inv s')
    (hstep : ∀ q s, inv s → (O₁ q s).map (fun (a, s') => (a, rep s')) = O₂ q (rep s))
    (P : ProbOracleComp spec α) (s₀ : S₁) (hs₀ : inv s₀) :
    (ProbOracleComp.runWith O₁ P s₀).map Prod.fst =
      (ProbOracleComp.runWith O₂ P (rep s₀)).map Prod.fst := by
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    O₁ O₂ (fun s => PMF.pure (rep s)) inv hinv
    (fun q s hs => by
      simp only [PMF.pure_bind, PMF.pure_map]
      exact hstep q s hs)
    P s₀ hs₀
  simpa only [PMF.pure_bind] using hsim

private lemma memoize_uniformList_len_inv {Key : Type} [BEq Key]
    {w : ℕ} {key : Key} {cache : List (Key × List Bool)}
    (hcache : ∀ e ∈ cache, e.2.length = w)
    {res : List Bool × List (Key × List Bool)}
    (hres : res ∈ (memoize (fun _ => BitString.uniformList w) key cache).support) :
    ∀ e ∈ res.2, e.2.length = w := by
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hres with ⟨_, heq⟩ | ⟨_, hv, heq⟩
  · exact heq ▸ hcache
  · intro e he
    rw [heq, List.mem_cons] at he
    exact he.elim (fun h => h ▸ BitString.length_of_mem_support_uniformList hv) (hcache e)

private lemma wordEvalIdeal_inv {n w : ℕ} {q : WordMultiKeyPrfQuery}
    {st : WordMultiKeyPrfState} (hst : ∀ e ∈ st.keys, e.2.length = n)
    {a : List Bool} {st' : WordMultiKeyPrfState}
    (hmem : (a, st') ∈ (ProbComp.eval
      (memoize (fun _ => BitString.sampleList w) q st.caches >>= fun (y, caches') =>
        pure (y, { st with caches := caches' }))).support) :
    ∀ e ∈ st'.keys, e.2.length = n := by
  supp_cases hmem
  exact hst

private lemma wordEvalIdeal_step {w : ℕ} (q : WordMultiKeyPrfQuery) (st : WordMultiKeyPrfState) :
    (ProbComp.eval
      (memoize (fun _ => BitString.sampleList w) q st.caches >>= fun (y, caches') =>
        pure (y, { st with caches := caches' }))).map (fun (a, s') => (a, wordToSem s')) =
      semEvalIdeal w q.slot q.input (wordToSem st) := by
  simp only [semEvalIdeal, wordToSem, ProbComp.eval_bind, memoize]
  cases st.caches.lookup q with
  | some y => simp [pmf_norm]
  | none =>
    simp only [pmf_norm, BitString.eval_sampleList, PMF.map_bind, PMF.pure_map, word_caches_update]

private lemma wordEvalReal_inv {n w : ℕ} {family : List Bool → List Bool → List Bool}
    {q : WordMultiKeyPrfQuery} {st : WordMultiKeyPrfState}
    (hst : ∀ e ∈ st.keys, e.2.length = n) {a : List Bool} {st' : WordMultiKeyPrfState}
    (hmem : (a, st') ∈ (ProbComp.eval
      (memoize (fun _ => BitString.sampleList n) q.slot st.keys >>= fun (k, keys') =>
        pure ((family k q.input).take w, { st with keys := keys' }))).support) :
    ∀ e ∈ st'.keys, e.2.length = n := by
  supp_cases hmem with ⟨⟨k, keys'⟩, hm, _, rfl⟩
  simp only [ProbComp.eval_memoize, BitString.eval_sampleList] at hm
  exact memoize_uniformList_len_inv hst hm

private lemma wordEvalReal_step {n w : ℕ} {family : List Bool → List Bool → List Bool}
    (q : WordMultiKeyPrfQuery) (st : WordMultiKeyPrfState)
    (hst : ∀ e ∈ st.keys, e.2.length = n)
    (hlen : ∀ k, k.length = n → (family k q.input).length = w) :
    (ProbComp.eval
      (memoize (fun _ => BitString.sampleList n) q.slot st.keys >>= fun (k, keys') =>
        pure ((family k q.input).take w, { st with keys := keys' }))).map
        (fun (a, s') => (a, wordToSem s')) =
      semEvalReal n family q.slot q.input (wordToSem st) := by
  simp only [semEvalReal, wordToSem, ProbComp.eval_bind, memoize]
  cases hlu : st.keys.lookup q.slot with
  | some k =>
    simp [pmf_norm, List.take_of_length_le (hlen k (hst _ (List.mem_of_lookup_eq_some hlu))).le]
  | none =>
    simp only [pmf_norm, BitString.eval_sampleList, PMF.map_bind, PMF.pure_map,
      lookup_cons_eq_update]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    simp [List.take_of_length_le (hlen k (BitString.length_of_mem_support_uniformList hk)).le]

private lemma typedEvalIdeal_inv {n w : ℕ} {slot : ℕ} {x : List Bool}
    {st : MultiKeyPrfState (List Bool) (List Bool) (BitString w)}
    (hst : ∀ e ∈ st.keys, e.2.length = n)
    {y : BitString w} {st' : MultiKeyPrfState (List Bool) (List Bool) (BitString w)}
    (hmem : (y, st') ∈ (ProbComp.eval (evalIdealSlot slot x st)).support) :
    ∀ e ∈ st'.keys, e.2.length = n := by
  simp only [evalIdealSlot, list_lookup_decEq] at hmem
  cases hlu : ((st.caches.lookup slot).getD []).lookup x with
  | some _ =>
    rw [hlu] at hmem
    supp_cases hmem
    exact hst
  | none =>
    rw [hlu] at hmem
    supp_cases hmem
    exact hst

private lemma typedEvalIdeal_step {w : ℕ} (slot : ℕ) (x : List Bool)
    (st : MultiKeyPrfState (List Bool) (List Bool) (BitString w)) :
    (ProbComp.eval (evalIdealSlot slot x st)).map (fun (y, s') => (List.ofFn y, typedToSem s')) =
      semEvalIdeal w slot x (typedToSem st) := by
  simp only [evalIdealSlot, semEvalIdeal, typedToSem, list_lookup_decEq]
  cases ((st.caches.lookup slot).getD []).lookup x with
  | some y => simp [pmf_norm]
  | none =>
    simp only [pmf_norm, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, typed_caches_update,
      BitString.uniformList, PMF.bind_map, Function.comp_def, Option.map_none]

private lemma typedEvalReal_inv {n w : ℕ} {family : List Bool → List Bool → List Bool}
    {slot : ℕ} {x : List Bool}
    {st : MultiKeyPrfState (List Bool) (List Bool) (BitString w)}
    (hst : ∀ e ∈ st.keys, e.2.length = n)
    {y : BitString w} {st' : MultiKeyPrfState (List Bool) (List Bool) (BitString w)}
    (hmem : (y, st') ∈ (ProbComp.eval
      (evalRealSlot (BitString.sampleList n) (wordPrfEval family w) slot x st)).support) :
    ∀ e ∈ st'.keys, e.2.length = n := by
  simp only [evalRealSlot] at hmem
  cases hlu : st.keys.lookup slot with
  | some _ =>
    rw [hlu] at hmem
    supp_cases hmem
    exact hst
  | none =>
    rw [hlu] at hmem
    simp only [pmf_norm, BitString.eval_sampleList] at hmem
    supp_cases hmem with ⟨k, hk, _, rfl⟩
    intro e he
    rw [List.mem_cons] at he
    exact he.elim (fun h => h ▸ BitString.length_of_mem_support_uniformList hk) (hst e)

private lemma typedEvalReal_step {n w : ℕ} {family : List Bool → List Bool → List Bool}
    (slot : ℕ) (x : List Bool)
    (st : MultiKeyPrfState (List Bool) (List Bool) (BitString w))
    (hst : ∀ e ∈ st.keys, e.2.length = n)
    (hlen : ∀ k, k.length = n → (family k x).length = w) :
    (ProbComp.eval
      (evalRealSlot (BitString.sampleList n) (wordPrfEval family w) slot x st)).map
        (fun (y, s') => (List.ofFn y, typedToSem s')) =
      semEvalReal n family slot x (typedToSem st) := by
  simp only [evalRealSlot, semEvalReal, typedToSem]
  cases hlu : st.keys.lookup slot with
  | some k =>
    simp [pmf_norm, wordPrfEval,
      BitString.ofFn_ofList (hlen k (hst _ (List.mem_of_lookup_eq_some hlu)))]
  | none =>
    simp only [pmf_norm, BitString.eval_sampleList, PMF.map_bind, PMF.pure_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    have hkl := BitString.length_of_mem_support_uniformList hk
    simp [wordPrfEval, BitString.ofFn_ofList (hlen k hkl), lookup_cons_eq_update]

/-- Exact `PMF` law equality between `multiKeyPrfWordGame` and `multiKeyPrfExperiment` for both
worlds `ideal : Bool`, whenever `family` outputs `outLen n`-bit words on `n`-bit keys and valid
queries. -/
theorem eval_multiKeyPrfWordGame_eq_typed (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher)
    (ideal : Bool) (n : ℕ)
    (hlen : ∀ key query, key.length = n → valid n query = true →
      (family key query).length = outLen n) :
    ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P ideal n) =
      ProbComp.eval (multiKeyPrfExperiment (BitString.sampleList n)
        (wordPrfEval family (outLen n)) (P.toTyped valid outLen Q n) ideal) := by
  have hword : ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P ideal n) =
      (ProbOracleComp.runWith (semGameOracle valid outLen Q family ideal n) (P n [])
        ⟨fun _ => none, fun _ _ => none⟩).map Prod.fst := by
    rw [multiKeyPrfWordGame, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith]
    exact runWith_map_fst_of_deterministic_inv _ _ wordToSem
      (fun st => ∀ e ∈ st.keys, e.2.length = n)
      (fun req st hst a st' hmem => by
        simp only [multiKeyPrfWordOracle] at hmem
        split_ifs at hmem with hqv hi
        · exact wordEvalIdeal_inv hst hmem
        · exact wordEvalReal_inv hst hmem
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          exact hmem.2 ▸ hst)
      (fun req st hst => by
        simp only [multiKeyPrfWordOracle, semGameOracle]
        split_ifs with hqv hi
        · exact wordEvalIdeal_step _ st
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hqv
          exact wordEvalReal_step _ st hst fun k hk => hlen k _ hk hqv.2
        · simp [pmf_norm])
      (P n []) ⟨[], []⟩ (by simp)
  have htyped :
      ProbComp.eval (multiKeyPrfExperiment (BitString.sampleList n)
        (wordPrfEval family (outLen n)) (P.toTyped valid outLen Q n) ideal) =
      (ProbOracleComp.runWith (semGameOracle valid outLen Q family ideal n) (P n [])
        ⟨fun _ => none, fun _ _ => none⟩).map Prod.fst := by
    simp only [multiKeyPrfExperiment, WordMultiKeyPrfDistinguisher.toTyped, ProbComp.eval_map,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
    exact runWith_map_fst_of_deterministic_inv _ _ typedToSem
      (fun st => ∀ e ∈ st.keys, e.2.length = n)
      (fun req st hst a st' hmem => by
        cases ideal <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at hmem <;>
          split_ifs at hmem with hqv
        · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
            PMF.mem_support_map_iff] at hmem
          obtain ⟨⟨y, s'⟩, hm, hEq⟩ := hmem
          exact (Prod.mk.inj hEq).2 ▸ typedEvalReal_inv hst hm
        · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          exact hmem.2 ▸ hst
        · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
            PMF.mem_support_map_iff] at hmem
          obtain ⟨⟨y, s'⟩, hm, hEq⟩ := hmem
          exact (Prod.mk.inj hEq).2 ▸ typedEvalIdeal_inv hst hm
        · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          exact hmem.2 ▸ hst)
      (fun req st hst => by
        dsimp only [semGameOracle]
        cases ideal <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;>
          split_ifs with hqv
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hqv
          simpa only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp,
            Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] using
            typedEvalReal_step (family := family) (w := outLen n) _ _ st hst
              fun k hk => hlen k _ hk hqv.2
        · simp [ProbOracleComp.runWith_pure, pmf_norm]
        · simpa only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp,
            Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] using
            typedEvalIdeal_step (w := outLen n) _ _ st
        · simp [ProbOracleComp.runWith_pure, pmf_norm])
      (P n []) ⟨[], []⟩ (by simp)
  exact hword.trans htyped.symm

private lemma uniform_ite_eq_uniform_ite_bind {α : Type*} {Q D : ℕ} [NeZero D]
    (hQD : Q ≤ D) (f : ℕ → PMF α) (g : PMF α) :
    (PMF.uniformOfFintype (Fin D)).bind (fun i =>
      if i.val < Q then
        match Q with
        | 0 => g
        | q + 1 => (PMF.uniformOfFintype (Fin (q + 1))).bind fun j => f j.val
      else g) =
    (PMF.uniformOfFintype (Fin D)).bind fun i =>
      if i.val < Q then f i.val else g := by
  cases Q with
  | zero => simp
  | succ q =>
    ext x
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype,
      ← Finset.mul_sum, apply_ite (fun p : PMF α => p x)]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i =>
        if i < q + 1 then (↑(q + 1) : ℝ≥0∞)⁻¹ * ∑ j : Fin (q + 1), f j.val x else g x),
      Fin.sum_univ_eq_sum_range (fun i => if i < q + 1 then f i x else g x),
      ← Finset.sum_range_add_sum_Ico _ hQD, ← Finset.sum_range_add_sum_Ico _ hQD]
    congr 1
    · rw [Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi),
        Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q))
          (ENNReal.natCast_ne_top _),
        one_mul, Fin.sum_univ_eq_sum_range (fun i => f i x)]
    · exact Finset.sum_congr rfl fun i hi => by
        simp only [Nat.not_lt.mpr (Finset.mem_Ico.mp hi).1, ↓reduceIte]

private noncomputable def typedSlotHandler (outLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (n slotStar : ℕ)
    (qry : MultiKeyPrfQuery (List Bool)) :
    StateT (MultiKeyPrfState (List Bool) (List Bool) (BitString (outLen n)))
      (ProbOracleComp (fun _ : List Bool => BitString (outLen n))) (BitString (outLen n)) :=
  fun st =>
    if qry.slot < slotStar then
      ProbOracleComp.sample (evalIdealSlot qry.slot qry.input st)
    else if qry.slot = slotStar then do
      let y ← ProbOracleComp.query qry.input
      return (y, st)
    else
      ProbOracleComp.sample
        (evalRealSlot (BitString.sampleList n) (wordPrfEval family (outLen n))
          qry.slot qry.input st)

private lemma runWith_slotTyped_eq_wordPad {State : Type}
    (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher)
    (n slotStar : ℕ) (aux : List Bool)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (state : State) :
    ProbOracleComp.runWith
        (fun x => ProbOracleComp.runWith oracle
          (BitString.ofList (outLen n) <$> ProbOracleComp.query ((), x)))
        (Prod.fst <$> (ProbOracleComp.simulateState
          (typedSlotHandler outLen family n slotStar)
          (ProbOracleComp.simulate
            (fun req : Unit × List Bool =>
              let q := wordMultiKeyPrfQueryDecoder.decode req.2
              if q.slot < Q n && valid n q.input then
                List.ofFn <$> ProbOracleComp.query ⟨q.slot, q.input⟩
              else pure [])
            (P n aux))).run ⟨[], []⟩) state =
      ProbOracleComp.runWith oracle
        (Prod.fst <$> (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (wordSlotPrfHandlerPad valid outLen Q family n slotStar))
          (P n aux)).run ⟨[], []⟩) state := by
  let semO (req : Unit × List Bool) (st : SemMultiState × State) :
      PMF (List Bool × (SemMultiState × State)) :=
    let q := wordMultiKeyPrfQueryDecoder.decode req.2
    if q.slot < Q n && valid n q.input then
      if q.slot < slotStar then
        (semEvalIdeal (outLen n) q.slot q.input st.1).map fun p => (p.1, p.2, st.2)
      else if q.slot = slotStar then
        (oracle ((), q.input) st.2).map fun p => (BitString.listRow (outLen n) 0 p.1, st.1, p.2)
      else
        match st.1.keys q.slot with
        | some k => PMF.pure (BitString.listRow (outLen n) 0 (family k q.input), st)
        | none => (BitString.uniformList n).bind fun k =>
            PMF.pure (BitString.listRow (outLen n) 0 (family k q.input),
              SemMultiState.mk (Function.update st.1.keys q.slot (some k)) st.1.caches, st.2)
    else PMF.pure ([], st)
  let mid := (ProbOracleComp.runWith semO (P n aux)
    (⟨fun _ => none, fun _ _ => none⟩, state)).map fun p => (p.1, p.2.2)
  have hlift {S : Type} (toSem : S → SemMultiState)
      (o : Unit × List Bool → StateT (S × State) PMF (List Bool)) (s0 : S)
      (h0 : toSem s0 = ⟨fun _ => none, fun _ _ => none⟩)
      (hstep : ∀ req (st : S × State),
        (o req st).map (fun p => (p.1, toSem p.2.1, p.2.2)) = semO req (toSem st.1, st.2)) :
      (ProbOracleComp.runWith o (P n aux) (s0, state)).map
          (Prod.map Prod.fst id ∘ fun x : Bool × (S × State) => ((x.1, x.2.1), x.2.2)) = mid := by
    dsimp only [mid]
    rw [← h0, show (Prod.map Prod.fst id ∘ fun x : Bool × (S × State) => ((x.1, x.2.1), x.2.2)) =
        (fun p => (p.1, p.2.2)) ∘ Prod.map id (fun p : S × State => (toSem p.1, p.2)) from rfl,
      ← PMF.map_comp]
    exact congrArg (PMF.map fun p => (p.1, p.2.2))
      (ProbOracleComp.runWith_map_state o semO (fun p => (toSem p.1, p.2)) hstep (P n aux)
        (s0, state))
  refine Eq.trans (b := mid) ?_ (Eq.symm ?_)
  · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulateState,
      ProbOracleComp.runWith_simulate, PMF.map_comp]
    refine hlift typedToSem _ ⟨[], []⟩ (by simp [typedToSem]) fun req ⟨st, ext⟩ => ?_
    dsimp only [StateT.run, semO]
    set q := wordMultiKeyPrfQueryDecoder.decode req.2
    split_ifs with hqv hlt heq
    · have h := congrArg (PMF.map fun p => (p.1, p.2, ext))
        (typedEvalIdeal_step (w := outLen n) q.slot q.input st)
      simpa only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, typedSlotHandler,
        hlt, ↓reduceIte, ProbOracleComp.runWith_sample, PMF.map_comp, PMF.map_bind,
        PMF.pure_map, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq, Function.comp_def,
        ← PMF.bind_pure_comp] using h
    · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, typedSlotHandler,
        heq, lt_irrefl, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
        PMF.bind_bind, PMF.pure_bind, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq,
        Function.comp_def, BitString.listRow_zero, PMF.map]
    · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, typedSlotHandler,
        hlt, heq, ↓reduceIte, ProbOracleComp.runWith_sample, evalRealSlot, typedToSem]
      cases st.keys.lookup q.slot with
      | some k => simp [pmf_norm, wordPrfEval, BitString.listRow_zero]
      | none =>
        simp only [pmf_norm, BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind,
          Prod.map_apply, id_eq, Function.comp_def, wordPrfEval, BitString.listRow_zero,
          lookup_cons_eq_update, PMF.map]
    · simp [ProbOracleComp.runWith_pure, PMF.pure_map]
  · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret, PMF.map_comp]
    refine hlift wordToSem _ ⟨[], []⟩ (by simp [wordToSem]) fun req ⟨st, ext⟩ => ?_
    dsimp only [StateT.run, wordSlotPrfHandlerPad, semO]
    set q := wordMultiKeyPrfQueryDecoder.decode req.2
    split_ifs with hqv hlt heq
    · have h := congrArg (PMF.map fun p => (p.1, p.2, ext))
        (wordEvalIdeal_step (w := outLen n) q st)
      simpa only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map, PMF.map_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
        ← PMF.bind_pure_comp] using h
    · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.bind_bind,
        PMF.pure_bind, Prod.map_fst, Prod.map_snd, id_eq, Function.comp_def,
        BitString.listRow_zero, BitString.ofList_take, PMF.map]
    · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, wordToSem, memoize]
      cases st.keys.lookup q.slot with
      | some k => simp [pmf_norm]
      | none =>
        simp only [pmf_norm, BitString.eval_sampleList, PMF.map_bind, PMF.pure_map,
          PMF.bind_bind, PMF.pure_bind, lookup_cons_eq_update]
    · simp [ProbOracleComp.runWith_pure, PMF.pure_map]

private lemma runWith_multiKeyPrfReductionWord_eq_body {State : Type}
    (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher)
    (n : ℕ) (aux : List Bool)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (state : State) :
    ProbOracleComp.runWith oracle
        (multiKeyPrfReductionWord valid outLen Q family P n aux) state =
      ProbOracleComp.runWith oracle
        (multiKeyPrfReductionWordBody valid outLen Q family P n aux) state := by
  simp only [multiKeyPrfReductionWord, multiKeyPrfReductionWordBody,
    ProbOracleComp.runWith_sample_bind, ProbComp.eval_sampleDyadicIndex, PMF.bind_map,
    Function.comp_def]
  let step (s : ℕ) : PMF (Bool × State) :=
    ProbOracleComp.runWith oracle
      (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (wordSlotPrfHandlerPad valid outLen Q family n s))
        (P n aux)).run ⟨[], []⟩) state
  refine (Eq.trans ?_ (uniform_ite_eq_uniform_ite_bind (lt_dyadicSize (Q n)).le step
    (PMF.pure (false, state)))).trans ?_
  · refine congrArg _ (funext fun i => ?_)
    split_ifs with hi
    · cases hQn : Q n with
      | zero => omega
      | succ q =>
        simp only [multiKeyPrfReduction, ProbOracleComp.runWith_simulate,
          ProbOracleComp.runWith_sample_bind, ProbComp.eval_unifFin]
        refine congrArg _ (funext fun j => ?_)
        have hstep := runWith_slotTyped_eq_wordPad valid outLen Q family P n j.val aux oracle state
        rw [hQn, ProbOracleComp.runWith_map] at hstep
        unfold typedSlotHandler at hstep
        rw [ProbOracleComp.runWith_bind]
        simpa only [step, hQn, ProbOracleComp.runWith_pure, PMF.map, Prod.map, id_eq,
          Function.comp_def] using hstep
    · simp [ProbOracleComp.runWith_pure]
  · refine congrArg _ (funext fun i => ?_)
    split_ifs <;> simp [step, ProbOracleComp.runWith_pure]

/-- `multiKeyPrfReductionWord` is uniformly strict oracle-PPT whenever `valid`, unary `outLen`,
unary `Q`, and `family` are computable in plain polynomial time and `P` is uniformly strict
oracle-PPT. -/
theorem isOraclePPT_multiKeyPrfReductionWord
    {valid : ℕ → List Bool → Bool} {outLen Q : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool} {P : WordMultiKeyPrfDistinguisher}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hP : IsOraclePPT encBool P) :
    IsOraclePPT encBool (multiKeyPrfReductionWord valid outLen Q family P) :=
  (isOraclePPT_multiKeyPrfReductionWordBody hvalid houtLen hQ hfamily hP).congr
    fun n aux _ oracle state =>
      (runWith_multiKeyPrfReductionWord_eq_body valid outLen Q family P n aux oracle state).symm

private lemma eval_prfRealGameOn_multiKeyPrfReductionWord
    (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher) (n : ℕ) :
    ProbComp.eval (prfRealGameOn valid family
        (multiKeyPrfReductionWord valid outLen Q family P) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q n)))).bind fun i =>
        if i.val < Q n then
          ProbComp.eval (prfExperiment (BitString.sampleList n) (wordPrfEval family (outLen n))
            (multiKeyPrfReduction (BitString.sampleList n) (wordPrfEval family (outLen n)) (Q n)
              (P.toTyped valid outLen Q n)) false)
        else PMF.pure false := by
  simp only [prfRealGameOn, multiKeyPrfReductionWord, prfExperiment, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
    ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def]
  pmf_swap with i
  split_ifs with hi
  · refine congrArg ((ProbComp.eval (BitString.sampleList n)).bind ·) (funext fun key => ?_)
    rw [ProbOracleComp.run_simulate]
    have hsat := multiKeyPrfReduction_queriesSatisfy (p := fun x => valid n x = true)
      (BitString.sampleList n) (wordPrfEval family (outLen n)) (Q n)
      (P.toTyped_queriesSatisfy_valid valid outLen Q n)
    refine hsat.eval_run_congr fun x hx => ?_
    simp [prfOracleOn, hx, wordPrfEval]
  · simp [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.bind_const]

private lemma eval_prfIdealGameOn_multiKeyPrfReductionWord
    (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGameOn valid outLen
        (multiKeyPrfReductionWord valid outLen Q family P) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q n)))).bind fun i =>
        if i.val < Q n then
          ProbComp.eval (prfExperiment (BitString.sampleList n) (wordPrfEval family (outLen n))
            (multiKeyPrfReduction (BitString.sampleList n) (wordPrfEval family (outLen n)) (Q n)
              (P.toTyped valid outLen Q n)) true)
        else PMF.pure false := by
  simp only [prfIdealGameOn, multiKeyPrfReductionWord, prfExperiment, ↓reduceIte,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample_bind,
    ProbComp.eval_map, ProbComp.eval_sampleDyadicIndex, PMF.map_bind, PMF.bind_map,
    Function.comp_def]
  refine congrArg ((PMF.uniformOfFintype (Fin (dyadicSize (Q n)))).bind ·) (funext fun i => ?_)
  split_ifs with hi
  · rw [ProbOracleComp.runWith_simulate, ProbOracleComp.eval_runState, memoize_decEq]
    let R := multiKeyPrfReduction (BitString.sampleList n) (wordPrfEval family (outLen n)) (Q n)
      (P.toTyped valid outLen Q n)
    have hsat := multiKeyPrfReduction_queriesSatisfy (p := fun x => valid n x = true)
      (BitString.sampleList n) (wordPrfEval family (outLen n)) (Q n)
      (P.toTyped_queriesSatisfy_valid valid outLen Q n)
    let rep : List (List Bool × BitString (outLen n)) → List (List Bool × List Bool) :=
      List.map fun e => (e.1, List.ofFn e.2)
    change (ProbOracleComp.runWith _ R (rep [])).map Prod.fst = _
    refine (PMF.pure_bind (rep [])
        (fun s => (ProbOracleComp.runWith _ R s).map Prod.fst)).symm.trans
      (ProbOracleComp.runWith_map_fst_simulation_of_queries (oracle := _) (oracle' := _)
        (relate := fun c => PMF.pure (rep c))
        (queryInv := fun x => valid n x = true)
        (invariant := fun _ => True)
        (fun _ _ _ _ _ _ _ => trivial) (fun x cache hx _ => ?_) R [] hsat trivial).symm
    simp only [PMF.pure_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      cachedRandomFunctionOracle, cachedSamplerOracle, hx, ↓reduceIte, ProbComp.eval_memoize,
      ProbComp.eval_uniform, BitString.eval_sampleList]
    have hmem := memoize_map (m := PMF) (Function.Embedding.refl (List Bool)) List.ofFn
      (fun _ => PMF.uniformOfFintype (BitString (outLen n)))
      (fun _ => BitString.uniformList (outLen n)) (fun _ => rfl) x cache
    have hmem' := congrArg (PMF.map fun p => (BitString.ofList (outLen n) p.1, p.2)) hmem
    simpa only [rep, PMF.monad_map_eq_map, PMF.map_comp, PMF.map, PMF.bind_bind,
      PMF.pure_bind, Prod.map, id_eq, Function.comp_def, Function.Embedding.refl_apply,
      BitString.ofList_ofFn] using hmem'
  · simp [ProbOracleComp.runWith_pure, PMF.pure_map]

private lemma succProbability_dyadicPadded (Q : ℕ) (G : PMF Bool) :
    (Game.succProbability ((PMF.uniformOfFintype (Fin (dyadicSize Q))).bind fun i =>
      if i.val < Q then G else PMF.pure false) : ℝ) =
      ((Q : ℕ) : ℝ) / (dyadicSize Q : ℝ) * Game.succProbability G := by
  rw [Game.succProbability_uniform, Fintype.card_fin]
  simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
      (Game.succProbability (if i < Q then G else PMF.pure false) : ℝ)),
    ← Finset.sum_range_add_sum_Ico _ (lt_dyadicSize Q).le,
    Finset.sum_congr (g := fun _ => (Game.succProbability G : ℝ)) rfl fun i hi => by
      rw [ite_eq_left (Finset.mem_range.mp hi)],
    Finset.sum_const, Finset.card_range,
    Finset.sum_eq_zero fun i hi => by
      rw [ite_eq_right (Nat.not_lt.mpr (Finset.mem_Ico.mp hi).1)]
      simp [Game.succProbability],
    add_zero, nsmul_eq_mul, mul_div_right_comm]

/-- Exact dyadic-scaled PRF-advantage equality between `multiKeyPrfReduction` (at
`BitString.sampleList n`, `wordPrfEval family (outLen n)`, `Q n`, and `P.toTyped valid outLen Q n`)
and `multiKeyPrfReductionWord` (in `prfRealGameOn valid family` vs. `prfIdealGameOn valid outLen`),
covering both worlds and every `Q n` (including `Q n = 0`). -/
theorem advantage_prfGameOn_multiKeyPrfReductionWord_eq
    (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher) (n : ℕ) :
    ((Q n : ℕ) : ℝ) *
        (prfAdvantage (BitString.sampleList n) (wordPrfEval family (outLen n))
          (multiKeyPrfReduction (BitString.sampleList n) (wordPrfEval family (outLen n)) (Q n)
            (P.toTyped valid outLen Q n)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (ProbComp.eval (prfRealGameOn valid family
            (multiKeyPrfReductionWord valid outLen Q family P) n))
          (ProbComp.eval (prfIdealGameOn valid outLen
            (multiKeyPrfReductionWord valid outLen Q family P) n)) : ℝ) := by
  have hDne : ((dyadicSize (Q n) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (dyadicSize_pos (Q n)).ne'
  simp only [prfAdvantage, Experiment.advantage, Game.coe_advantage,
    eval_prfRealGameOn_multiKeyPrfReductionWord,
    eval_prfIdealGameOn_multiKeyPrfReductionWord,
    succProbability_dyadicPadded, ← mul_sub, abs_mul, abs_div, Nat.abs_cast]
  field_simp [hDne]

/-! ### Concrete and asymptotic word-level multi-key lazy PRF security -/

/-- Exact dyadic-scaled word-level multi-key lazy PRF identity for every `n : ℕ` (including
`Q n = 0`), with loss factor `dyadicSize (Q n) ≤ 2 * (Q n + 1)`. -/
theorem advantage_multiKeyPrfWordGame_eq
    (valid : ℕ → List Bool → Bool) (outLen Q : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (P : WordMultiKeyPrfDistinguisher) (n : ℕ)
    (hlen : ∀ key query, key.length = n → valid n query = true →
      (family key query).length = outLen n) :
    (Game.advantage
        (ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P false n))
        (ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P true n)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (ProbComp.eval (prfRealGameOn valid family
            (multiKeyPrfReductionWord valid outLen Q family P) n))
          (ProbComp.eval (prfIdealGameOn valid outLen
            (multiKeyPrfReductionWord valid outLen Q family P) n)) : ℝ) := by
  rw [eval_multiKeyPrfWordGame_eq_typed valid outLen Q family P false n hlen,
    eval_multiKeyPrfWordGame_eq_typed valid outLen Q family P true n hlen]
  have hhyb : (Experiment.advantage
      (multiKeyPrfExperiment (BitString.sampleList n) (wordPrfEval family (outLen n))
        (P.toTyped valid outLen Q n) false)
      (multiKeyPrfExperiment (BitString.sampleList n) (wordPrfEval family (outLen n))
        (P.toTyped valid outLen Q n) true) : ℝ) =
      ((Q n : ℕ) : ℝ) *
        (prfAdvantage (BitString.sampleList n) (wordPrfEval family (outLen n))
          (multiKeyPrfReduction (BitString.sampleList n) (wordPrfEval family (outLen n)) (Q n)
            (P.toTyped valid outLen Q n)) : ℝ) := by
    exact_mod_cast multiKeyPrf_advantage_eq (BitString.sampleList n)
      (wordPrfEval family (outLen n)) (Q n) (P.toTyped valid outLen Q n)
      (P.toTyped_queriesSatisfy_slot valid outLen Q n)
  exact hhyb.trans (advantage_prfGameOn_multiKeyPrfReductionWord_eq valid outLen Q family P n)

/-- Asymptotic word-level multi-key lazy PRF security step: if `family` satisfies
`PseudorandomFunctionOn valid outLen`, with polynomial-time `valid`, unary `outLen`, and unary
slot bound `Q`, then every uniform strict oracle-PPT `WordMultiKeyPrfDistinguisher` has negligible
distinguishing advantage in `multiKeyPrfWordGame`. -/
theorem negligible_multiKeyPrfWordGame_of_prf
    {valid : ℕ → List Bool → Bool} {outLen Q : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunctionOn valid outLen family)
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (P : WordMultiKeyPrfDistinguisher) (hP : IsOraclePPT encBool P) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P false n))
        (ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P true n)) := by
  have hsingle := hprf.secure
    (multiKeyPrfReductionWord valid outLen Q family P)
    (isOraclePPT_multiKeyPrfReductionWord hvalid houtLen hQ hprf.polyTime hP)
  have hle : ∀ n,
      (Game.advantage
        (ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P false n))
        (ProbComp.eval (multiKeyPrfWordGame valid outLen Q family P true n)) : ℝ) ≤
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (ProbComp.eval (prfRealGameOn valid family
            (multiKeyPrfReductionWord valid outLen Q family P) n))
          (ProbComp.eval (prfIdealGameOn valid outLen
            (multiKeyPrfReductionWord valid outLen Q family P) n)) : ℝ) :=
    fun n => (advantage_multiKeyPrfWordGame_eq valid outLen Q family P n
      (fun key query hk hq => by simpa only [hk] using hprf.length_eq key query (hk ▸ hq))).le
  negligible using hle

/-- Specialization of `negligible_multiKeyPrfWordGame_of_prf` to fixed-length
`PseudorandomFunctionOver inLen outLen family`. -/
theorem negligible_multiKeyPrfWordGame_of_prfOver
    {inLen outLen Q : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunctionOver inLen outLen family)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (P : WordMultiKeyPrfDistinguisher) (hP : IsOraclePPT encBool P) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval (multiKeyPrfWordGame (fun m q => q.length == inLen m)
          outLen Q family P false n))
        (ProbComp.eval (multiKeyPrfWordGame (fun m q => q.length == inLen m)
          outLen Q family P true n)) := by
  have hprfOn : PseudorandomFunctionOn (fun m q => q.length == inLen m) outLen family :=
    { polyTime := hprf.polyTime
      length_eq := fun key query hq =>
        hprf.length_eq key query (beq_iff_eq.mp hq)
      secure := fun A hA => by
        simpa only [eval_prfRealGameOn_length_eq, eval_prfIdealGameOn_length_eq] using
          hprf.secure A hA }
  exact negligible_multiKeyPrfWordGame_of_prf hprfOn
    (by realize_ppt) (hprf.outLen_polyTime hinLen) hQ P hP

end Cslib.Crypto.PRF
