/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Finite
public import CslibFrontier.Crypto.Game.MultiUser
public import CslibFrontier.Crypto.Primitives.PRF.MultiKey
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizeOraclePPT

/-!
# Several independent keys of a pseudorandom function

A pseudorandom function stays pseudorandom when an adversary queries `count` independently keyed
copies at once. Because `IsOraclePPTOn` requires a finite operation type, the general
parameter-dependent (`count n`-key) games `prfPolyMultiRealGame` and `prfPolyMultiIdealGame` run
on the single `Unit` word port, carrying `(channel, query)` encoded with `encMultiKeyRequest`
(framed unary channel index followed by raw query bits). Out-of-range channels (`channel ≥ count`)
and wrong-length queries (`query.length ≠ inWidth`) are rejected with `[]`.

One word-level hybrid reduction `prfMultiReductionWithIndex` (at a binary-encoded index
`selected : ℕ`) and its fair-coin-sampled wrapper `prfMultiSampledReduction` (sampling `selected`
from `indexBits` fair bits and returning `false` on padding indices `selected ≥ count`) serve both
the poly-key single-port interface (used by the cascade reduction in
`CslibFrontier/Crypto/Computational/PseudorandomFunction/Cascade/AdjacentPRF.lean`)
and the constant-count `Fin t`-port interface (`prfMultiRealGame`, `prfMultiIdealGame`,
`prfMultiReduction`, used by Luby–Rackoff and aggregate MAC).

All hybrid telescoping is delegated to the finite multi-key PRF module
`CslibFrontier.Crypto.Primitives.PRF.MultiKey` (`PRF.multiKeyAdvantage_le_sum` and
`PRF.succProbability_multiKey_sub_eq`) through a single table-level equivalence between
`prfMultiReductionWithIndex` and `PRF.multiKeyReduction`.

The theorems here are steps toward [BonehShoup2023], Exercise 4.26 (#5293), not the cited result:
`succProbability_prfPolyMulti_sub_eq` and `PseudorandomFunctionOver.multiKey` use strict fair-coin
sampling over a power-of-two range `2 ^ indexBits` (specifically
`dyadicSize (count n) = 2 ^ (Nat.log 2 (count n) + 1)` in the asymptotic theorem, rather than the
exact factor `count n` of the exercise), while `advantage_prfPolyMulti_le_sum` and
`advantage_prfMultiRealGame_prfMultiIdealGame_le` give the exact sum over `Finset.range count`.

## Main definitions

* `Cslib.Crypto.keyBlock`: the `i`-th `n`-bit block of a word.
* `Cslib.Crypto.prfPolyMultiRealGame`, `Cslib.Crypto.prfPolyMultiIdealGame`: the single-port
  poly-key PRF experiments for arbitrary `inLen`, `outLen` and `count` schedules.
* `Cslib.Crypto.prfMultiReductionWithIndex`, `Cslib.Crypto.prfMultiSampledReduction`: the
  fixed-index and fair-coin-sampled word-level hybrid reductions.
* `Cslib.Crypto.MultiKeyDistinguisher`, `Cslib.Crypto.prfMultiRealGame`,
  `Cslib.Crypto.prfMultiIdealGame`, `Cslib.Crypto.prfMultiReduction`: the constant-count `Fin t`
  multi-key experiments and hybrid reduction.

## Main results

* `Cslib.Crypto.isQueryBounded_prfMultiReductionWithIndex`,
  `Cslib.Crypto.isQueryBounded_prfMultiSampledReduction`,
  `Cslib.Crypto.isQueryBounded_prfMultiReduction`: `1:1` external query preservation.
* `Cslib.Crypto.isOraclePPTOn_prfMultiReductionWithIndex`,
  `Cslib.Crypto.isOraclePPTOn_prfMultiSampledReduction`: polymorphic strict oracle-PPT
  certificates with binary-encoded `selected`.
* `Cslib.Crypto.isOraclePPT_prfMultiReduction`: the constant-count hybrid reduction is oracle PPT.
* `Cslib.Crypto.eval_prfPolyMultiRealGame`: independent-key `PMF` law of `prfPolyMultiRealGame`.
* `Cslib.Crypto.eval_prfPolyMultiRealGame_eq_muOracleGame`: characterizes `prfPolyMultiRealGame`
  as an instance of `Cslib.Crypto.muOracleGame`.
* `Cslib.Crypto.interpret_prfMultiReduction_eq_multiKeyReduction`: the constant-count word
  reduction has the law of `Cslib.Crypto.PRF.multiKeyReduction` against every table.

## Steps toward Exercise 4.26

* `Cslib.Crypto.advantage_prfPolyMulti_le_sum`: poly-key advantage bounded by the sum over
  `Finset.range (count n)` of the fixed-index reduction advantages.
* `Cslib.Crypto.succProbability_prfPolyMulti_sub_eq`: exact signed telescoping gap for the
  sampled reduction with factor `2 ^ indexBits` (`count n ≤ 2 ^ indexBits`).
* `Cslib.Crypto.PseudorandomFunctionOver.multiKey`: asymptotic security for unary
  polynomial-time `inLen` and `count` via dyadic sampling (factor `dyadicSize (count n)`).
* `Cslib.Crypto.advantage_prfMultiRealGame_prfMultiIdealGame_le`,
  `Cslib.Crypto.PseudorandomFunction.multiKey_constantCount`: the constant-count `Fin t` sum bound
  and asymptotic security.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Exercise 4.26 (printed pp. 174–175), parallel composition of a PRF; Section 4.6.1
  (printed pp. 151-154) and Section 6.4.2 (printed pp. 229-230) for the cascade hybrid step; and
  Theorem 4.9 (pp. 144–145) for the Feistel round keys.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Key slicing and single-port request framing -/

/-- The `i`-th block of `n` bits of a word, that is, its bits `i * n` to `i * n + n - 1`. -/
@[expose] def keyBlock (n i : ℕ) (key : List Bool) : List Bool := (key.drop (i * n)).take n

private theorem keyBlock_eq_listRow {n t i : ℕ} {key : List Bool} (hkey : key.length = t * n)
    (hi : i < t) : keyBlock n i key = BitString.listRow n i key := by
  have hle : n ≤ (key.drop (i * n)).length := by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this
    simp only [List.length_drop, hkey]
    omega
  simp only [keyBlock, BitString.listRow, List.take_append_of_le_length hle]

/-- Blocks of a word of `t` blocks have exactly `n` bits. -/
theorem length_keyBlock {n t i : ℕ} {key : List Bool} (hkey : key.length = t * n) (hi : i < t) :
    (keyBlock n i key).length = n := by
  rw [keyBlock_eq_listRow hkey hi, BitString.length_listRow]

/-! ### Single-port poly-key experiments and hybrid reductions -/

/-- The real poly-key PRF experiment on the single `Unit` word port: sample one `count n * n`-bit
key, decode each request word with `decodeMultiKeyRequest`, answer channels below `count n` with
`prfOracle family (inLen n)` under the corresponding `n`-bit `keyBlock` (rejecting queries with
length `≠ inLen n` with `[]`), and reject channels at or above `count n` with `[]`. -/
@[expose] noncomputable def prfPolyMultiRealGame (inLen count : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp Bool := do
  let key ← BitString.sampleList (count n * n)
  (adversary n []).run fun request =>
    let decoded := decodeMultiKeyRequest request.2
    pure (if decoded.1 < count n then
      prfOracle family (inLen n) (keyBlock n decoded.1 key) decoded.2 else [])

/-- The ideal poly-key PRF experiment on the single `Unit` word port: sample `count n` independent
uniform functions `BitString (inLen n) → BitString (outLen n)`, decode each request word with
`decodeMultiKeyRequest`, answer channels below `count n` with `randomFunctionOracle (inLen n)`
(rejecting queries with length `≠ inLen n` with `[]`), and reject channels at or above `count n`
with `[]`. -/
@[expose] noncomputable def prfPolyMultiIdealGame (inLen outLen count : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) : ProbComp Bool := do
  let tables ← ProbComp.uniform (Fin (count n) → BitString (inLen n) → BitString (outLen n))
  (adversary n []).run fun request =>
    let decoded := decodeMultiKeyRequest request.2
    pure (if h : decoded.1 < count n then
      randomFunctionOracle (inLen n) (tables ⟨decoded.1, h⟩) decoded.2 else [])

private abbrev atWidths (family : List Bool → List Bool → List Bool)
    (keyWidth inWidth outWidth : ℕ) (key : BitString keyWidth) (x : BitString inWidth) :
    BitString outWidth :=
  BitString.ofList outWidth (family (List.ofFn key) (List.ofFn x))

private def adaptMultiKeyProgram (count inWidth outWidth : ℕ)
    (program : FunctionOracleComp Unit Bool) :
    PRF.MultiKeyAdversary count (BitString inWidth) (BitString outWidth) :=
  ProbOracleComp.simulate (fun request =>
    let decoded := decodeMultiKeyRequest request.2
    if h : decoded.1 < count ∧ decoded.2.length = inWidth then
      List.ofFn <$> ProbOracleComp.query (⟨decoded.1, h.1⟩, BitString.ofList inWidth decoded.2)
    else pure []) program

private abbrev MultiKeyWordCache := List ((ℕ × List Bool) × List Bool)

/-- One call of the `selected`-th hybrid reduction on a decoded `(channel, query)` pair. Requests
with `channel ≥ count` or `query.length ≠ inWidth` return `[]` without touching the cache or
calling the external oracle. Valid channels below `selected` are lazily sampled uniform
`outWidth`-bit functions; channel `selected` is forwarded to the external oracle; channels above
`selected` evaluate `family` on the `channel`-th `keyWidth`-bit row of `keys`. External and keyed
replies are normalized to `outWidth` bits via `BitString.listRow outWidth 0`. -/
private noncomputable def prfMultiChannelHandler
    (family : List Bool → List Bool → List Bool)
    (keyWidth inWidth outWidth count selected : ℕ) (keys : List Bool)
    (request : ℕ × List Bool) (cache : MultiKeyWordCache) :
    FunctionOracleComp Unit (List Bool × MultiKeyWordCache) :=
  if request.1 < count ∧ request.2.length = inWidth then
    if request.1 < selected then
      ProbOracleComp.sample (memoize (fun _ => BitString.sampleList outWidth) request cache)
    else if request.1 = selected then
      (fun reply => (BitString.listRow outWidth 0 reply, cache)) <$>
        (List.take outWidth <$> ProbOracleComp.query ((), request.2))
    else
      pure (BitString.listRow outWidth 0
        (family (BitString.listRow keyWidth request.1 keys) request.2), cache)
  else pure ([], cache)

/-- Explicit word-level implementation of `prfMultiReductionWithIndex` used for PPT realization. -/
private noncomputable def prfMultiReductionWordBody
    (family : List Bool → List Bool → List Bool)
    (keyWidth inWidth outWidth count selected : ℕ)
    (program : FunctionOracleComp Unit Bool) : FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample (BitString.sampleList (count * keyWidth))
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (fun request => prfMultiChannelHandler family keyWidth inWidth outWidth count selected keys
        (decodeMultiKeyRequest request.2)))
    program).run []

/-- Fixed-index poly-key hybrid reduction on the single `Unit` word port: wraps the canonical
finite reduction `PRF.multiKeyReduction` with bit-string codecs on the external word channel and
on `program`'s decoded multi-key requests. Out-of-range channels and queries of length `≠ inWidth`
are rejected with `[]`. -/
noncomputable def prfMultiReductionWithIndex
    (family : List Bool → List Bool → List Bool)
    (keyWidth inWidth outWidth count selected : ℕ)
    (program : FunctionOracleComp Unit Bool) : FunctionOracleComp Unit Bool :=
  ProbOracleComp.simulate
    (fun x : BitString inWidth =>
      BitString.ofList outWidth <$> ProbOracleComp.query ((), List.ofFn x))
    (PRF.multiKeyReduction (atWidths family keyWidth inWidth outWidth) selected
      (adaptMultiKeyProgram count inWidth outWidth program))

/-- Sampled poly-key hybrid reduction: draw a challenge index from `indexBits` fair bits; if it is
below `count`, run `prfMultiReductionWithIndex` at that index, and otherwise return `false`
without calling the external oracle. -/
@[expose] noncomputable def prfMultiSampledReduction
    (family : List Bool → List Bool → List Bool)
    (keyWidth inWidth outWidth count indexBits : ℕ)
    (program : FunctionOracleComp Unit Bool) : FunctionOracleComp Unit Bool := do
  let selected ← ProbOracleComp.sample (ProbComp.sampleBinaryNat indexBits)
  if selected < count then
    prfMultiReductionWithIndex family keyWidth inWidth outWidth count selected program
  else pure false

/-! ### Query preservation -/

/-- The fixed-index hybrid reduction forwards at most one external query per client query. -/
theorem isQueryBounded_prfMultiReductionWithIndex
    (family : List Bool → List Bool → List Bool)
    (keyWidth inWidth outWidth count selected : ℕ)
    {program : FunctionOracleComp Unit Bool} {budget : ℕ}
    (hbudget : program.IsQueryBounded budget) :
    (prfMultiReductionWithIndex family keyWidth inWidth outWidth count selected
      program).IsQueryBounded budget := by
  rw [prfMultiReductionWithIndex]
  refine ProbOracleComp.isCostBounded_simulate (fun x =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    (PRF.isQueryBounded_multiKeyReduction _ _ (hbudget.simulate fun request => ?_))
  dsimp only
  split_ifs
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  · exact .pure _ 1

/-- The sampled hybrid reduction forwards at most one external query per client query. -/
theorem isQueryBounded_prfMultiSampledReduction
    (family : List Bool → List Bool → List Bool)
    (keyWidth inWidth outWidth count indexBits : ℕ)
    {program : FunctionOracleComp Unit Bool} {budget : ℕ}
    (hbudget : program.IsQueryBounded budget) :
    (prfMultiSampledReduction family keyWidth inWidth outWidth count indexBits
      program).IsQueryBounded budget :=
  ProbOracleComp.isCostBounded_sample_bind fun selected => by
    split_ifs
    · exact isQueryBounded_prfMultiReductionWithIndex family keyWidth inWidth outWidth count
        selected hbudget
    · exact .pure _ budget

/-! ### Efficiency of the hybrid reductions -/

section Efficiency

private abbrev encMultiKeyCache : MultiKeyWordCache ↪ List Bool :=
  encMemoCache encMultiKeyRequest encBits

private structure MultiKeyParams where
  keyWidth : ℕ
  inWidth : ℕ
  outWidth : ℕ
  count : ℕ
  selected : ℕ
  keys : List Bool

/-- Framed unary widths and channel count, framed binary challenge index, and raw key word. -/
private enc_structure encMultiKeyParams : MultiKeyParams where
  keyWidth : encUnary, inWidth : encUnary, outWidth : encUnary, count : encUnary,
  selected : encNat, keys : encBits

private structure MultiKeyCall where
  params : MultiKeyParams
  request : ℕ × List Bool
  cache : MultiKeyWordCache

/-- Framed parameters, framed decoded request, and memoization cache. -/
private enc_structure encMultiKeyCall : MultiKeyCall where
  params : encMultiKeyParams, request : encMultiKeyRequest, cache : encMultiKeyCache

private theorem isOraclePPTOn_prfMultiChannelHandler
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsOraclePPTOn encMultiKeyCall (encProd encBits encMultiKeyCache)
      (fun x : MultiKeyCall => prfMultiChannelHandler family x.params.keyWidth x.params.inWidth
        x.params.outWidth x.params.count x.params.selected x.params.keys x.request x.cache) := by
  have _ : ComputableInPolyTime (fun x : MultiKeyCall => x.request.1) encMultiKeyCall encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  realize_ppt [prfMultiChannelHandler]

private theorem prfMultiChannelHandler_bounds
    (family : List Bool → List Bool → List Bool)
    (keyWidth inWidth outWidth count selected : ℕ) (keys : List Bool)
    (request : ℕ × List Bool) (cache : MultiKeyWordCache)
    (result : List Bool × MultiKeyWordCache)
    (hcache : ∀ entry ∈ cache, entry.2.length ≤ outWidth)
    (hresult : result ∈ OracleComp.support
      (prfMultiChannelHandler family keyWidth inWidth outWidth count selected keys
        request cache)) :
    (∀ entry ∈ result.2, entry.2.length ≤ outWidth) ∧ result.1.length ≤ outWidth ∧
      (encMultiKeyCache result.2).length ≤ (encMultiKeyCache cache).length +
        (4 * (2 * count + 1 + inWidth) + 2 * outWidth + 3) := by
  simp only [prfMultiChannelHandler] at hresult
  split_ifs at hresult with hvalid hlt heq
  · obtain ⟨hch, hlen⟩ := hvalid
    rw [ProbOracleComp.support_sample, ProbComp.eval_memoize, BitString.eval_sampleList] at hresult
    obtain ⟨hreply, hcache', hgrowth⟩ := memoize_call_size_le encMultiKeyRequest encBits
      (fun _ => BitString.uniformList outWidth) request cache outWidth hcache
      (fun _ hw => (BitString.length_of_mem_support_uniformList hw).le) result hresult
    refine ⟨hcache', hreply, ?_⟩
    enc_len [encMultiKeyCache, encMultiKeyRequest] at hgrowth ⊢
  · simp only [OracleComp.mem_supportWith_map_iff] at hresult
    obtain ⟨reply, ⟨raw, _, rfl⟩, rfl⟩ := hresult
    exact ⟨hcache, (BitString.length_listRow outWidth 0 _).le, Nat.le_add_right _ _⟩
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
    exact ⟨hcache, (BitString.length_listRow outWidth 0 _).le, Nat.le_add_right _ _⟩
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
    exact ⟨hcache, Nat.zero_le _, Nat.le_add_right _ _⟩

private theorem runWith_prfMultiReductionWithIndex_eq_word
    (family : List Bool → List Bool → List Bool)
    (keyWidth inWidth outWidth count selected : ℕ)
    (program : FunctionOracleComp Unit Bool) {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (state : State) :
    ProbOracleComp.runWith oracle
        (prfMultiReductionWithIndex family keyWidth inWidth outWidth count selected program) state =
      ProbOracleComp.runWith oracle
        (prfMultiReductionWordBody family keyWidth inWidth outWidth count selected program)
        state := by
  rw [prfMultiReductionWithIndex, prfMultiReductionWordBody, ProbOracleComp.runWith_simulate,
    PRF.multiKeyReduction, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind,
    ProbComp.eval_uniform, BitString.eval_sampleList,
    ← BitString.uniformList_map_listRow_equiv (.refl (Fin count)) keyWidth, PMF.bind_map]
  refine congrArg ((BitString.uniformList (count * keyWidth)).bind ·) (funext fun keys => ?_)
  simp only [Function.comp_apply, Equiv.refl_apply, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_run_interpret, adaptMultiKeyProgram, ProbOracleComp.runWith_simulate,
    PMF.map_comp]
  let keyMap : Fin count × BitString inWidth ↪ ℕ × List Bool :=
    ⟨fun p => (p.1.val, List.ofFn p.2), fun x y h =>
      Prod.ext (Fin.ext (congrArg Prod.fst h)) (List.ofFn_injective (congrArg Prod.snd h))⟩
  let rep (st : PRF.MultiKeyCache count (BitString inWidth) (BitString outWidth) × State) :
      MultiKeyWordCache × State :=
    (st.1.map fun entry => (keyMap entry.1, List.ofFn entry.2), st.2)
  rw [show (Prod.map Prod.fst id ∘ fun x : Bool × _ => ((x.1, x.2.1), x.2.2)) =
      (fun p => (p.1, p.2.2)) ∘ Prod.map id rep from rfl, ← PMF.map_comp]
  refine congrArg (PMF.map fun p => (p.1, p.2.2))
    (ProbOracleComp.runWith_map_state _ _ rep (fun req ⟨cache, s⟩ => ?_) program ([], state))
  dsimp only [rep, StateT.run, prfMultiChannelHandler]
  by_cases hv : (decodeMultiKeyRequest req.2).1 < count ∧
      (decodeMultiKeyRequest req.2).2.length = inWidth
  · simp only [hv, and_self, ↓reduceDIte, ↓reduceIte, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, PRF.multiKeyHandler]
    split_ifs with hlt heq
    · set d := decodeMultiKeyRequest req.2
      simp only [ProbOracleComp.runWith_sample, ProbComp.eval_memoize, ProbComp.eval_uniform,
        BitString.eval_sampleList, PMF.map_comp, Prod.map_apply, id_eq, Function.comp_def]
      have hmem := memoize_map (m := PMF) keyMap List.ofFn
        (fun _ => PMF.uniformOfFintype (BitString outWidth))
        (fun _ => BitString.uniformList outWidth) (fun _ => rfl)
        (⟨d.1, hv.1⟩, BitString.ofList inWidth d.2) cache
      rw [show keyMap (⟨d.1, hv.1⟩, BitString.ofList inWidth d.2) = d from
        Prod.ext rfl (BitString.ofFn_ofList hv.2)] at hmem
      simpa only [PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map fun p => (p.1, p.2, s)) hmem
    · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        BitString.ofFn_ofList hv.2, PMF.map_comp, Prod.map_fst, Prod.map_snd, id_eq,
        Function.comp_def, BitString.listRow_zero, BitString.ofList_take]
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, atWidths,
        BitString.ofFn_ofList (BitString.length_listRow _ _ _),
        BitString.ofFn_ofList hv.2, BitString.listRow_zero, Prod.map_apply, id_eq]
  · simp only [hv, ↓reduceDIte, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]

/-- The fixed-index hybrid reduction is strict oracle PPT on any encoded input type `α`, with
unary-encoded widths and channel count and a binary-encoded challenge index `selected`. -/
theorem isOraclePPTOn_prfMultiReductionWithIndex {α : Type} {input : α ↪ List Bool}
    {program : α → FunctionOracleComp Unit Bool} {family : List Bool → List Bool → List Bool}
    {keyWidth inWidth outWidth count selected : α → ℕ}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hprogram : IsOraclePPTOn input encBool program)
    (hkeyWidth : ComputableInPolyTime keyWidth input encUnary)
    (hinWidth : ComputableInPolyTime inWidth input encUnary)
    (houtWidth : ComputableInPolyTime outWidth input encUnary)
    (hcount : ComputableInPolyTime count input encUnary)
    (hselected : ComputableInPolyTime selected input encNat) :
    IsOraclePPTOn input encBool (fun a =>
      prfMultiReductionWithIndex family (keyWidth a) (inWidth a) (outWidth a) (count a)
        (selected a) (program a)) := by
  let encCaller := encProd input encMultiKeyParams
  let encCall := encHandlerCall encCaller (encFinEnum Unit) encMultiKeyCache
  let handler (caller : α × MultiKeyParams) (request : Unit × List Bool)
      (cache : MultiKeyWordCache) :=
    prfMultiChannelHandler family caller.2.keyWidth caller.2.inWidth caller.2.outWidth
      caller.2.count caller.2.selected caller.2.keys (decodeMultiKeyRequest request.2) cache
  have hhandler : IsOraclePPTOn encCall (encProd encBits encMultiKeyCache)
      (fun ⟨caller, request, cache⟩ => handler caller request cache) :=
    (isOraclePPTOn_prfMultiChannelHandler hfamily).preprocess (input := encCall)
      (prepare := fun ⟨caller, request, cache⟩ =>
        ⟨caller.2, decodeMultiKeyRequest request.2, cache⟩)
      (by realize_ppt [decodeMultiKeyRequest])
  have hrun := hprogram.run_interpret_preprocess_open
    (operationEncoding := encFinEnum Unit) (stateEncoding := encMultiKeyCache)
    (handler := handler) (prepare := Prod.fst) (initial := fun _ => [])
    (resources := fun caller _ =>
      4 * (2 * caller.2.count + 1 + caller.2.inWidth) + 2 * caller.2.outWidth + 3)
    (by realize_ppt) hhandler (.const [])
    (fun caller cache => ∀ entry ∈ cache, entry.2.length ≤ caller.2.outWidth)
    (fun _ => by simp) (by realize_ppt)
    (fun caller request cache hcache result hresult => by
      obtain ⟨hcache', hreply, hgrowth⟩ := prfMultiChannelHandler_bounds family
        caller.2.keyWidth caller.2.inWidth caller.2.outWidth caller.2.count caller.2.selected
        caller.2.keys (decodeMultiKeyRequest request.2) cache result hcache hresult
      exact ⟨hcache', by omega, hgrowth⟩)
  have _ : IsOraclePPTOn (encProd input encBits) encBool (fun p : α × List Bool =>
      Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (fun request => prfMultiChannelHandler family (keyWidth p.1) (inWidth p.1) (outWidth p.1)
            (count p.1) (selected p.1) p.2 (decodeMultiKeyRequest request.2)))
        (program p.1)).run []) :=
    ((hrun.map (f := Prod.fst) (by realize_ppt)).preprocess (input := encProd input encBits)
      (prepare := fun p : α × List Bool =>
        (p.1, ⟨keyWidth p.1, inWidth p.1, outWidth p.1, count p.1, selected p.1, p.2⟩))
      (by realize_ppt))
  refine (by realize_ppt [prfMultiReductionWordBody] :
      IsOraclePPTOn input encBool fun a =>
        prfMultiReductionWordBody family (keyWidth a) (inWidth a) (outWidth a) (count a)
          (selected a) (program a)).congr fun a _ oracle state =>
    (runWith_prfMultiReductionWithIndex_eq_word family (keyWidth a) (inWidth a) (outWidth a)
      (count a) (selected a) (program a) oracle state).symm

/-- The sampled hybrid reduction is strict oracle PPT on any encoded input type `α`, with
unary-encoded widths, channel count and fair-bit width `indexBits`. -/
theorem isOraclePPTOn_prfMultiSampledReduction {α : Type} {input : α ↪ List Bool}
    {program : α → FunctionOracleComp Unit Bool} {family : List Bool → List Bool → List Bool}
    {keyWidth inWidth outWidth count indexBits : α → ℕ}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hprogram : IsOraclePPTOn input encBool program)
    (hkeyWidth : ComputableInPolyTime keyWidth input encUnary)
    (hinWidth : ComputableInPolyTime inWidth input encUnary)
    (houtWidth : ComputableInPolyTime outWidth input encUnary)
    (hcount : ComputableInPolyTime count input encUnary)
    (hbits : ComputableInPolyTime indexBits input encUnary) :
    IsOraclePPTOn input encBool (fun a =>
      prfMultiSampledReduction family (keyWidth a) (inWidth a) (outWidth a) (count a)
        (indexBits a) (program a)) := by
  have _ := isOraclePPTOn_prfMultiReductionWithIndex hfamily
    (hprogram.preprocess (input := encProd input encNat) (prepare := Prod.fst) (by realize_ppt))
    (keyWidth := fun p => keyWidth p.1) (inWidth := fun p => inWidth p.1)
    (outWidth := fun p => outWidth p.1) (count := fun p => count p.1)
    (selected := Prod.snd)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [prfMultiSampledReduction]

end Efficiency

/-! ### Reduction to the finite multi-key PRF hybrid -/

section Correctness

private theorem interpret_prfMultiReductionWithIndex_eq_multiKeyReduction
    (family : List Bool → List Bool → List Bool)
    (keyWidth inWidth outWidth count selected : ℕ)
    (program : FunctionOracleComp Unit Bool)
    (T : BitString inWidth → BitString outWidth) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun req : Unit × List Bool => PMF.pure (randomFunctionOracle inWidth T req.2)))
        (prfMultiReductionWithIndex family keyWidth inWidth outWidth count selected program) =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (T x))
        (PRF.multiKeyReduction (atWidths family keyWidth inWidth outWidth) selected
          (adaptMultiKeyProgram count inWidth outWidth program)) := by
  rw [prfMultiReductionWithIndex, ProbOracleComp.interpret_simulate]
  congr 2 with x : 1
  simp [randomFunctionOracle, PMF.monad_map_eq_map]

/-- The law of `prfPolyMultiRealGame` expressed as a draw of `count n` independent uniform
`n`-bit keys. -/
theorem eval_prfPolyMultiRealGame (inLen count : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfPolyMultiRealGame inLen count family adversary n) =
      (PMF.uniformOfFintype (Fin (count n) → BitString n)).bind fun keys =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
          let decoded := decodeMultiKeyRequest request.2
          PMF.pure (if h : decoded.1 < count n then
            prfOracle family (inLen n) (List.ofFn (keys ⟨decoded.1, h⟩)) decoded.2 else []))
          (adversary n []) := by
  simp only [prfPolyMultiRealGame, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbOracleComp.eval_run, ProbComp.eval_pure]
  rw [← BitString.uniformList_map_listRow_equiv (.refl (Fin (count n))) n, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  have hlen := BitString.length_of_mem_support_uniformList hkey
  simp only [Function.comp_apply, Equiv.refl_apply]
  congr 2 with req : 1
  split_ifs with h
  · rw [keyBlock_eq_listRow hlen h, BitString.ofFn_ofList (BitString.length_listRow _ _ _)]
  · rfl

/-- The canonical real poly-key PRF experiment `prfPolyMultiRealGame` has the exact law of the
generic multi-user oracle game `muOracleGame` with independent uniform `n`-bit keys. -/
theorem eval_prfPolyMultiRealGame_eq_muOracleGame (inLen users : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfPolyMultiRealGame inLen users family adversary n) =
      ProbComp.eval (muOracleGame users BitString.sampleList
        (fun n k (req : Unit × List Bool) => pure (prfOracle family (inLen n) k req.2))
        adversary n) := by
  rw [eval_prfPolyMultiRealGame]
  simp only [muOracleGame, ProbComp.eval_bind, ProbComp.eval_replicate_sampleList, PMF.bind_map,
    ProbOracleComp.eval_run, Function.comp_def, List.map_ofFn]
  congr 1 with keys : 1
  congr 2 with req : 1
  by_cases hu : (decodeMultiKeyRequest req.2).1 < users n
  · simp only [hu, ↓reduceDIte, ↓reduceIte, ProbComp.eval_pure]
    rw [List.getD_ofFn_of_lt (fun i => List.ofFn (keys i)) hu []]
  · simp [hu, ProbComp.eval_pure]

private theorem eval_prfPolyMulti_eq_finite
    {inLen outLen count : ℕ → ℕ} {family : List Bool → List Bool → List Bool} {n : ℕ}
    (hlength : ∀ key query, key.length = n → query.length = inLen n →
      (family key query).length = outLen n)
    (adversary : OracleDistinguisher) :
    ProbComp.eval (prfPolyMultiRealGame inLen count family adversary n) =
      ProbComp.eval (PRF.multiKeyRealExperiment (atWidths family n (inLen n) (outLen n))
        (adaptMultiKeyProgram (count n) (inLen n) (outLen n) (adversary n []))) ∧
    ProbComp.eval (prfPolyMultiIdealGame inLen outLen count adversary n) =
      ProbComp.eval (PRF.multiKeyIdealExperiment
        (adaptMultiKeyProgram (count n) (inLen n) (outLen n) (adversary n []))) := by
  have htable (tables : Fin (count n) → BitString (inLen n) → BitString (outLen n)) :
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
        let d := decodeMultiKeyRequest request.2
        PMF.pure (if h : d.1 < count n then
          randomFunctionOracle (inLen n) (tables ⟨d.1, h⟩) d.2 else [])) (adversary n []) =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun (i, x) =>
        PMF.pure (tables i x))
        (adaptMultiKeyProgram (count n) (inLen n) (outLen n) (adversary n [])) := by
    simp only [adaptMultiKeyProgram, ProbOracleComp.interpret_simulate]
    congr 2 with req : 1
    simp only [randomFunctionOracle]
    split_ifs <;> simp_all
  constructor
  · rw [eval_prfPolyMultiRealGame]
    simp only [PRF.multiKeyRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.eval_run, ProbComp.eval_pure]
    congr 1 with keys : 1
    rw [← htable (fun i => atWidths family n (inLen n) (outLen n) (keys i))]
    congr 2 with req : 1
    dsimp only [atWidths]
    split_ifs with h
    · rw [randomFunctionOracle_keyed hlength]
    · rfl
  · simp only [prfPolyMultiIdealGame, PRF.multiKeyIdealExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbOracleComp.eval_run, ProbComp.eval_pure]
    exact congrArg _ (funext htable)

private theorem eval_prfGames_withIndex
    {inLen outLen count : ℕ → ℕ} {family : List Bool → List Bool → List Bool} {n : ℕ}
    (hlength : ∀ key query, key.length = n → query.length = inLen n →
      (family key query).length = outLen n)
    (selected : ℕ) (adversary : OracleDistinguisher) :
    let R : OracleDistinguisher := fun m aux =>
      prfMultiReductionWithIndex family m (inLen m) (outLen m) (count m) selected
        (adversary m aux)
    let F := atWidths family n (inLen n) (outLen n)
    let A := adaptMultiKeyProgram (count n) (inLen n) (outLen n) (adversary n [])
    ProbComp.eval (prfRealGame inLen family R n) =
      ProbComp.eval (PRF.realExperiment F (PRF.multiKeyReduction F selected A)) ∧
    ProbComp.eval (prfIdealGame inLen outLen R n) =
      ProbComp.eval (PRF.idealExperiment (PRF.multiKeyReduction F selected A)) := by
  constructor
  · simp only [prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList, BitString.uniformList,
      PMF.bind_map, Function.comp_def, ProbOracleComp.eval_run, ProbComp.eval_pure,
      PRF.eval_realExperiment, ← randomFunctionOracle_keyed hlength]
    exact congrArg _ (funext fun key =>
      interpret_prfMultiReductionWithIndex_eq_multiKeyReduction family _ _ _ _ _ _ _)
  · simp only [prfIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.eval_run,
      ProbComp.eval_pure, PRF.eval_idealExperiment]
    exact congrArg _ (funext fun T =>
      interpret_prfMultiReductionWithIndex_eq_multiKeyReduction family _ _ _ _ _ _ T)

/-- Hybrid sum bound, a step toward [BonehShoup2023], Exercise 4.26, not the cited result: at
parameter `n`, the single-port `count n`-key PRF advantage is at most the sum over
`j ∈ Finset.range (count n)` of the single-key PRF advantages of `prfMultiReductionWithIndex`. -/
theorem advantage_prfPolyMulti_le_sum
    {inLen outLen count : ℕ → ℕ} {family : List Bool → List Bool → List Bool} {n : ℕ}
    (hlength : ∀ key query, key.length = n → query.length = inLen n →
      (family key query).length = outLen n)
    (adversary : OracleDistinguisher) :
    Game.advantage
        (ProbComp.eval (prfPolyMultiRealGame inLen count family adversary n))
        (ProbComp.eval (prfPolyMultiIdealGame inLen outLen count adversary n)) ≤
      ∑ j ∈ Finset.range (count n),
        Game.advantage
          (ProbComp.eval (prfRealGame inLen family (fun m aux =>
            prfMultiReductionWithIndex family m (inLen m) (outLen m) (count m) j
              (adversary m aux)) n))
          (ProbComp.eval (prfIdealGame inLen outLen (fun m aux =>
            prfMultiReductionWithIndex family m (inLen m) (outLen m) (count m) j
              (adversary m aux)) n)) := by
  obtain ⟨hreal, hideal⟩ := eval_prfPolyMulti_eq_finite (count := count) hlength adversary
  rw [hreal, hideal]
  refine (PRF.multiKeyAdvantage_le_sum _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
  obtain ⟨hr, hi⟩ := eval_prfGames_withIndex (count := count) hlength j adversary
  simp only [PRF.advantage, hr, hi]

private theorem bind_interpret_prfMultiSampledReduction
    {family : List Bool → List Bool → List Bool} {keyWidth inWidth outWidth : ℕ}
    (count indexBits : ℕ) (source : PMF (BitString inWidth → BitString outWidth))
    (program : FunctionOracleComp Unit Bool) :
    (source.bind fun T => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun req : Unit × List Bool => PMF.pure (randomFunctionOracle inWidth T req.2)))
      (prfMultiSampledReduction family keyWidth inWidth outWidth count indexBits program)) =
    (PMF.uniformOfFintype (Fin (2 ^ indexBits))).bind fun i =>
      if i.val < count then
        source.bind fun T => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
            fun x => PMF.pure (T x))
          (PRF.multiKeyReduction (atWidths family keyWidth inWidth outWidth) i.val
            (adaptMultiKeyProgram count inWidth outWidth program))
      else PMF.pure false := by
  simp only [← OracleComp.evalWith_eq_interpret, prfMultiSampledReduction,
    OracleComp.evalWith_bind, ProbOracleComp.evalWith_sumHandler_unifOracle_sample,
    ProbComp.eval_sampleBinaryNat, pmf_norm]
  pmf_swap with i
  split_ifs with hi
  · congr 1 with T : 1
    simp only [OracleComp.evalWith_eq_interpret]
    exact interpret_prfMultiReductionWithIndex_eq_multiKeyReduction family keyWidth inWidth
      outWidth count i.val program T
  · simp only [OracleComp.evalWith_pure, PMF.bind_const]

/-- Signed telescoping identity for the fair-coin-sampled poly-key reduction, a step toward
[BonehShoup2023], Exercise 4.26, not the cited result: whenever `count n ≤ 2 ^ indexBits n`, the
signed real-minus-ideal success-probability gap equals `2 ^ indexBits n` times that of
`prfMultiSampledReduction` against the single-key PRF games. Retaining the sign lets callers
such as the cascade reduction telescope across an outer hybrid before taking the absolute value. -/
theorem succProbability_prfPolyMulti_sub_eq
    {inLen outLen count : ℕ → ℕ} {family : List Bool → List Bool → List Bool} {n : ℕ}
    (hlength : ∀ key query, key.length = n → query.length = inLen n →
      (family key query).length = outLen n)
    (adversary : OracleDistinguisher) (indexBits : ℕ → ℕ) (hcap : count n ≤ 2 ^ indexBits n) :
    let reduction : OracleDistinguisher := fun m aux =>
      prfMultiSampledReduction family m (inLen m) (outLen m) (count m) (indexBits m)
        (adversary m aux)
    (Game.succProbability
        (ProbComp.eval (prfPolyMultiRealGame inLen count family adversary n)) : ℝ) -
      Game.succProbability
        (ProbComp.eval (prfPolyMultiIdealGame inLen outLen count adversary n)) =
    (↑(2 ^ indexBits n : ℕ) : ℝ) *
      ((Game.succProbability (ProbComp.eval (prfRealGame inLen family reduction n)) : ℝ) -
        Game.succProbability (ProbComp.eval (prfIdealGame inLen outLen reduction n))) := by
  dsimp only
  obtain ⟨hreal, hideal⟩ := eval_prfPolyMulti_eq_finite (count := count) hlength adversary
  let F := atWidths family n (inLen n) (outLen n)
  let realSrc := (PMF.uniformOfFintype (BitString n)).map F
  let idealSrc := PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))
  have hr : ProbComp.eval (prfRealGame inLen family (fun m aux =>
        prfMultiSampledReduction family m (inLen m) (outLen m) (count m) (indexBits m)
          (adversary m aux)) n) =
      (PMF.uniformOfFintype (Fin (2 ^ indexBits n))).bind fun i =>
        if i.val < count n then
          ProbComp.eval (PRF.realExperiment F (PRF.multiKeyReduction F i.val
            (adaptMultiKeyProgram (count n) (inLen n) (outLen n) (adversary n []))))
        else PMF.pure false := by
    have h := bind_interpret_prfMultiSampledReduction (family := family) (keyWidth := n)
      (count n) (indexBits n) realSrc (adversary n [])
    simpa only [realSrc, F, atWidths, PMF.bind_map, Function.comp_def, prfRealGame,
      ProbComp.eval_bind, BitString.eval_sampleList, BitString.uniformList, ProbOracleComp.eval_run,
      ProbComp.eval_pure, randomFunctionOracle_keyed hlength, PRF.eval_realExperiment] using h
  have hi : ProbComp.eval (prfIdealGame inLen outLen (fun m aux =>
        prfMultiSampledReduction family m (inLen m) (outLen m) (count m) (indexBits m)
          (adversary m aux)) n) =
      (PMF.uniformOfFintype (Fin (2 ^ indexBits n))).bind fun i =>
        if i.val < count n then
          ProbComp.eval (PRF.idealExperiment (PRF.multiKeyReduction F i.val
            (adaptMultiKeyProgram (count n) (inLen n) (outLen n) (adversary n []))))
        else PMF.pure false := by
    have h := bind_interpret_prfMultiSampledReduction (family := family) (keyWidth := n)
      (count n) (indexBits n) idealSrc (adversary n [])
    simpa only [idealSrc, prfIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.eval_run, ProbComp.eval_pure, PRF.eval_idealExperiment] using h
  rw [hreal, hideal, hr, hi]
  exact PRF.succProbability_multiKey_sub_eq F _ (2 ^ indexBits n) hcap

/-- Asymptotic poly-key parallel composition step toward [BonehShoup2023], Exercise 4.26
(#5293), not the cited result: for unary polynomial-time input width `inLen` and key count `count`
(with `outLen` derived via `PseudorandomFunctionOver.outLen_polyTime`), a
`PseudorandomFunctionOver inLen outLen` stays indistinguishable from `count n` independent uniform
random functions against every strict oracle-PPT adversary on the single `Unit` port. The
underlying uniform reduction samples its challenge index with `Nat.log 2 (count n) + 1` fair bits,
incurring factor `dyadicSize (count n) = 2 ^ (Nat.log 2 (count n) + 1)` rather than exact
`count n` (and in particular strict padding for non-powers of two and a factor of `2` at powers
of two). -/
theorem PseudorandomFunctionOver.multiKey
    {inLen outLen count : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hfamily : PseudorandomFunctionOver inLen outLen family)
    (hIn : ComputableInPolyTime inLen encUnary encUnary)
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (prfPolyMultiRealGame inLen count family adversary n))
      (fun adversary n => ProbComp.eval (prfPolyMultiIdealGame inLen outLen count adversary n))
      (IsOraclePPT encBool) := by
  intro adversary hA
  let bits (n : ℕ) := Nat.log 2 (count n) + 1
  let reduction : OracleDistinguisher := fun n aux =>
    prfMultiSampledReduction family n (inLen n) (outLen n) (count n) (bits n) (adversary n aux)
  have hOut := hfamily.outLen_polyTime hIn
  have hppt : IsOraclePPT encBool reduction :=
    isOraclePPTOn_prfMultiSampledReduction hfamily.polyTime hA
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  have _ := hfamily.secure reduction hppt
  negligible using fun n => by
    have hlen : ∀ key query, key.length = n → query.length = inLen n →
        (family key query).length = outLen n := fun key query hk hq => by
      simpa only [hk] using hfamily.length_eq key query (by rwa [hk])
    have heq : Game.advantage
        (ProbComp.eval (prfPolyMultiRealGame inLen count family adversary n))
        (ProbComp.eval (prfPolyMultiIdealGame inLen outLen count adversary n)) =
        (dyadicSize (count n) : ℕ) * Game.advantage
          (ProbComp.eval (prfRealGame inLen family reduction n))
          (ProbComp.eval (prfIdealGame inLen outLen reduction n)) :=
      Game.advantage_eq_mul_of_sub_eq <| by
        simpa only [NNReal.coe_natCast, dyadicSize] using
          succProbability_prfPolyMulti_sub_eq hlen adversary bits (lt_dyadicSize _).le
    exact heq.le

end Correctness

/-! ### Constant-count `Fin t`-port interface -/

/-- An adaptive test with a unary parameter, an auxiliary word and `t` word channels. -/
abbrev MultiKeyDistinguisher (t : ℕ) := ℕ → List Bool → FunctionOracleComp (Fin t) Bool

/-- The real multi-key experiment: one `t * n`-bit key, whose `i`-th block keys channel `i`. -/
@[expose] noncomputable def prfMultiRealGame (family : List Bool → List Bool → List Bool) (t : ℕ)
    (adversary : MultiKeyDistinguisher t) (n : ℕ) : ProbComp Bool := do
  let key ← BitString.sampleList (t * n)
  (adversary n []).run fun request =>
    pure (prfOracle family n (keyBlock n request.1 key) request.2)

/-- The ideal multi-key experiment: `t` independent uniform random functions. -/
@[expose] noncomputable def prfMultiIdealGame (t : ℕ) (adversary : MultiKeyDistinguisher t)
    (n : ℕ) : ProbComp Bool := do
  let tables ← ProbComp.uniform (Fin t → BitString n → BitString n)
  (adversary n []).run fun request => pure (randomFunctionOracle n (tables request.1) request.2)

/-- The `j`-th hybrid reduction for a constant-count `Fin t` adversary: encode each channel query
onto the single `Unit` port (capping replies at `n` bits) and run `prfMultiReductionWithIndex`. -/
@[expose] noncomputable def prfMultiReduction (family : List Bool → List Bool → List Bool)
    (t j : ℕ) (adversary : MultiKeyDistinguisher t) : OracleDistinguisher := fun n aux =>
  prfMultiReductionWithIndex family n n n t j
    (ProbOracleComp.simulate (fun request =>
      List.take n <$> ProbOracleComp.query ((), encMultiKeyRequest (request.1.val, request.2)))
      (adversary n aux))

private abbrev encodeFinDistinguisher {t : ℕ} (adversary : MultiKeyDistinguisher t) :
    OracleDistinguisher := fun n aux =>
  ProbOracleComp.simulate (fun request =>
    List.take n <$> ProbOracleComp.query ((), encMultiKeyRequest (request.1.val, request.2)))
    (adversary n aux)

/-- Each constant-count hybrid reduction `prfMultiReduction family t j adversary` preserves the
adversary's external query budget `1:1` for arbitrary auxiliary input `aux`. -/
theorem isQueryBounded_prfMultiReduction
    (family : List Bool → List Bool → List Bool) (t j n q : ℕ)
    (adversary : MultiKeyDistinguisher t) (aux : List Bool)
    (hq : (adversary n aux).IsQueryBounded q) :
    (prfMultiReduction family t j adversary n aux).IsQueryBounded q :=
  isQueryBounded_prfMultiReductionWithIndex family n n n t j <|
    ProbOracleComp.isCostBounded_simulate (fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)) hq

/-- The hybrid reduction is oracle PPT whenever the multi-key adversary is. -/
theorem isOraclePPT_prfMultiReduction
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (t j : ℕ) {adversary : MultiKeyDistinguisher t} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (prfMultiReduction family t j adversary) := by
  have henc : IsOraclePPT encBool (encodeFinDistinguisher adversary) := by
    realize_oracle_ppt [encodeFinDistinguisher, encMultiKeyRequest]
  exact isOraclePPTOn_prfMultiReductionWithIndex hfamily henc
    (by polytime) (by polytime) (by polytime) (.const t) (.const j)

section ConstantCountCorrectness

variable {family : List Bool → List Bool → List Bool} {t : ℕ}

private theorem adaptMultiKeyProgram_encodeFin (n : ℕ) (program : FunctionOracleComp (Fin t) Bool) :
    adaptMultiKeyProgram t n n (ProbOracleComp.simulate (fun request =>
        List.take n <$> ProbOracleComp.query ((), encMultiKeyRequest (request.1.val, request.2)))
      program) =
    (OracleCodec.withOp (Fin t) (OracleCodec.bitString n)).adapt program := by
  simp only [adaptMultiKeyProgram, OracleCodec.adapt, ProbOracleComp.simulate_simulate]
  congr 1 with ⟨i, query⟩ : 1
  rw [OracleCodec.functionOracle_withOp]
  simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
    decodeMultiKeyRequest_encode, i.isLt, true_and, OracleCodec.functionOracle,
        OracleCodec.bitString]
  by_cases hq : query.length = n
  · simp only [hq, ↓reduceDIte, ↓reduceIte, Functor.map_map, Function.Embedding.coeFn_mk]
    congr 1 with r : 1
    exact List.take_of_length_le List.length_ofFn.le
  · simp [hq]

/-- **The word hybrid reduction is the finite one.** For every family and every table `T` on
`n`-bit strings, presented on the word channel as `randomFunctionOracle n T`, the `j`-th word
reduction on `adversary n []` has the law of the finite hybrid reduction `PRF.multiKeyReduction` of
`PRF.atLevel family n` on the adapted adversary, run against `T`. Both PRF games run the word
reduction against such a table: `prfIdealGame` against a uniform one, and `prfRealGame` against
`PRF.atLevel family n key` for a uniform key, whose function oracle is `prfOracle family n key`. -/
theorem interpret_prfMultiReduction_eq_multiKeyReduction
    (j n : ℕ) (adversary : MultiKeyDistinguisher t) (T : BitString n → BitString n) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun request : Unit × List Bool => PMF.pure (randomFunctionOracle n T request.2)))
        (prfMultiReduction family t j adversary n []) =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (T x))
        (PRF.multiKeyReduction (PRF.atLevel family n) j
          ((OracleCodec.withOp (Fin t) (OracleCodec.bitString n)).adapt (adversary n []))) := by
  rw [prfMultiReduction, interpret_prfMultiReductionWithIndex_eq_multiKeyReduction,
    adaptMultiKeyProgram_encodeFin]
  rfl

/-- Hybrid bound, a step toward [BonehShoup2023], Exercise 4.26, not the cited result: for a
length-preserving family, the advantage of a multi-key adversary is at most the sum of the PRF
advantages of the `t` hybrid reductions. The exercise asks for one elementary wrapper `B` with
`PRFadv[A, F'] = n · PRFadv[B, F]`. -/
theorem advantage_prfMultiRealGame_prfMultiIdealGame_le
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : MultiKeyDistinguisher t) (n : ℕ) :
    Game.advantage (ProbComp.eval (prfMultiRealGame family t adversary n))
        (ProbComp.eval (prfMultiIdealGame t adversary n)) ≤
      ∑ j ∈ Finset.range t,
        Game.advantage
          (ProbComp.eval (prfRealGame id family (prfMultiReduction family t j adversary) n))
          (ProbComp.eval (prfIdealGame id id (prfMultiReduction family t j adversary) n)) := by
  have hwidth : ∀ key query, key.length = n → query.length = n → (family key query).length = n :=
    fun key query hk hq => (hlength key query (hq.trans hk.symm)).trans hk
  have hreal : ProbComp.eval (prfMultiRealGame family t adversary n) =
      ProbComp.eval (prfPolyMultiRealGame id (fun _ => t) family
        (encodeFinDistinguisher adversary) n) := by
    simp only [prfMultiRealGame, prfPolyMultiRealGame, id_eq, encodeFinDistinguisher,
      ProbComp.eval_bind, BitString.eval_sampleList, ProbOracleComp.eval_run,
      ProbOracleComp.interpret_simulate, ProbComp.eval_pure]
    refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
    have hk := BitString.length_of_mem_support_uniformList hkey
    congr 2 with ⟨i, query⟩ : 1
    simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query,
      decodeMultiKeyRequest_encode, i.isLt, ↓reduceIte, PMF.monad_map_eq_map, PMF.pure_map,
      prfOracle]
    split_ifs with hq
    · exact congrArg PMF.pure
        (List.take_of_length_le (hwidth _ _ (length_keyBlock hk i.isLt) hq).le).symm
    · simp
  have hideal : ProbComp.eval (prfMultiIdealGame t adversary n) =
      ProbComp.eval (prfPolyMultiIdealGame id id (fun _ => t)
        (encodeFinDistinguisher adversary) n) := by
    simp only [prfMultiIdealGame, prfPolyMultiIdealGame, id_eq, encodeFinDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.eval_run,
      ProbOracleComp.interpret_simulate, ProbComp.eval_pure]
    congr 1 with tables : 1
    congr 2 with ⟨i, query⟩ : 1
    simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query,
      decodeMultiKeyRequest_encode, i.isLt, ↓reduceDIte, PMF.monad_map_eq_map, PMF.pure_map,
      randomFunctionOracle]
    split_ifs with hq
    · exact congrArg PMF.pure (List.take_of_length_le List.length_ofFn.le).symm
    · simp
  rw [hreal, hideal]
  exact advantage_prfPolyMulti_le_sum (inLen := id) (outLen := id) (count := fun _ => t)
    hwidth (encodeFinDistinguisher adversary)

/-- Constant-key-count step toward [BonehShoup2023], Exercise 4.26, not the cited result: for
every constant number `t` of keys, no oracle-PPT adversary distinguishes `t` keyed copies of a
pseudorandom function from `t` independent uniform random functions. For a parameter-dependent
unary polynomial-time key count on the single `Unit` port, see
`PseudorandomFunctionOver.multiKey`. The Luby–Rackoff theorems use this one with `t = 3` and
`t = 4`. -/
theorem PseudorandomFunction.multiKey_constantCount (hfamily : PseudorandomFunction family)
    (t : ℕ) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (prfMultiRealGame family t adversary n))
      (fun adversary n => ProbComp.eval (prfMultiIdealGame t adversary n))
      (IsOraclePPT encBool) := by
  intro adversary hadversary
  refine negligible_of_le (Negligible.sum (Finset.range t) fun j _ =>
    hfamily.secure _ (isOraclePPT_prfMultiReduction hfamily.polyTime t j hadversary)) fun n => ?_
  simpa only [Finset.sum_apply] using
    advantage_prfMultiRealGame_prfMultiIdealGame_le hfamily.length_eq adversary n

end ConstantCountCorrectness

end Cslib.Crypto
