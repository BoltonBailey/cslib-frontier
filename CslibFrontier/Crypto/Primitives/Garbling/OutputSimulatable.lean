/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.FoundationsAsymptotic
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.RealizePPT

/-!
# Output-simulatable garbling and token-checked output decoding

This module formalizes output-simulatable garbling in the sense of Boneh and Shoup
[BonehShoup2023], version 0.6, §23.3.5, Definition 23.4 (p. 1028), together with the
token-checked output-decoding transform `Scheme.withTokenDecoding` after [BonehShoup2023], §23.3.4,
eq. `(23.12)` (p. 1023), and applies both to `PointPermute.scheme`.

A garbling scheme `G` is *output simulatable* (`Scheme.OutputSimulatable G`) when there exists a
uniform polynomial-time deterministic algorithm `reverse` on `(d, y)` such that for every `k > 0`,
every function `f`, every valid input `x`, and every `(F, e, d)` in the support of `G.garble k f`,
`G.evalGarbled F (G.encode e x) = reverse d (G.ev f x)`.

In contrast to unauthenticated bit-level decoding such as `PointPermute.decodeWord`—which only
checks `Y.length % d.length = 0` (and `0 < Y.length` when `d ≠ []`) and recovers output bits from
colour parities, allowing any adversary to flip bits of `Y` and break authenticity with
probability `1` (`PointPermute.autAdvantage_flipForger`, `PointPermute.not_autSecure`) and
failing output simulatability (`PointPermute.not_outputSimulatable`)—token-checked decoding
(`Scheme.withTokenDecoding`) stores tags of the honest per-wire output token pairs `(tok₀, tok₁)`
in `decInfo` and accepts an output word `Y` only when every wire chunk tags uniquely to one of the
two expected wire tokens (`decode_withTokenDecoding_eq_some_iff`). With raw wire tokens
(`spec.tag = fun _ => id`, as in [BonehShoup2023], eq. `(23.12)`), `G.withTokenDecoding spec` is
output-simulatable unconditionally whenever `spec` is sound (`outputSimulatable_withTokenDecoding`).

## Main definitions

* `Cslib.Crypto.Garbling.Scheme.IsOutputReverser`, `Cslib.Crypto.Garbling.Scheme.OutputSimulatable`:
  output-simulatable garbling ([BonehShoup2023], §23.3.5, Definition 23.4, p. 1028).
* `Cslib.Crypto.Garbling.encTokenDecInfo`, `Cslib.Crypto.Garbling.tokenDecode`: encoding and
  verification for token-checked decoding.
* `Cslib.Crypto.Garbling.OutputTokenSpec`, `Cslib.Crypto.Garbling.OutputTokenSpec.Sound`,
  `Cslib.Crypto.Garbling.Scheme.withTokenDecoding`: token-checked output decoding transform.
* `Cslib.Crypto.Garbling.PointPermute.outputTokenSpec`: output token specification for
  `PointPermute.scheme`.
* `Cslib.Crypto.Garbling.PointPermute.flipForger`: strict-PPT bit-flipping `Aut` adversary against
  `PointPermute.scheme`.

## Main results

* `Cslib.Crypto.Garbling.tokenDecode_eq_some_iff`, `Cslib.Crypto.Garbling.tokenDecode_polyTime`:
  exact acceptance characterization and polynomial-time computability of `tokenDecode`.
* `Cslib.Crypto.Garbling.decode_withTokenDecoding_eq_some_iff`,
  `Cslib.Crypto.Garbling.decode_withTokenDecoding_id_eq_some_iff`,
  `Cslib.Crypto.Garbling.decode_withTokenDecoding_forgery_witness`: exact acceptance
  characterization and forgery witness for `Scheme.withTokenDecoding`.
* `Cslib.Crypto.Garbling.Scheme.IsValid.withTokenDecoding`,
  `Cslib.Crypto.Garbling.Scheme.WellTyped.withTokenDecoding`,
  `Cslib.Crypto.Garbling.Scheme.IsEfficient.withTokenDecoding`,
  `Cslib.Crypto.Garbling.obvView_withTokenDecoding`: preservation of validity, well-typedness,
  efficiency, and oblivious views under `Scheme.withTokenDecoding`.
* `Cslib.Crypto.Garbling.outputSimulatable_withTokenDecoding`: raw token-checked decoding
  (`spec.tag = fun _ => id`) yields an output-simulatable garbling scheme.
* `Cslib.Crypto.Garbling.PointPermute.outputTokenSpec_sound`,
  `Cslib.Crypto.Garbling.PointPermute.outputTokenSpec_id_sound`,
  `Cslib.Crypto.Garbling.PointPermute.scheme_wellTyped`,
  `Cslib.Crypto.Garbling.PointPermute.withTokenDecoding_isEfficient`,
  `Cslib.Crypto.Garbling.PointPermute.not_outputSimulatable`,
  `Cslib.Crypto.Garbling.PointPermute.isPPT_flipForger`,
  `Cslib.Crypto.Garbling.PointPermute.autAdvantage_flipForger`,
  `Cslib.Crypto.Garbling.PointPermute.not_autSecure`: `PointPermute.scheme` fails both
  output-simulatability and `AutSecure` (with advantage `1`), while `PointPermute.outputTokenSpec`
  is sound and preserves efficiency (so `outputSimulatable_withTokenDecoding` yields
  output-simulatability and `Scheme.IsValid.withTokenDecoding` /
  `Scheme.WellTyped.withTokenDecoding` preserve validity and well-typedness).

## Implementation notes

`tokenDecode` parses `decInfo` with the strict partial decoder `tokenDecInfoDecoder` and delegates
wire-by-wire tag verification to `tokenDecodeCheck`. Active output-token concatenation normalizes to
a flattened `List.ofFn` via `zip_tokens_flatMap_eq_flatten` so downstream proofs consume flattening
without carrying length-uniformity premises they do not need. In `PointPermute`, the refutations
`not_outputSimulatable` and `autAdvantage_flipForger` share the minimal 1-gate witness
`oneGateCircuit` and its active-label evaluation identity `eval_oneGateCircuit_eq_labelOf`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], §23.3.4, eq. `(23.12)` (p. 1023), and §23.3.5, Definition 23.4
  (p. 1028).
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling

open Turing.MultiTapeTM Probability
open scoped NNReal

variable {Fn : Type}

/-! ## Output-simulatable garbling ([BonehShoup2023], §23.3.5, Definition 23.4) -/

/-- A deterministic algorithm `reverse` is an **output reverser** for a garbling scheme `G`
([BonehShoup2023], version 0.6, §23.3.5, Definition 23.4, p. 1028) when, for every security
parameter `k > 0`, every function `f`, every valid input `x` of length `G.inLen f`, and every
garbled triple `(F, e, d)` in the support of `G.garble k f`, evaluating the garbled function on the
encoded input recovers `reverse d (G.ev f x)`. -/
@[expose] def Scheme.IsOutputReverser (G : Scheme Fn)
    (reverse : List Bool → List Bool → List Bool) : Prop :=
  ∀ k, 0 < k → ∀ f x, x.length = G.inLen f →
    ∀ g ∈ (ProbComp.eval (G.garble k f)).support,
      G.evalGarbled g.fn (G.encode g.encInfo x) = reverse g.decInfo (G.ev f x)

/-- **Output-simulatable garbling** ([BonehShoup2023], version 0.6, §23.3.5, Definition 23.4,
p. 1028): there exists a uniform polynomial-time deterministic algorithm `reverse` on `(d, y)`
(encoded by `encProd encBits encBits`) satisfying `G.IsOutputReverser reverse`.

Deviations from [BonehShoup2023] match `Scheme.IsEfficient`: efficiency is uniform deterministic
polynomial time (`ComputableInPolyTime`), function descriptions are abstract `Fn`, and the
universal quantifier over the security parameter restricts to `0 < k` (matching `Scheme.IsValid`
and `Scheme.WellTyped`). -/
@[expose] def Scheme.OutputSimulatable (G : Scheme Fn) : Prop :=
  ∃ reverse : List Bool → List Bool → List Bool,
    ComputableInPolyTime (fun (d, y) => reverse d y) (encProd encBits encBits) encBits ∧
    G.IsOutputReverser reverse

/-! ## Token-checked output decoding (`withTokenDecoding`) -/

/-- Encoding of `(k, w, pairs)` stored inside `decInfo` by `Scheme.withTokenDecoding`:
`k` in unary (framed), `w` in unary (framed), then the list of `(t₀, t₁)` bit-string pairs
(each `t₀` framed, then `t₁`). -/
abbrev encTokenDecInfo : (ℕ × ℕ × List (List Bool × List Bool)) ↪ List Bool :=
  encProd encUnary (encProd encUnary (encList (encProd encBits encBits)))

/-- Specification of the two valid output-wire tokens `(tok₀, tok₁)` per output wire of a garbling
scheme `G`, together with a deterministic tag/hash function `tag` stored and verified in
`decInfo`. Setting `tag := fun _ => id` gives exact raw wire-token matching (as in
[BonehShoup2023], version 0.6, §23.3.4, eq. `(23.12)`, p. 1023). -/
structure OutputTokenSpec (Fn : Type) (G : Scheme Fn) where
  /-- Length of each output-wire token at security parameter `k` and function `f`. -/
  tokenLen : ℕ → Fn → ℕ
  /-- The ordered list of `(tok₀, tok₁)` pairs (one per output wire) for `(k, f, coins)`. -/
  tokens : ℕ → Fn → List Bool → List (List Bool × List Bool)
  /-- Deterministic tag/hash applied to output tokens in `decInfo` and `decode`. -/
  tag : ℕ → List Bool → List Bool := fun _ => id

/-- Strict partial decoder for `encTokenDecInfo`. -/
private def tokenDecInfoDecoder : PartialDecoder encTokenDecInfo :=
  .pair (.ofDecoder .unary) (.pair (.ofDecoder .unary)
    (.list (.pair (.ofDecoder .bits) (.ofDecoder .bits))))

/-- Core token verification step on decoded `(k, w, taggedPairs)` and garbled output `Y`:
accepts `[]` iff `Y = []` when `taggedPairs = []`, and otherwise requires `0 < w`,
`Y.length = taggedPairs.length * w`, distinct per-wire tags `t₀ ≠ t₁`, and every wire chunk's
tag under `tag k` equal to `t₀` (bit `false`) or `t₁` (bit `true`). -/
private def tokenDecodeCheck (tag : ℕ → List Bool → List Bool) (k w : ℕ)
    (taggedPairs : List (List Bool × List Bool)) (Y : List Bool) : Option (List Bool) :=
  if taggedPairs.isEmpty then
    if Y.isEmpty then some [] else none
  else
    let rows := BitString.listRows taggedPairs.length w Y
    let paired := taggedPairs.zip rows
    if 0 < w ∧ Y.length = taggedPairs.length * w ∧
        paired.all (fun (p, row) => p.1 != p.2 && (tag k row == p.1 || tag k row == p.2)) then
      some (paired.map fun (p, row) => tag k row == p.2)
    else
      none

/-- Decode `Y` against token-checked `decInfo` using `tag`. -/
def tokenDecode (tag : ℕ → List Bool → List Bool) (d Y : List Bool) :
    Option (List Bool) :=
  match tokenDecInfoDecoder.decode d with
  | none => none
  | some (k, w, taggedPairs) => tokenDecodeCheck tag k w taggedPairs Y

/-- `tokenDecode` is computable in polynomial time whenever `tag` is. -/
theorem tokenDecode_polyTime {tag : ℕ → List Bool → List Bool}
    (htag : ComputableInPolyTime (fun (k, tok) => tag k tok) (encProd encUnary encBits) encBits) :
    ComputableInPolyTime (fun (d, Y) => tokenDecode tag d Y) (encProd encBits encBits)
      (encSilentOption encBits) := by
  have _ := tokenDecInfoDecoder.computable
  realize_ppt [tokenDecode, tokenDecodeCheck]

/-- Deterministic output reverser for raw-token decoding (`spec.tag = fun _ => id`): decodes the
wire-token pairs `(tok₀, tok₁)` from `d` and concatenates the `y`-selected tokens. -/
private def tokenReverse (d y : List Bool) : List Bool :=
  match tokenDecInfoDecoder.decode d with
  | none => []
  | some (_, _, pairs) => (pairs.zip y).flatMap fun (p, b) => if b then p.2 else p.1

private theorem tokenReverse_polyTime :
    ComputableInPolyTime (fun (d, y) => tokenReverse d y) (encProd encBits encBits) encBits := by
  have _ := tokenDecInfoDecoder.computable
  realize_ppt [tokenReverse]

/-- Replace a garbling scheme's decoding algorithm with token-checked output decoding: `fn`,
`encInfo`, `encode`, and `evalGarbled` are unchanged, while `decInfo` stores the tagged per-wire
output token pairs and `decode` accepts only words whose wire chunks match those tags. -/
@[expose] def Scheme.withTokenDecoding (G : Scheme Fn)
    (spec : OutputTokenSpec Fn G) : Scheme Fn where
  inLen := G.inLen
  outLen := G.outLen
  size := G.size
  ev := G.ev
  coinLen := G.coinLen
  gb k f coins :=
    let g := G.gb k f coins
    ⟨g.fn, g.encInfo,
      encTokenDecInfo (k, spec.tokenLen k f,
        (spec.tokens k f coins).map fun p => (spec.tag k p.1, spec.tag k p.2))⟩
  encode := G.encode
  evalGarbled := G.evalGarbled
  decode := tokenDecode spec.tag

/-- Replacing `decode` via `withTokenDecoding` leaves the oblivious view `(F, X)` unchanged. -/
theorem obvView_withTokenDecoding (G : Scheme Fn) (spec : OutputTokenSpec Fn G)
    (k : ℕ) (q : Query Fn) :
    (G.withTokenDecoding spec).obvView k q = G.obvView k q := by
  simp [Scheme.obvView, Scheme.garble, Scheme.withTokenDecoding, Scheme.coins]

/-- Structural soundness conditions on an `OutputTokenSpec` (for `0 < k`, matching `Scheme.IsValid`
and `Scheme.WellTyped`) ensuring that `G.withTokenDecoding spec` satisfies `IsValid` and
`WellTyped`. -/
structure OutputTokenSpec.Sound (G : Scheme Fn) (spec : OutputTokenSpec Fn G) : Prop
    where
  /-- Number of output token pairs equals `G.outLen f`. -/
  length_tokens : ∀ k, 0 < k → ∀ f coins,
    coins.length = G.coins k f →
    (spec.tokens k f coins).length = G.outLen f
  /-- Output token width is positive whenever `G.outLen f > 0`. -/
  tokenLen_pos : ∀ k, 0 < k → ∀ f, 0 < G.outLen f → 0 < spec.tokenLen k f
  /-- Every output token pair has both tokens of length `spec.tokenLen k f`. -/
  token_lengths : ∀ k, 0 < k → ∀ f coins,
    coins.length = G.coins k f →
    ∀ p ∈ spec.tokens k f coins, p.1.length = spec.tokenLen k f ∧ p.2.length = spec.tokenLen k f
  /-- Tagged tokens for `false` and `true` are distinct on every output wire. -/
  tag_distinct : ∀ k, 0 < k → ∀ f coins,
    coins.length = G.coins k f →
    ∀ p ∈ spec.tokens k f coins, spec.tag k p.1 ≠ spec.tag k p.2
  /-- Evaluation of an honestly garbled circuit yields the exact active output tokens. -/
  eval_eq_activeTokens : ∀ k, 0 < k → ∀ f coins,
    coins.length = G.coins k f →
    ∀ x, x.length = G.inLen f →
      G.evalGarbled (G.gb k f coins).fn (G.encode (G.gb k f coins).encInfo x) =
        ((spec.tokens k f coins).zip (G.ev f x)).flatMap
          (fun (p, b) => if b then p.2 else p.1)
  /-- Per-wire tag lengths depend only on `k` and the scheme shape. -/
  tag_lengths_eq : ∀ k, 0 < k → ∀ f f' coins coins',
    G.SameShape f f' →
    coins.length = G.coins k f →
    coins'.length = G.coins k f' →
    ((spec.tokens k f coins).map fun p => ((spec.tag k p.1).length, (spec.tag k p.2).length)) =
      ((spec.tokens k f' coins').map fun p => ((spec.tag k p.1).length, (spec.tag k p.2).length))
  /-- `tokenLen` and `tokens` depend only on `(k, coins)` and the scheme shape. -/
  nonDegenerate : ∀ k, 0 < k → ∀ f f' coins,
    G.SameShape f f' →
    coins.length = G.coins k f →
    spec.tokenLen k f = spec.tokenLen k f' ∧ spec.tokens k f coins = spec.tokens k f' coins

private theorem zip_tokens_flatMap_eq_flatten {m : ℕ}
    (toks : List (List Bool × List Bool)) (bits : List Bool)
    (htoks : toks.length = m) (hbits : bits.length = m) :
    (toks.zip bits).flatMap (fun (p, b) => if b then p.2 else p.1) =
      (List.ofFn fun o : Fin m =>
        if bits.getD o false then (toks.getD o ([], [])).2
        else (toks.getD o ([], [])).1).flatten := by
  rw [List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp [htoks, hbits])
  intro i hi1 hi2
  have hi_m : i < m := by simpa using hi2
  have htok : i < toks.length := Nat.lt_of_lt_of_eq hi_m htoks.symm
  have hbit : i < bits.length := Nat.lt_of_lt_of_eq hi_m hbits.symm
  simp [List.getD_eq_getElem?_getD, htok, hbit]

private theorem tokenDecodeCheck_eq_some_iff (tag : ℕ → List Bool → List Bool)
    (k w : ℕ) (taggedPairs : List (List Bool × List Bool)) (Y y : List Bool) :
    tokenDecodeCheck tag k w taggedPairs Y = some y ↔
      y.length = taggedPairs.length ∧
        (taggedPairs = [] → Y = []) ∧
        (taggedPairs ≠ [] → 0 < w ∧ Y.length = taggedPairs.length * w ∧
          ∀ o : Fin taggedPairs.length,
            taggedPairs[o.val].1 ≠ taggedPairs[o.val].2 ∧
              tag k (BitString.listRow w o Y) =
                if y.getD o false then taggedPairs[o.val].2 else taggedPairs[o.val].1) := by
  -- Empty output-wire boundary: only `Y = []` decodes to `some []`.
  by_cases hnil : taggedPairs = []
  · subst hnil
    unfold tokenDecodeCheck
    cases Y <;> cases y <;> simp
  -- Nonempty output-wire case: zip `taggedPairs` with width-`w` chunks of `Y`.
  have hempty : taggedPairs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hnil
  let rows := BitString.listRows taggedPairs.length w Y
  let paired := taggedPairs.zip rows
  have hplen : paired.length = taggedPairs.length := by simp [paired, rows]
  have hpget : ∀ (i : ℕ) (hi : i < paired.length),
      paired[i]'hi = (taggedPairs[i]'(Nat.lt_of_lt_of_eq hi hplen), BitString.listRow w i Y) := by
    intro i hi
    simp [paired, rows, BitString.listRows]
  simp only [tokenDecodeCheck, hempty, Bool.false_eq_true, ↓reduceIte]
  change (if 0 < w ∧ Y.length = taggedPairs.length * w ∧
      paired.all (fun (p, row) => p.1 != p.2 && (tag k row == p.1 || tag k row == p.2)) then
        some (paired.map fun (p, row) => tag k row == p.2) else none) = some y ↔ _
  constructor
  · -- Soundness of accepted decoding: extract wire-wise tag matches from `paired.all`.
    simp only [Option.ite_none_right_eq_some, Option.some.injEq]
    rintro ⟨⟨hw, hYlen, hall⟩, rfl⟩
    refine ⟨by simp [hplen], fun h => absurd h hnil, fun _ => ⟨hw, hYlen, fun o => ?_⟩⟩
    have ho : o.val < paired.length := Nat.lt_of_lt_of_eq o.isLt hplen.symm
    have hmem := List.all_eq_true.mp hall _ (List.getElem_mem ho)
    rw [hpget o.val ho] at hmem
    obtain ⟨hne, hmatch⟩ : taggedPairs[o.val].1 ≠ taggedPairs[o.val].2 ∧
        (tag k (BitString.listRow w o Y) = taggedPairs[o.val].1 ∨
          tag k (BitString.listRow w o Y) = taggedPairs[o.val].2) := by
      simpa [bne_iff_ne] using hmem
    have hyo : ((paired.map fun (p, row) => tag k row == p.2).getD o false) =
        (tag k (BitString.listRow w o Y) == taggedPairs[o.val].2) := by
      simp [paired, rows, BitString.listRows, List.getD_eq_getElem?_getD]
    refine ⟨hne, ?_⟩
    rw [hyo]
    rcases hmatch with h0 | h1
    · simp [h0, hne]
    · simp [h1]
  · -- Completeness: wire-wise distinct tags force `paired.all = true` and recover `y`.
    rintro ⟨hylen, _, hpos⟩
    obtain ⟨hw, hYlen, hrow⟩ := hpos hnil
    have hall : paired.all
        (fun (p, row) => p.1 != p.2 && (tag k row == p.1 || tag k row == p.2)) = true := by
      rw [List.all_eq_true]
      rintro ⟨p, row⟩ hmem
      obtain ⟨i, hi, hp⟩ := List.mem_iff_getElem.mp hmem
      rw [← hp, hpget i hi]
      obtain ⟨hne, hmatch⟩ := hrow ⟨i, Nat.lt_of_lt_of_eq hi hplen⟩
      cases hyi : y.getD i false <;>
        simp only [hyi, Bool.false_eq_true, ↓reduceIte] at hmatch <;>
        simp [hmatch, hne, bne_iff_ne]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, hYlen, hall⟩), Option.some.injEq]
    apply List.ext_getElem (by simp [hplen, hylen])
    intro i hi1 hi2
    obtain ⟨hne, hmatch⟩ := hrow ⟨i, Nat.lt_of_lt_of_eq hi2 hylen⟩
    simp only [List.getElem_map, hpget i (Nat.lt_of_lt_of_eq hi1 (by simp))]
    have hyget : y[i]'hi2 = y.getD i false := by simp [List.getD_eq_getElem?_getD, hi2]
    rw [hyget]
    cases hyi : y.getD i false <;>
      simp only [hyi, Bool.false_eq_true, ↓reduceIte] at hmatch <;>
      simp [hmatch, hne, beq_eq_false_iff_ne]

/-- Exact characterization of `tokenDecode`: it returns `some y` iff `d` is a well-formed encoding
`encTokenDecInfo (k, w, taggedPairs)`, `y` has length `taggedPairs.length`, `Y = []` when
`taggedPairs = []`, and otherwise `0 < w`, `Y.length = taggedPairs.length * w`, and on every wire
`o` the two stored tags are distinct and `tag k (listRow w o Y)` equals the `y[o]`-tag. -/
theorem tokenDecode_eq_some_iff (tag : ℕ → List Bool → List Bool) (d Y y : List Bool) :
    tokenDecode tag d Y = some y ↔
      ∃ k w taggedPairs, encTokenDecInfo (k, w, taggedPairs) = d ∧
        y.length = taggedPairs.length ∧
        (taggedPairs = [] → Y = []) ∧
        (taggedPairs ≠ [] → 0 < w ∧ Y.length = taggedPairs.length * w ∧
          ∀ o : Fin taggedPairs.length,
            taggedPairs[o.val].1 ≠ taggedPairs[o.val].2 ∧
              tag k (BitString.listRow w o Y) =
                if y.getD o false then taggedPairs[o.val].2 else taggedPairs[o.val].1) := by
  unfold tokenDecode
  cases hdec : tokenDecInfoDecoder.decode d with
  | none =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro k w tp h
    exact absurd ((tokenDecInfoDecoder.decode_eq_some_iff d (k, w, tp)).mpr h) (by simp [hdec])
  | some v =>
    rcases v with ⟨k, w, tp⟩
    have hd := (tokenDecInfoDecoder.decode_eq_some_iff d (k, w, tp)).mp hdec
    rw [tokenDecodeCheck_eq_some_iff]
    constructor
    · exact fun h => ⟨k, w, tp, hd, h⟩
    · rintro ⟨k', w', tp', hd', h⟩
      have heq : (k', w', tp') = (k, w, tp) := encTokenDecInfo.injective (hd'.trans hd.symm)
      cases heq
      exact h

section WithTokenDecoding

variable {G : Scheme Fn} {spec : OutputTokenSpec Fn G}

/-- Exact acceptance characterization of `withTokenDecoding` for a sound token specification:
`decode` returns `some y` iff `y` has length `m = G.outLen f`, `Y` has length `m * w`, and on every
wire `o < m` the tag of chunk `o` equals the tag of the `y[o]`-token. -/
theorem decode_withTokenDecoding_eq_some_iff (hs : spec.Sound) {k : ℕ} (hk : 0 < k) {f : Fn}
    {coins : List Bool} (hc : coins.length = G.coins k f) (Y y : List Bool) :
    (G.withTokenDecoding spec).decode ((G.withTokenDecoding spec).gb k f coins).decInfo Y =
        some y ↔
      y.length = G.outLen f ∧
        (G.outLen f = 0 → Y = []) ∧
        (0 < G.outLen f → Y.length = G.outLen f * spec.tokenLen k f ∧
          ∀ o : Fin (G.outLen f),
            spec.tag k (BitString.listRow (spec.tokenLen k f) o Y) =
              spec.tag k
                (if y.getD o false then ((spec.tokens k f coins).getD o ([], [])).2
                 else ((spec.tokens k f coins).getD o ([], [])).1)) := by
  let tagged := (spec.tokens k f coins).map fun p => (spec.tag k p.1, spec.tag k p.2)
  have hlen_tok : (spec.tokens k f coins).length = G.outLen f := hs.length_tokens k hk f coins hc
  have hlen : tagged.length = G.outLen f := by simp [tagged, hlen_tok]
  have hget : ∀ (o : ℕ) (ho : o < (spec.tokens k f coins).length),
      (spec.tokens k f coins).getD o ([], []) = (spec.tokens k f coins)[o]'ho := fun o ho => by
    simp [List.getD_eq_getElem?_getD, ho]
  change tokenDecode spec.tag (encTokenDecInfo (k, spec.tokenLen k f, tagged)) Y = some y ↔ _
  rw [tokenDecode, PartialDecoder.decode_enc, tokenDecodeCheck_eq_some_iff]
  constructor
  · -- Forward direction: translate tagged-pair wire constraints to raw token pairs.
    rintro ⟨hylen, h0, hpos⟩
    refine ⟨hylen.trans hlen,
      fun hm => h0 (List.eq_nil_iff_length_eq_zero.mpr (hlen.trans hm)), fun hmpos => ?_⟩
    have hne : tagged ≠ [] := List.ne_nil_of_length_pos (hlen.symm ▸ hmpos)
    obtain ⟨_, hYlen, hrow⟩ := hpos hne
    refine ⟨by simpa [hlen] using hYlen, fun o => ?_⟩
    have ho_tok : o.val < (spec.tokens k f coins).length := Nat.lt_of_lt_of_eq o.isLt hlen_tok.symm
    have hmatch := (hrow ⟨o.val, Nat.lt_of_lt_of_eq o.isLt hlen.symm⟩).2
    simp only [tagged, List.getElem_map] at hmatch
    rw [hget o.val ho_tok]
    cases hyo : y.getD o.val false <;>
      simp only [hyo, Bool.false_eq_true, ↓reduceIte] at hmatch ⊢ <;> exact hmatch
  · -- Backward direction: supply positivity and distinct tags from `spec.Sound`.
    rintro ⟨hylen, h0, hpos⟩
    refine ⟨hylen.trans hlen.symm, fun hnil => h0 (hlen.symm.trans (by simp [hnil])), fun hne => ?_⟩
    have hmpos : 0 < G.outLen f := hlen ▸ List.length_pos_of_ne_nil hne
    obtain ⟨hYlen, hrow⟩ := hpos hmpos
    refine ⟨hs.tokenLen_pos k hk f hmpos, by simpa [hlen] using hYlen, fun o => ?_⟩
    have ho_tok : o.val < (spec.tokens k f coins).length :=
      Nat.lt_of_lt_of_eq o.isLt (hlen.trans hlen_tok.symm)
    have hmatch := hrow ⟨o.val, Nat.lt_of_lt_of_eq o.isLt hlen⟩
    rw [hget o.val ho_tok] at hmatch
    simp only [tagged, List.getElem_map]
    refine ⟨hs.tag_distinct k hk f coins hc _ (List.getElem_mem ho_tok), ?_⟩
    cases hyo : y.getD o.val false <;>
      simp only [hyo, Bool.false_eq_true, ↓reduceIte] at hmatch ⊢ <;> exact hmatch

/-- Concatenating the `y`-selected output wire tokens decodes to `some y` under
`withTokenDecoding` whenever `y.length = G.outLen f`. -/
private theorem decode_withTokenDecoding_activeTokens (hs : spec.Sound) {k : ℕ} (hk : 0 < k)
    {f : Fn} {coins y : List Bool} (hc : coins.length = G.coins k f)
    (hylen : y.length = G.outLen f) :
    (G.withTokenDecoding spec).decode ((G.withTokenDecoding spec).gb k f coins).decInfo
      (((spec.tokens k f coins).zip y).flatMap fun (p, b) => if b then p.2 else p.1) =
      some y := by
  rw [decode_withTokenDecoding_eq_some_iff hs hk hc]
  refine ⟨hylen, ?_, ?_⟩
  · intro hm
    have hnil : spec.tokens k f coins = [] :=
      List.eq_nil_iff_length_eq_zero.mpr ((hs.length_tokens k hk f coins hc).trans hm)
    simp [hnil]
  · intro _
    have htoks := hs.length_tokens k hk f coins hc
    have hrow_len : ∀ o : Fin (G.outLen f),
        (if y.getD o false then ((spec.tokens k f coins).getD o ([], [])).2
         else ((spec.tokens k f coins).getD o ([], [])).1).length = spec.tokenLen k f := by
      intro o
      have ho : (o : ℕ) < (spec.tokens k f coins).length := Nat.lt_of_lt_of_eq o.isLt htoks.symm
      have hmem : (spec.tokens k f coins).getD o ([], []) ∈ spec.tokens k f coins := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]
        exact List.getElem_mem ho
      have hp := hs.token_lengths k hk f coins hc _ hmem
      cases y.getD o false
      · exact hp.1
      · exact hp.2
    rw [zip_tokens_flatMap_eq_flatten _ y htoks hylen]
    refine ⟨?_, fun o => congrArg (spec.tag k) (BitString.listRow_flatten_ofFn _ hrow_len o)⟩
    rw [List.length_flatten, List.map_ofFn]
    simp only [Function.comp_def, hrow_len, List.ofFn_const, List.sum_replicate, smul_eq_mul]

/-- Exact raw-token acceptance characterization when `spec.tag := fun _ => id`: `decode` returns
`some y` iff `y.length = G.outLen f` and `Y` is the exact concatenation of the `y`-indexed wire
tokens. -/
theorem decode_withTokenDecoding_id_eq_some_iff (htag : spec.tag = fun _ => id) (hs : spec.Sound)
    {k : ℕ} (hk : 0 < k) {f : Fn} {coins : List Bool} (hc : coins.length = G.coins k f)
    (Y y : List Bool) :
    (G.withTokenDecoding spec).decode ((G.withTokenDecoding spec).gb k f coins).decInfo Y =
        some y ↔
      y.length = G.outLen f ∧
        Y = ((spec.tokens k f coins).zip y).flatMap (fun (p, b) => if b then p.2 else p.1) := by
  constructor
  · intro h
    rw [decode_withTokenDecoding_eq_some_iff hs hk hc Y y] at h
    simp only [htag, id_eq] at h
    obtain ⟨hylen, h0, hpos⟩ := h
    refine ⟨hylen, ?_⟩
    by_cases hm : G.outLen f = 0
    · rw [h0 hm]
      have hnil : spec.tokens k f coins = [] :=
        List.eq_nil_iff_length_eq_zero.mpr ((hs.length_tokens k hk f coins hc).trans hm)
      simp [hnil]
    · obtain ⟨hYlen, hrow⟩ := hpos (Nat.pos_of_ne_zero hm)
      rw [zip_tokens_flatMap_eq_flatten _ y (hs.length_tokens k hk f coins hc) hylen,
        ← BitString.flatten_listRows_of_length hYlen]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      have hi_m : i < G.outLen f := by simpa using hi2
      simpa [BitString.listRows] using hrow ⟨i, hi_m⟩
  · rintro ⟨hylen, rfl⟩
    exact decode_withTokenDecoding_activeTokens hs hk hc hylen

/-- A valid, well-typed scheme equipped with a sound `OutputTokenSpec` remains valid under
`withTokenDecoding`. -/
theorem Scheme.IsValid.withTokenDecoding (hv : G.IsValid) (hwt : G.WellTyped) (hs : spec.Sound) :
    (G.withTokenDecoding spec).IsValid where
  length k hk f f' hshape g hg g' hg' := by
    obtain ⟨coins, hc, rfl⟩ := (G.withTokenDecoding spec).mem_support_eval_garble_iff.mp hg
    obtain ⟨coins', hc', rfl⟩ := (G.withTokenDecoding spec).mem_support_eval_garble_iff.mp hg'
    obtain ⟨hfn, henc, -⟩ := hv.length k hk f f' hshape (G.gb k f coins)
      (G.mem_support_eval_garble_iff.mpr ⟨coins, hc, rfl⟩)
      (G.gb k f' coins')
      (G.mem_support_eval_garble_iff.mpr ⟨coins', hc', rfl⟩)
    have hw : spec.tokenLen k f = spec.tokenLen k f' :=
      (hs.nonDegenerate k hk f f' coins hshape hc).1
    have htl := hs.tag_lengths_eq k hk f f' coins coins' hshape hc hc'
    refine ⟨hfn, henc, ?_⟩
    dsimp only [Scheme.withTokenDecoding, encTokenDecInfo]
    rw [length_encProd, length_encProd, Turing.MultiTapeTM.length_encList,
      length_encProd, length_encProd, Turing.MultiTapeTM.length_encList, hw]
    have hsum := congrArg (fun ls => (ls.map fun p : ℕ × ℕ => 2 * (2 * p.1 + 1 + p.2) + 1).sum) htl
    congr 2
    simpa only [length_encProd, encBits_apply, List.map_map, Function.comp_def] using hsum
  nonDegenerate k hk f f' hshape coins hc := by
    have hnd := hv.nonDegenerate k hk f f' hshape coins hc
    obtain ⟨hw, htoks⟩ := hs.nonDegenerate k hk f f' coins hshape hc
    refine ⟨hnd.1, ?_⟩
    simp only [Scheme.withTokenDecoding, hw, htoks]
  correct k hk f x hx g hg := by
    obtain ⟨coins, hc, rfl⟩ := (G.withTokenDecoding spec).mem_support_eval_garble_iff.mp hg
    change (G.withTokenDecoding spec).decode
      ((G.withTokenDecoding spec).gb k f coins).decInfo
      (G.evalGarbled (G.gb k f coins).fn (G.encode (G.gb k f coins).encInfo x)) = some (G.ev f x)
    rw [hs.eval_eq_activeTokens k hk f coins hc x hx]
    exact decode_withTokenDecoding_activeTokens hs hk hc (hwt.1 f x hx)

/-- Replacing `decode` via `withTokenDecoding` preserves `WellTyped` when `spec` is sound. -/
theorem Scheme.WellTyped.withTokenDecoding (hwt : G.WellTyped) (hs : spec.Sound) :
    (G.withTokenDecoding spec).WellTyped :=
  ⟨hwt.1, fun k hk f g hg Y y hy => by
    obtain ⟨coins, hc, rfl⟩ := (G.withTokenDecoding spec).mem_support_eval_garble_iff.mp hg
    exact ((decode_withTokenDecoding_eq_some_iff hs hk hc Y y).mp hy).1⟩

/-- Replacing `decode` via `withTokenDecoding` preserves `Scheme.IsEfficient` whenever
`spec.tokenLen`, `spec.tokens`, and `spec.tag` are computable in polynomial time. -/
theorem Scheme.IsEfficient.withTokenDecoding {encFn : Fn ↪ List Bool}
    (heff : G.IsEfficient encFn)
    (htlen : ComputableInPolyTime (fun (k, f) => spec.tokenLen k f) (encProd encUnary encFn)
      encUnary)
    (htoks : ComputableInPolyTime (fun (k, f, coins) => spec.tokens k f coins)
      (encProd encUnary (encProd encFn encBits)) (encList (encProd encBits encBits)))
    (htag : ComputableInPolyTime (fun (k, tok) => spec.tag k tok) (encProd encUnary encBits)
      encBits) :
    (G.withTokenDecoding spec).IsEfficient encFn where
  inLen := heff.inLen
  outLen := heff.outLen
  coins := heff.coins
  gb := by
    have _ := heff.gb
    realize_ppt [Scheme.withTokenDecoding]
  encode := heff.encode
  evalGarbled := heff.evalGarbled
  decode := tokenDecode_polyTime htag
  ev := heff.ev

/-- Any successful decoding forgery `Y' ≠ Ev(F, X)` against `G.withTokenDecoding spec` must
produce a wire chunk `Y'_o` differing from the honest wire token `(Ev(F, X))_o` whose tag under
`spec.tag k` equals `spec.tag k tok₀_o` or `spec.tag k tok₁_o`. In particular, for exact token
matching (`spec.tag = fun _ => id`), `Y'_o` must equal the inactive wire token. -/
theorem decode_withTokenDecoding_forgery_witness (hwt : G.WellTyped) (hs : spec.Sound)
    {k : ℕ} (hk : 0 < k) {f : Fn} {coins x Y' y' : List Bool}
    (hc : coins.length = G.coins k f)
    (hx : x.length = G.inLen f)
    (hne : Y' ≠ G.evalGarbled (G.gb k f coins).fn (G.encode (G.gb k f coins).encInfo x))
    (hdec : (G.withTokenDecoding spec).decode
      ((G.withTokenDecoding spec).gb k f coins).decInfo Y' = some y') :
    ∃ o : Fin (G.outLen f),
      BitString.listRow (spec.tokenLen k f) o Y' ≠
        (if (G.ev f x).getD o false then ((spec.tokens k f coins).getD o ([], [])).2
         else ((spec.tokens k f coins).getD o ([], [])).1) ∧
      (spec.tag k (BitString.listRow (spec.tokenLen k f) o Y') =
          spec.tag k ((spec.tokens k f coins).getD o ([], [])).1 ∨
        spec.tag k (BitString.listRow (spec.tokenLen k f) o Y') =
          spec.tag k ((spec.tokens k f coins).getD o ([], [])).2) := by
  obtain ⟨_, h0, hpos⟩ := (decode_withTokenDecoding_eq_some_iff hs hk hc Y' y').mp hdec
  -- Zero-output schemes have a unique accepted word `[]`, ruling out any forgery.
  by_cases hm : G.outLen f = 0
  · exfalso
    have hev := hs.eval_eq_activeTokens k hk f coins hc x hx
    have hnil : spec.tokens k f coins = [] :=
      List.eq_nil_iff_length_eq_zero.mpr ((hs.length_tokens k hk f coins hc).trans hm)
    rw [h0 hm, hev, hnil, List.zip_nil_left, List.flatMap_nil] at hne
    exact hne rfl
  -- Positive-output case: locate a wire chunk where `Y'` disagrees with the honest active token.
  obtain ⟨hY'len, hrow⟩ := hpos (Nat.pos_of_ne_zero hm)
  have hY_eq := (hs.eval_eq_activeTokens k hk f coins hc x hx).trans
    (zip_tokens_flatMap_eq_flatten _ (G.ev f x) (hs.length_tokens k hk f coins hc) (hwt.1 f x hx))
  have hdiff : ∃ o : Fin (G.outLen f),
      BitString.listRow (spec.tokenLen k f) o Y' ≠
        (if (G.ev f x).getD o false then ((spec.tokens k f coins).getD o ([], [])).2
         else ((spec.tokens k f coins).getD o ([], [])).1) := by
    by_contra hall
    push Not at hall
    apply hne
    rw [hY_eq, ← BitString.flatten_listRows_of_length hY'len]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    have hi_m : i < G.outLen f := by simpa using hi2
    simpa [BitString.listRows] using hall ⟨i, hi_m⟩
  obtain ⟨o, ho⟩ := hdiff
  refine ⟨o, ho, ?_⟩
  have hro := hrow o
  cases hyo : y'.getD o false <;> simp only [hyo, Bool.false_eq_true, ↓reduceIte] at hro
  · exact Or.inl hro
  · exact Or.inr hro

/-- Raw token-checked decoding (`spec.tag = fun _ => id`, as in [BonehShoup2023], version 0.6,
§23.3.4, eq. `(23.12)`, p. 1023) makes `G.withTokenDecoding spec` output-simulatable
([BonehShoup2023], §23.3.5, Definition 23.4, p. 1028) for every sound `spec`. -/
theorem outputSimulatable_withTokenDecoding (htag : spec.tag = fun _ => id) (hs : spec.Sound) :
    (G.withTokenDecoding spec).OutputSimulatable := by
  refine ⟨tokenReverse, tokenReverse_polyTime, fun k hk f x hx g hg => ?_⟩
  obtain ⟨coins, hc, rfl⟩ := (G.withTokenDecoding spec).mem_support_eval_garble_iff.mp hg
  have hmap : ((spec.tokens k f coins).map fun p => (spec.tag k p.1, spec.tag k p.2)) =
      spec.tokens k f coins := by
    simp [htag]
  change G.evalGarbled (G.gb k f coins).fn (G.encode (G.gb k f coins).encInfo x) =
    tokenReverse (encTokenDecInfo (k, spec.tokenLen k f,
      (spec.tokens k f coins).map fun p => (spec.tag k p.1, spec.tag k p.2))) (G.ev f x)
  rw [hs.eval_eq_activeTokens k hk f coins hc x hx, hmap, tokenReverse,
    PartialDecoder.decode_enc tokenDecInfoDecoder]

end WithTokenDecoding

/-! ## Point-and-permute token decoding vs `PointPermute.decodeWord` -/

namespace PointPermute

/-- Output token specification for `PointPermute.scheme family`: each output wire `o` has tokens
`(labelOf ... perm, labelOf ... (!perm))` of width `k + 2`. -/
@[expose] def outputTokenSpec (family : List Bool → List Bool → List Bool)
    (tag : ℕ → List Bool → List Bool := fun _ => id) :
    OutputTokenSpec ValidCircuit (PointPermute.scheme family) where
  tokenLen k _ := k + 2
  tokens k f coins := List.ofFn fun o : Fin f.val.m =>
    let v := f.val.n + f.val.q - f.val.m + o
    let p := permOf coins v
    (labelOf k (f.val.n + f.val.q) coins v p, labelOf k (f.val.n + f.val.q) coins v (!p))
  tag := tag

private theorem labelOf_perm_ne_not (k wires : ℕ) (coins : List Bool) (v : ℕ) (p : Bool) :
    labelOf k wires coins v p ≠ labelOf k wires coins v (!p) := by
  intro heq
  have h := congrArg List.getLast? heq
  cases p <;> simp [labelOf] at h

open ConventionalCircuit Circuits in
private theorem eval_eq_activeTokens_pointPermute (family : List Bool → List Bool → List Bool)
    (tag : ℕ → List Bool → List Bool) (k : ℕ) (f : ValidCircuit) (coins x : List Bool)
    (hx : x.length = (scheme family).inLen f) :
    (scheme family).evalGarbled ((scheme family).gb k f coins).fn
        ((scheme family).encode ((scheme family).gb k f coins).encInfo x) =
      (((outputTokenSpec family tag).tokens k f coins).zip ((scheme family).ev f x)).flatMap
        (fun (p, b) => if b then p.2 else p.1) := by
  -- Reduce `evalWord` on the garbled circuit to `activeLabel` evaluated on output wires.
  rw [gb_eq_encodeGarbled]
  simp only [scheme, encodeGarbled, garbleWith]
  rw [projectiveEncode_labelBits (n := f.val.n) _ hx,
    evalWord_encodeFn family k f _
      (fun i => inputEncoding (keyFn k coins) (permFn coins) i (BitString.ofList f.val.n x i)) _
      (evalStep_activeLabel (toCircuit f) fullInterpretation
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k) (keyFn k coins) (permFn coins)
        (BitString.ofList f.val.n x))]
  -- Relate the circuit evaluation vector to `f.val.evalCirc x` and flatten the token list.
  have heval_circ : ∀ o : Fin f.val.m,
      (toCircuit f).eval fullInterpretation (BitString.ofList f.val.n x) o =
        (f.val.evalCirc x).getD o false := by
    intro o
    have h := congrArg (fun l => l.getD o.val false)
      (eval_toCircuit f (BitString.ofList f.val.n x))
    rw [BitString.ofFn_ofList (n := f.val.n) hx] at h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, o.isLt] using h
  have hlen_ev : (f.val.evalCirc x).length = f.val.m :=
    ConventionalCircuit.length_evalCirc f.val x f.property.m_le_q
  rw [zip_tokens_flatMap_eq_flatten _ (f.val.evalCirc x) (by simp [outputTokenSpec]) hlen_ev]
  -- Match each output wire's active label with the corresponding `outputTokenSpec` token.
  congr 1
  apply List.ext_getElem (by simp)
  intro o ho1 _
  have ho' : o < f.val.m := Nat.lt_of_lt_of_eq ho1 List.length_ofFn
  simp only [List.getElem_ofFn, activeLabel, Circuit.eval] at *
  have hbit : (toCircuit f).program.trace fullInterpretation (BitString.ofList f.val.n x)
      ((toCircuit f).outputs ⟨o, ho'⟩) = (f.val.evalCirc x).getD o false :=
    heval_circ ⟨o, ho'⟩
  have hout := toNat_outputs_toCircuit f ⟨o, ho'⟩
  have hlabel := labelBits_keyFn k coins ((toCircuit f).outputs ⟨o, ho'⟩)
    ((toCircuit f).program.trace fullInterpretation (BitString.ofList f.val.n x)
      ((toCircuit f).outputs ⟨o, ho'⟩) + permFn coins ((toCircuit f).outputs ⟨o, ho'⟩))
  have hq : f.val.n + (toCircuit f).size = f.val.n + f.val.q :=
    congrArg (f.val.n + ·) (size_toCircuit f)
  simp only [outputTokenSpec]
  rw [hlabel, hq, permFn, hout, hbit, Bool.add_eq_xor]
  cases (f.val.evalCirc x).getD o false <;> simp [ho']

/-- Soundness of `PointPermute.outputTokenSpec family tag` whenever `tag k` separates distinct
`(k + 2)`-bit tokens and has output length depending only on `k` (in particular for raw exact token
matching `tag := fun _ => id`). -/
theorem outputTokenSpec_sound (family : List Bool → List Bool → List Bool)
    (tag : ℕ → List Bool → List Bool)
    (htag_inj : ∀ (k : ℕ) (u v : List Bool), u.length = k + 2 → v.length = k + 2 →
      tag k u = tag k v → u = v)
    (htag_len : ∀ (k : ℕ) (u : List Bool), u.length = k + 2 →
      (tag k u).length = (tag k (List.replicate (k + 2) false)).length) :
    (outputTokenSpec family tag).Sound where
  length_tokens k _ f _ _ := by simp [outputTokenSpec, scheme]
  tokenLen_pos k _ _ _ := by simp [outputTokenSpec]
  token_lengths k _ f coins _ p hp := by
    simp only [outputTokenSpec, List.mem_ofFn] at hp
    obtain ⟨o, rfl⟩ := hp
    simp [outputTokenSpec]
  tag_distinct k _ f coins _ p hp := by
    simp only [outputTokenSpec, List.mem_ofFn] at hp
    obtain ⟨o, rfl⟩ := hp
    intro hcol
    have hlen1 := length_labelOf k (f.val.n + f.val.q) coins
      (f.val.n + f.val.q - f.val.m + o) (permOf coins (f.val.n + f.val.q - f.val.m + o))
    have hlen2 := length_labelOf k (f.val.n + f.val.q) coins
      (f.val.n + f.val.q - f.val.m + o) (!(permOf coins (f.val.n + f.val.q - f.val.m + o)))
    exact labelOf_perm_ne_not k (f.val.n + f.val.q) coins _ _ (htag_inj k _ _ hlen1 hlen2 hcol)
  eval_eq_activeTokens k _ f coins _ x hx :=
    eval_eq_activeTokens_pointPermute family tag k f coins x hx
  tag_lengths_eq k _ f f' coins coins' hshape _ _ := by
    obtain ⟨_, hm, _⟩ := hshape
    simp only [scheme] at hm
    apply List.ext_getElem
    · simp [outputTokenSpec, hm]
    · intro i hi1 hi2
      simp only [List.getElem_map, outputTokenSpec, List.getElem_ofFn,
        htag_len k _ (length_labelOf _ _ _ _ _)]
  nonDegenerate k _ f f' coins hshape _ := by
    obtain ⟨hn, hm, hq⟩ := hshape
    simp only [scheme] at hn hm hq
    refine ⟨rfl, ?_⟩
    apply List.ext_getElem
    · simp [outputTokenSpec, hm]
    · intro i hi1 hi2
      simp [outputTokenSpec, hn, hq, hm]

/-- `PointPermute.outputTokenSpec family` with raw exact token matching (`tag := fun _ => id`) is
sound. -/
theorem outputTokenSpec_id_sound (family : List Bool → List Bool → List Bool) :
    (outputTokenSpec family).Sound :=
  outputTokenSpec_sound family (fun _ => id) (fun _ _ _ _ _ h => h) (fun _ _ h => by simp [h])

/-- `PointPermute.scheme family` is well typed. -/
theorem scheme_wellTyped (family : List Bool → List Bool → List Bool) :
    (scheme family).WellTyped :=
  ⟨fun f x _ => by simp [scheme, ConventionalCircuit.length_evalCirc f.val x f.property.m_le_q],
   fun k _ f g hg Y y hy => by
     obtain ⟨coins, _, rfl⟩ := (scheme family).mem_support_eval_garble_iff.mp hg
     simp only [scheme, decodeWord] at hy
     split_ifs at hy with hd
     · cases hy
       simp [decInfoWord, scheme]
     · cases hy⟩

/-- Private input record `(secParam, numInputs, numOutputs, gates, coins)` for
`outputTokenSpec_tokens_polyTime`, eliminating `.2.1.2.1`/`.2.1.2.2` projection chains. -/
private structure TokenSpecData where
  /-- Security parameter (unary-encoded). -/
  secParam : ℕ
  /-- Number of circuit input wires (unary-encoded). -/
  numInputs : ℕ
  /-- Number of circuit output wires (unary-encoded). -/
  numOutputs : ℕ
  /-- Gate list `(left, right, table)` of the circuit. -/
  gates : List (ℕ × ℕ × List Bool)
  /-- Garbling randomness coins. -/
  coins : List Bool

/-- Private right-nested encoding of `TokenSpecData` (`secParam`, `numInputs`, `numOutputs`
unary; `gates`, `coins`). -/
private enc_structure encTokenSpecData : TokenSpecData where
  secParam : encUnary,
  numInputs : encUnary,
  numOutputs : encUnary,
  gates : (encList (encProd encNat (encProd encNat encBits))),
  coins : encBits

attribute [local fun_prop] permOf_polyTime labelOf_polyTime in
private theorem outputTokenSpec_tokens_polyTime (family : List Bool → List Bool → List Bool) :
    ComputableInPolyTime
      (fun (k, f, coins) => (outputTokenSpec family).tokens k f coins)
      (encProd encUnary (encProd encValidCircuit encBits)) (encList (encProd encBits encBits)) := by
  have heq : (fun (k, f, coins) => (outputTokenSpec family).tokens k f coins) =
      fun p : ℕ × ValidCircuit × List Bool =>
        (List.range p.2.1.val.m).map fun o =>
          let v := p.2.1.val.n + p.2.1.val.gateList.length - p.2.1.val.m + o
          let pm := permOf p.2.2 v
          (labelOf p.1 (p.2.1.val.n + p.2.1.val.gateList.length) p.2.2 v pm,
           labelOf p.1 (p.2.1.val.n + p.2.1.val.gateList.length) p.2.2 v (!pm)) := by
    funext ⟨k, f, coins⟩
    apply List.ext_getElem (by simp [outputTokenSpec])
    intro i hi1 hi2
    simp [outputTokenSpec, ConventionalCircuit.length_gateList]
  have hbody : ComputableInPolyTime
      (fun p : TokenSpecData =>
        (List.range p.numOutputs).map fun o =>
          let v := p.numInputs + p.gates.length - p.numOutputs + o
          let pm := permOf p.coins v
          (labelOf p.secParam (p.numInputs + p.gates.length) p.coins v pm,
           labelOf p.secParam (p.numInputs + p.gates.length) p.coins v (!pm)))
      encTokenSpecData (encList (encProd encBits encBits)) := by
    realize_ppt
  have hdata : ComputableInPolyTime
      (fun p : ℕ × ValidCircuit × List Bool =>
        TokenSpecData.mk p.1 p.2.1.val.n p.2.1.val.m p.2.1.val.gateList p.2.2)
      (encProd encUnary (encProd encValidCircuit encBits)) encTokenSpecData := by
    have _ := circuitData_polyTime
    realize_ppt
  rw [heq]
  exact hbody.comp hdata

/-- `(PointPermute.scheme family).withTokenDecoding (PointPermute.outputTokenSpec family)` is
efficient whenever `family` is computable in polynomial time. -/
theorem withTokenDecoding_isEfficient {family : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ((scheme family).withTokenDecoding (outputTokenSpec family)).IsEfficient encValidCircuit :=
  (scheme_isEfficient hf).withTokenDecoding (by realize_ppt [outputTokenSpec])
    (outputTokenSpec_tokens_polyTime family) (by realize_ppt [outputTokenSpec])

/-- A minimal valid two-input, one-output, one-gate circuit used to witness output-simulatability
failure and bit-flipping forgeries against `PointPermute.decodeWord`. -/
private def oneGateCircuit : ValidCircuit :=
  mTopoInv ⟨sizeTopo ⟨2, 1, 1, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    sizeTopo_isValid ⟨2, 1, 1, le_rfl, le_rfl, le_rfl, le_rfl⟩⟩

private theorem oneGateCircuit_dims :
    oneGateCircuit.val.n = 2 ∧ oneGateCircuit.val.m = 1 ∧ oneGateCircuit.val.q = 1 :=
  ⟨rfl, rfl, rfl⟩

private theorem eval_oneGateCircuit_eq_labelOf (family : List Bool → List Bool → List Bool)
    (k : ℕ) (coins : List Bool) :
    (scheme family).evalGarbled ((scheme family).gb k oneGateCircuit coins).fn
        ((scheme family).encode ((scheme family).gb k oneGateCircuit coins).encInfo
          [false, false]) =
      labelOf k 3 coins 2
        (if ((scheme family).ev oneGateCircuit [false, false]).headD false then
          !(permOf coins 2)
        else permOf coins 2) := by
  have ⟨hn, hm, hq⟩ := oneGateCircuit_dims
  have hlen_ev : ((scheme family).ev oneGateCircuit [false, false]).length = 1 := by
    simp [scheme, ConventionalCircuit.length_evalCirc oneGateCircuit.val [false, false]
      oneGateCircuit.property.m_le_q, hm]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen_ev
  rw [eval_eq_activeTokens_pointPermute family (fun _ => id) k oneGateCircuit coins [false, false]
    rfl, hb]
  dsimp only [outputTokenSpec, scheme]
  rw [List.ofFn_congr hm]
  cases b <;> simp [hn, hm, hq]

/-- `PointPermute.scheme family` is **not** output-simulatable ([BonehShoup2023], version 0.6,
§23.3.5, Definition 23.4, p. 1028): on `oneGateCircuit` at `k = 1`, `decInfo` records only the
single output permutation bit (`m = 1`), whereas `evalWord` outputs the `(k + 2)`-bit active
output-wire label whose `(k + 1)`-bit key varies independently of `decInfo`. -/
theorem not_outputSimulatable (family : List Bool → List Bool → List Bool) :
    ¬ (scheme family).OutputSimulatable := by
  rintro ⟨reverse, -, hrev⟩
  -- Pick two 15-bit coin strings agreeing on the 3 permutation bits but opposite on all key bits.
  have ⟨hn, hm, hq⟩ := oneGateCircuit_dims
  let coins₀ : List Bool := List.replicate 15 false
  let coins₁ : List Bool := List.replicate 3 false ++ List.replicate 12 true
  have hc₀ : coins₀.length = (scheme family).coins 1 oneGateCircuit := rfl
  have hc₁ : coins₁.length = (scheme family).coins 1 oneGateCircuit := rfl
  have hrev₀ := hrev 1 Nat.zero_lt_one oneGateCircuit [false, false] rfl
    ((scheme family).gb 1 oneGateCircuit coins₀)
    ((scheme family).mem_support_eval_garble_iff.mpr ⟨coins₀, hc₀, rfl⟩)
  have hrev₁ := hrev 1 Nat.zero_lt_one oneGateCircuit [false, false] rfl
    ((scheme family).gb 1 oneGateCircuit coins₁)
    ((scheme family).mem_support_eval_garble_iff.mpr ⟨coins₁, hc₁, rfl⟩)
  -- Identical `decInfo` forces the reverser to produce equal active output labels for both coins.
  have hdec_eq : ((scheme family).gb 1 oneGateCircuit coins₀).decInfo =
      ((scheme family).gb 1 oneGateCircuit coins₁).decInfo := by
    simp only [scheme, decInfoWord]
    rw [List.ofFn_congr hm]
    simp [hn, hm, hq, permOf, coins₀, coins₁]
  have heval_eq := hrev₀.trans (hdec_eq ▸ hrev₁.symm)
  rw [eval_oneGateCircuit_eq_labelOf, eval_oneGateCircuit_eq_labelOf] at heval_eq
  -- Compare bit 0 of the active output key (`false` under `coins₀`, `true` under `coins₁`).
  have hbit := congrArg (fun l => l.getD 0 false) heval_eq
  have hbit_label : ∀ (coins : List Bool) (col : Bool),
      (labelOf 1 3 coins 2 col).getD 0 false = (keyOf 1 3 coins 2 col).getD 0 false := by
    intro coins col
    rw [labelOf, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [keyOf]), ← List.getD_eq_getElem?_getD]
  rw [hbit_label, hbit_label] at hbit
  have hkey_const : ∀ (v col : Bool),
      (keyOf 1 3 (List.replicate 3 false ++ List.replicate 12 v) 2 col).getD 0 false = v := by
    intro v col
    rw [keyOf, BitString.getD_listRow (by omega)]
    cases col <;> simp
  have hc₀_eq : coins₀ = List.replicate 3 false ++ List.replicate 12 false := rfl
  rw [hc₀_eq, hkey_const false, hkey_const true] at hbit
  exact Bool.noConfusion hbit

/-- A trivial strict-PPT `Aut` adversary against `PointPermute.scheme family`: it queries
`oneGateCircuit` on `[false, false]`, evaluates `Y = Ev(F, X)`, and flips every bit of `Y`.
Because `PointPermute.decodeWord` only checks `Y.length % d.length = 0` and nonemptiness, it
accepts `Y.map (!.)` and breaks `aut` with probability `1`. -/
def flipForger (family : List Bool → List Bool → List Bool) :
    AutAdversary ValidCircuit Unit where
  choose _ := pure (⟨oneGateCircuit, [false, false]⟩, ())
  guess _ view := pure ((evalWord family view.fn view.input).map (!·))

/-- `PointPermute.flipForger` runs in uniform strict PPT whenever `family` is polynomial time. -/
theorem isPPT_flipForger {family : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) encObvView encBits
      encUnit (fun _ => flipForger family) where
  choose := by realize_ppt [flipForger]
  guess := by
    have _ : ComputableInPolyTime (fun p : List Bool × List Bool => evalWord family p.1 p.2)
        (encProd encBits encBits) encBits := (scheme_isEfficient hf).evalGarbled
    realize_ppt [flipForger]

/-- **`PointPermute.decodeWord` fails authenticity unconditionally with advantage `1`**: for every
`family` and every security parameter `k`, `flipForger family` wins `Aut` with probability `1`. -/
theorem autAdvantage_flipForger (family : List Bool → List Bool → List Bool) (k : ℕ) :
    Experiment.succProbability (autExperiment (scheme family) k (flipForger family)) = 1 := by
  have ⟨_, hm, _⟩ := oneGateCircuit_dims
  rw [Experiment.succProbability, Game.succProbability_eq_one_iff]
  simp only [autExperiment, flipForger, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.pure_bind]
  dsimp only
  have hvalid : ([false, false] : List Bool).length = (scheme family).inLen oneGateCircuit := rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hvalid)]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  rw [← PMF.bind_const (ProbComp.eval ((scheme family).garble k oneGateCircuit)) (PMF.pure true)]
  refine PMF.bind_congr_on_support _ _ _ fun g hg => ?_
  obtain ⟨coins, _, rfl⟩ := (scheme family).mem_support_eval_garble_iff.mp hg
  let Y := evalWord family (fnWord family k oneGateCircuit.val coins)
    (projectiveEncode (encInfoWord k oneGateCircuit.val coins) [false, false])
  have hlen : Y.length = k + 2 :=
    (congrArg List.length (eval_oneGateCircuit_eq_labelOf family k coins)).trans
      (length_labelOf _ _ _ _ _)
  have hpos : 0 < Y.length := hlen.symm ▸ Nat.zero_lt_succ _
  have hne : Y.map (!·) ≠ Y := by
    intro heq
    have hhd := congrArg (fun l => l.getD 0 false) heq
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hpos] at hhd
    cases Y[0] <;> simp at hhd
  simp [scheme, Y, decodeWord, decInfoWord, hm, Nat.mod_one, bne_iff_ne.mpr hne, hpos]

/-- `PointPermute.scheme family` fails asymptotic authenticity (`Scheme.AutSecure`) whenever
`family` is computable in polynomial time, witnessed by `PointPermute.flipForger family`. -/
theorem not_autSecure {family : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ¬ (scheme family).AutSecure encValidCircuit := by
  intro haut
  have hneg := haut Unit encUnit (fun _ => flipForger family) (isPPT_flipForger hf)
  exact not_negligible_const one_ne_zero (by simpa [autAdvantage_flipForger] using hneg)

end PointPermute

end Cslib.Crypto.Garbling
