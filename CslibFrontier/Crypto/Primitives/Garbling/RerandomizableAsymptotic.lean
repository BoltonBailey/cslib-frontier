/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Efficient
public import CslibFrontier.Crypto.Primitives.Garbling.Rerandomizable
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Injectivity
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Asymptotic rerandomizable garbling and uniform PPT explainability reductions

Uniform strict-PPT word-level rerandomizable garbling scheme families
(`WordRerandomizableGarbling`) and uniform two-stage (`TwoStage.IsPPT`) counterparts of the
single-instance explainability reductions of
`CslibFrontier.Crypto.Primitives.Garbling.Rerandomizable`, motivated by
[AcharyaHazayKolesnikovPrabhakaran2024], Definition 3 (ePrint 2024/383).

## Formal setting and relation to `Rerandomizable.lean`

At each security parameter `k` and function `f : Fn` with `m = W.inLen f` input wires, garbling
coins are uniform bit strings of length `W.coinLen k f` and rerandomization coins are uniform bit
strings of length `W.rerandCoinLen k f`. The typed projection `W.toFinite k f` packages level `k`
at function `f` as a `RerandomizableGarbling Unit (W.inLen f)`, and
`WordRerandomizableGarbling.RandomnessComposition` (`WordInvertible`) lifts via `toFiniteRC`
(`toFiniteInvertible`) to the finite randomness-composition and inverse structures of
`CslibFrontier.Crypto.Primitives.Garbling.Rerandomizable`.

Security games use two-stage uniform strict-PPT distinguishers (`TwoStage.IsPPT`) that choose a
query `q = (f, x)` and saved state `σ` in stage 1 and distinguish real from ideal views (or `⊥`
when `q.input.length ≠ W.inLen q.fn`) in stage 2, matching the uniform two-stage model of
`CslibFrontier.Crypto.Primitives.Garbling.Asymptotic` and
`CslibFrontier.Crypto.Primitives.Garbling.FoundationsAsymptotic`. Indistinguishability between
the real and ideal experiments is expressed directly via `Game.Indistinguishable`.

## Main definitions

* `Cslib.Crypto.Garbling.WordRerandView`, `Cslib.Crypto.Garbling.WordExplainGbView`,
  `Cslib.Crypto.Garbling.WordExplainRerandView`: word-level views and their encodings
  `encWordRerandView`, `encWordExplainGbView`, `encWordExplainRerandView`.
* `Cslib.Crypto.Garbling.WordRerandomizableGarbling`: word-level rerandomizable garbling family,
  with efficiency predicate `WordRerandomizableGarbling.IsEfficient`, composition data
  `WordRerandomizableGarbling.RandomnessComposition`, inverse data `WordInvertible`, and finite
  bridge `WordRerandomizableGarbling.toFinite`.
* `Cslib.Crypto.Garbling.WordRerandomizableGarbling.rerandWordExperiment`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainGbWordExperiment`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainRerandWordExperiment`: uniform
  two-stage experiments.
* `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainGbReductionWord`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainRerandReductionLeftWord`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainRerandReductionRightWord`: certified
  uniform strict-PPT word reductions.
* `Cslib.Crypto.Garbling.WordRerandomizableGarbling.toWordRerandView`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.encFiniteRerandView`: projection and encoding
  of finite `(W.toFinite k f).RerandView` slices.

## Main results

* `Cslib.Crypto.Garbling.WordRerandomizableGarbling.isPPT_explainGbReductionWord`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.isPPT_explainRerandReductionLeftWord`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.isPPT_explainRerandReductionRightWord`:
  uniform strict-PPT certificates for all three word reductions.
* `Cslib.Crypto.Garbling.WordRerandomizableGarbling.isPPTOn_explainGbReduction`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.isPPTOn_explainRerandReductionLeft`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.isPPTOn_explainRerandReductionRight`:
  uniform strict-PPT certificates for the three finite `RerandomizableGarbling` explainability
  reductions on `W.toFinite` slices.
* `Cslib.Crypto.Garbling.WordRerandomizableGarbling.eval_rerandWordExperiment_*`:
  distributional bridges equating the word experiments on the certified word reductions to the
  finite reductions of `CslibFrontier.Crypto.Primitives.Garbling.Rerandomizable` at
  `W.toFinite k q.fn`.
* `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainGbSecure_of_rerandPrivacy`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainRerandSecure_of_rerandPrivacy`:
  asymptotic explainable garbling and explainable rerandomization from rerandomization privacy.

## Implementation notes

Word-level views (`WordRerandView`, `WordExplainGbView`, `WordExplainRerandView`) and reduction
state (`RerandReductionState`) are encoded via `enc_structure` and linked to single-instance
`RerandomizableGarbling` slices through `toFinite`, `toFiniteRC`, and `toFiniteInvertible`.
All three word-to-finite reduction bridges (`eval_rerandWordExperiment_*`) factor through a single
private projection lemma (`eval_rerandWordExperiment_of_onSome`) handling both the real (`b = true`)
and ideal (`b = false`) branches uniformly, and view-law proofs normalize `ProbComp.eval` binds via
the `pmf_norm` simp set.

## References

* [A. Acharya, C. Hazay, V. Kolesnikov, M. Prabhakaran, *Malicious Security for SCALES:
  Outsourced Computation with Ephemeral Servers*][AcharyaHazayKolesnikovPrabhakaran2024];
  see `CslibFrontier.Crypto.Primitives.Garbling.Rerandomizable`.
-/

public section

namespace Cslib.Crypto.Garbling

open Probability Turing.MultiTapeTM

/-! ### Word views and encodings -/

/-- Word-level rerandomization-privacy view: base coins, challenge circuit, and input wire
labels. -/
@[ext]
structure WordRerandView where
  /-- Base garbling coins. -/
  coins : List Bool
  /-- Challenge garbled circuit. -/
  circuit : List Bool
  /-- Input wire labels for the challenge circuit. -/
  input : List (List Bool)
  deriving DecidableEq

/-- Framed encoding of `WordRerandView`. -/
enc_structure encWordRerandView : WordRerandView where
  coins : encBits, circuit : encBits, input : (encList encBits)

/-- Word-level explainable-garbling view: base input labels, base circuit, candidate circuit, and
explanation coins. -/
@[ext]
structure WordExplainGbView where
  /-- Input wire labels for the base circuit. -/
  input : List (List Bool)
  /-- Base garbled circuit. -/
  base : List Bool
  /-- Challenge garbled circuit. -/
  candidate : List Bool
  /-- Garbling coins claimed to produce `candidate`. -/
  coins : List Bool
  deriving DecidableEq

/-- Framed encoding of `WordExplainGbView`. -/
enc_structure encWordExplainGbView : WordExplainGbView where
  input : (encList encBits), base : encBits, candidate : encBits, coins : encBits

/-- Word-level explainable-rerandomization view: base circuit, input labels for the first
rerandomization, both rerandomized circuits, and explanation coins. -/
@[ext]
structure WordExplainRerandView where
  /-- Base garbled circuit. -/
  base : List Bool
  /-- Input wire labels for the first rerandomized circuit. -/
  input : List (List Bool)
  /-- First rerandomized circuit. -/
  rerandomized : List Bool
  /-- Challenge garbled circuit. -/
  candidate : List Bool
  /-- Rerandomization coins claimed to map `base` to `candidate`. -/
  coins : List Bool
  deriving DecidableEq

/-- Framed encoding of `WordExplainRerandView`. -/
enc_structure encWordExplainRerandView : WordExplainRerandView where
  base : encBits, input : (encList encBits), rerandomized : encBits,
  candidate : encBits, coins : encBits

/-- Saved state of the explainability-to-rerandomization reductions: the underlying distinguisher's
state and its chosen query. -/
structure RerandReductionState (Fn σ : Type) where
  /-- Saved state of the explainability distinguisher. -/
  state : σ
  /-- Chosen query `(f, x)` from stage 1. -/
  query : Query Fn

/-- Framed encoding of `RerandReductionState`. -/
enc_structure encRerandReductionState (Fn : Type) (σ : Type) (encFn : Fn ↪ List Bool)
    (encσ : σ ↪ List Bool) : RerandReductionState Fn σ where
  state : encσ, query : (encQuery Fn encFn)

/-! ### Word-level scheme family -/

/-- A word-level projective rerandomizable garbling scheme family over function descriptions `Fn`,
parameterized by security parameter `k : ℕ`. Coins at level `k` and function `f` are uniform bit
strings of length `coinLen k f` and `rerandCoinLen k f`. -/
structure WordRerandomizableGarbling (Fn : Type) where
  /-- Input length `f.n` of a function description. -/
  inLen : Fn → ℕ
  /-- Bit-length of garbling coins at `(k, f)`. -/
  coinLen : ℕ → Fn → ℕ
  /-- Bit-length of rerandomization coins at `(k, f)`. -/
  rerandCoinLen : ℕ → Fn → ℕ
  /-- Domain invariant on well-formed garbled circuits at `(k, f)`. -/
  ValidGC : ℕ → Fn → List Bool → Prop := fun _ _ _ => True
  /-- Domain invariant on well-formed wire labels at `(k, f)`. -/
  ValidLabel : ℕ → Fn → List Bool → Prop := fun _ _ _ => True
  /-- Domain invariant on well-formed wire permutations at `(k, f)`. -/
  ValidPerm : ℕ → Fn → List Bool → Prop := fun _ _ _ => True
  /-- Plaintext semantics `ev(f, x)`. -/
  evalFn : Fn → List Bool → List Bool
  /-- Deterministic garbling map `(k, f, coins) ↦ (circuit, labels)`. -/
  gb : ℕ → Fn → List Bool → List Bool × List (List Bool × List Bool)
  /-- Deterministic rerandomization map `(k, gc, coins') ↦ (circuit', perms)`. -/
  rerand : ℕ → List Bool → List Bool → List Bool × List (List Bool)
  /-- Wire-permutation action on a wire label. -/
  act : ℕ → List Bool → List Bool → List Bool
  /-- Composition of two wire permutations, `p` followed by `q`. -/
  comp : ℕ → List Bool → List Bool → List Bool
  /-- Evaluation of a garbled circuit on encoded wire labels. -/
  evaluate : ℕ → List Bool → List (List Bool) → List Bool
  /-- Garbling outputs a valid garbled circuit. -/
  validGC_gb : ∀ k f r, r.length = coinLen k f → ValidGC k f (gb k f r).1
  /-- Garbling outputs one label pair per input wire. -/
  labels_length_gb : ∀ k f r, r.length = coinLen k f → (gb k f r).2.length = inLen f
  /-- Every label emitted by garbling is well-formed. -/
  validLabel_gb : ∀ k f r, r.length = coinLen k f →
    ∀ p ∈ (gb k f r).2, ValidLabel k f p.1 ∧ ValidLabel k f p.2
  /-- Rerandomizing a valid circuit outputs a valid circuit. -/
  validGC_rerand : ∀ k f gc r', ValidGC k f gc → r'.length = rerandCoinLen k f →
    ValidGC k f (rerand k gc r').1
  /-- Rerandomizing a valid circuit outputs one permutation per input wire. -/
  perm_length_rerand : ∀ k f gc r', ValidGC k f gc → r'.length = rerandCoinLen k f →
    (rerand k gc r').2.length = inLen f
  /-- Every permutation emitted by rerandomization is well-formed. -/
  validPerm_rerand : ∀ k f gc r', ValidGC k f gc → r'.length = rerandCoinLen k f →
    ∀ π ∈ (rerand k gc r').2, ValidPerm k f π
  /-- Acting on a valid label by a valid permutation preserves label well-formedness. -/
  validLabel_act : ∀ k f π L, ValidPerm k f π → ValidLabel k f L →
    ValidLabel k f (act k π L)
  /-- Composing valid permutations preserves permutation well-formedness. -/
  validPerm_comp : ∀ k f p q, ValidPerm k f p → ValidPerm k f q →
    ValidPerm k f (comp k p q)

namespace WordRerandomizableGarbling

/-- Encode Boolean input list `x` using projective wire label pairs `labels`. -/
@[expose] def encodeWords (labels : List (List Bool × List Bool)) (x : List Bool) :
    List (List Bool) :=
  (labels.zip x).map fun ((l₀, l₁), b) => if b then l₁ else l₀

variable {Fn σ : Type} (W : WordRerandomizableGarbling Fn)

/-- Apply per-wire permutations `perms` to encoded wire labels `input`. -/
@[expose] def permInputWords (k : ℕ) (perms input : List (List Bool)) : List (List Bool) :=
  (perms.zip input).map fun p => W.act k p.1 p.2

/-- Apply per-wire permutations `perms` to both labels of each pair in `labels`. -/
@[expose] def permEncodingWords (k : ℕ) (perms : List (List Bool))
    (labels : List (List Bool × List Bool)) : List (List Bool × List Bool) :=
  (perms.zip labels).map fun (π, (l₀, l₁)) => (W.act k π l₀, W.act k π l₁)

/-- Correctness of fresh garblings in the word-level family. -/
@[expose] def Correct : Prop :=
  ∀ k f x r, x.length = W.inLen f → r.length = W.coinLen k f →
    W.evaluate k (W.gb k f r).1 (encodeWords (W.gb k f r).2 x) = W.evalFn f x

/-- Correctness of rerandomized garblings in the word-level family. -/
@[expose] def RerandCorrect : Prop :=
  ∀ k f x r r', x.length = W.inLen f → r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    let g := W.gb k f r
    let q := W.rerand k g.1 r'
    W.evaluate k q.1 (encodeWords (W.permEncodingWords k q.2 g.2) x) = W.evalFn f x

/-- Encoding of `(k, a, b) : ℕ × List Bool × List Bool` with unary security parameter `k`. -/
abbrev encParamBitsPair : (ℕ × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- Encoding of `(k, f, a, b) : ℕ × Fn × List Bool × List Bool` with unary security parameter
`k`. -/
abbrev encParamFnBitsPair (encFn : Fn ↪ List Bool) :
    (ℕ × Fn × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encFn (encProd encBits encBits))

/-- Uniform polynomial-time efficiency of all word-level algorithms of `W`. -/
structure IsEfficient (encFn : Fn ↪ List Bool) : Prop where
  /-- Input length reader is polynomial time in unary. -/
  inLen : ComputableInPolyTime W.inLen encFn encUnary
  /-- Garbling coin length is polynomial time in unary. -/
  coinLen : ComputableInPolyTime (fun p : ℕ × Fn => W.coinLen p.1 p.2)
    (encProd encUnary encFn) encUnary
  /-- Rerandomization coin length is polynomial time in unary. -/
  rerandCoinLen : ComputableInPolyTime (fun p : ℕ × Fn => W.rerandCoinLen p.1 p.2)
    (encProd encUnary encFn) encUnary
  /-- Deterministic garbling is polynomial time. -/
  gb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => W.gb p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encFn encBits)) (encProd encBits (encList (encProd encBits encBits)))
  /-- Deterministic rerandomization is polynomial time. -/
  rerand : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => W.rerand p.1 p.2.1 p.2.2)
    encParamBitsPair (encProd encBits (encList encBits))
  /-- Permutation action on labels is polynomial time. -/
  act : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => W.act p.1 p.2.1 p.2.2)
    encParamBitsPair encBits
  /-- Permutation composition is polynomial time. -/
  comp : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => W.comp p.1 p.2.1 p.2.2)
    encParamBitsPair encBits
  /-- Garbled evaluation is polynomial time. -/
  evaluate : ComputableInPolyTime
    (fun p : ℕ × List Bool × List (List Bool) => W.evaluate p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encBits (encList encBits))) encBits
  /-- Plaintext evaluation is polynomial time. -/
  evalFn : ComputableInPolyTime (fun p : Fn × List Bool => W.evalFn p.1 p.2)
    (encProd encFn encBits) encBits

/-- Word-level randomness composition for `W`. -/
structure RandomnessComposition where
  /-- Garbling coins explaining a rerandomization step. -/
  explainGb : ℕ → Fn → List Bool → List Bool → List Bool
  /-- Rerandomization coins explaining two sequential rerandomization steps. -/
  explainRerand : ℕ → Fn → List Bool → List Bool → List Bool
  /-- `explainGb` preserves garbling coin length. -/
  explainGb_length : ∀ k f r r', r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    (explainGb k f r r').length = W.coinLen k f
  /-- `explainRerand` preserves rerandomization coin length. -/
  explainRerand_length : ∀ k f r₁ r₂, r₁.length = W.rerandCoinLen k f →
    r₂.length = W.rerandCoinLen k f → (explainRerand k f r₁ r₂).length = W.rerandCoinLen k f
  /-- Garbling with `explainGb r r'` produces the same circuit as rerandomizing `gb f r` with
  `r'`. -/
  gb_explainGb_circuit : ∀ k f r r', r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    (W.gb k f (explainGb k f r r')).1 = (W.rerand k (W.gb k f r).1 r').1
  /-- Garbling with `explainGb r r'` produces the permuted labels of `gb f r`. -/
  gb_explainGb_labels : ∀ k f r r', r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    (W.gb k f (explainGb k f r r')).2 =
      W.permEncodingWords k (W.rerand k (W.gb k f r).1 r').2 (W.gb k f r).2
  /-- Rerandomizing with `explainRerand r₁ r₂` produces the same circuit as two steps. -/
  rerand_explainRerand_circuit : ∀ k f r r₁ r₂, r.length = W.coinLen k f →
    r₁.length = W.rerandCoinLen k f → r₂.length = W.rerandCoinLen k f →
    (W.rerand k (W.gb k f r).1 (explainRerand k f r₁ r₂)).1 =
      (W.rerand k (W.rerand k (W.gb k f r).1 r₁).1 r₂).1
  /-- Rerandomizing with `explainRerand r₁ r₂` produces the composed wire permutations. -/
  rerand_explainRerand_perm : ∀ k f r r₁ r₂, r.length = W.coinLen k f →
    r₁.length = W.rerandCoinLen k f → r₂.length = W.rerandCoinLen k f →
    let q₁ := W.rerand k (W.gb k f r).1 r₁
    let q₂ := W.rerand k q₁.1 r₂
    (W.rerand k (W.gb k f r).1 (explainRerand k f r₁ r₂)).2 =
      (q₁.2.zip q₂.2).map fun p => W.comp k p.1 p.2

/-- Word-level inverse data for randomness composition. -/
structure WordInvertible (rc : W.RandomnessComposition) where
  /-- Inverse of `explainGb k f · r'` on exact-length coin strings. -/
  unexplainGb : ℕ → Fn → List Bool → List Bool → List Bool
  /-- `unexplainGb` preserves garbling coin length. -/
  unexplainGb_length : ∀ k f r r', r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    (unexplainGb k f r r').length = W.coinLen k f
  /-- Left inverse law for `unexplainGb`. -/
  unexplainGb_explainGb : ∀ k f r r', r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    unexplainGb k f (rc.explainGb k f r r') r' = r
  /-- Right inverse law for `unexplainGb`. -/
  explainGb_unexplainGb : ∀ k f r r', r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    rc.explainGb k f (unexplainGb k f r r') r' = r
  /-- `explainRerand` is injective in its first argument on exact-length coin strings. -/
  explainRerand_inj : ∀ k f r₁ r₁' r₂, r₁.length = W.rerandCoinLen k f →
    r₁'.length = W.rerandCoinLen k f → r₂.length = W.rerandCoinLen k f →
    rc.explainRerand k f r₁ r₂ = rc.explainRerand k f r₁' r₂ → r₁ = r₁'
  /-- Coins undoing a rerandomization step. -/
  invRerand : ℕ → Fn → List Bool → List Bool
  /-- `invRerand` preserves rerandomization coin length. -/
  invRerand_length : ∀ k f r', r'.length = W.rerandCoinLen k f →
    (invRerand k f r').length = W.rerandCoinLen k f
  /-- `invRerand` is injective on exact-length coin strings. -/
  invRerand_inj : ∀ k f r₁ r₂, r₁.length = W.rerandCoinLen k f →
    r₂.length = W.rerandCoinLen k f → invRerand k f r₁ = invRerand k f r₂ → r₁ = r₂
  /-- Undoing a rerandomization step restores the original circuit. -/
  rerand_invRerand : ∀ k f gc r', W.ValidGC k f gc → r'.length = W.rerandCoinLen k f →
    (W.rerand k (W.rerand k gc r').1 (invRerand k f r')).1 = gc
  /-- Undoing a rerandomization step restores every valid label on every wire. -/
  act_invRerand : ∀ k f gc r' (i : Fin (W.inLen f)) L,
    (hgc : W.ValidGC k f gc) → (hr' : r'.length = W.rerandCoinLen k f) → W.ValidLabel k f L →
    let q₁ := W.rerand k gc r'
    let hgc₁ := W.validGC_rerand k f gc r' hgc hr'
    let q₂ := W.rerand k q₁.1 (invRerand k f r')
    let hlen₁ := W.perm_length_rerand k f gc r' hgc hr'
    let hlen₂ :=
      W.perm_length_rerand k f q₁.1 (invRerand k f r') hgc₁ (invRerand_length k f r' hr')
    W.act k (q₂.2[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen₂.symm))
      (W.act k (q₁.2[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen₁.symm)) L) = L

/-! ### Finite projection `toFinite` -/

private theorem validGC_gb_ofFn (k : ℕ) (f : Fn) (r : BitString (W.coinLen k f)) :
    W.ValidGC k f (W.gb k f (List.ofFn r)).1 :=
  W.validGC_gb k f (List.ofFn r) List.length_ofFn

private theorem labels_length_gb_ofFn (k : ℕ) (f : Fn) (r : BitString (W.coinLen k f)) :
    (W.gb k f (List.ofFn r)).2.length = W.inLen f :=
  W.labels_length_gb k f (List.ofFn r) List.length_ofFn

private theorem perm_length_rerand_ofFn (k : ℕ) (f : Fn) {gc : List Bool}
    (hgc : W.ValidGC k f gc) (r' : BitString (W.rerandCoinLen k f)) :
    (W.rerand k gc (List.ofFn r')).2.length = W.inLen f :=
  W.perm_length_rerand k f gc (List.ofFn r') hgc List.length_ofFn

/-- Package level `k` and function `f` of `W` as a single-instance `RerandomizableGarbling`
scheme over finite `BitString` coin spaces and well-formed word subtypes. -/
@[expose] def toFinite (k : ℕ) (f : Fn) : RerandomizableGarbling Unit (W.inLen f) where
  GC := { w : List Bool // W.ValidGC k f w }
  Label := { w : List Bool // W.ValidLabel k f w }
  Perm := { w : List Bool // W.ValidPerm k f w }
  Coins := BitString (W.coinLen k f)
  RerandCoins := BitString (W.rerandCoinLen k f)
  Out := List Bool
  evalFn _ x := W.evalFn f (List.ofFn x)
  garble _ r :=
    let res := W.gb k f (List.ofFn r)
    { circuit := ⟨res.1, W.validGC_gb k f (List.ofFn r) List.length_ofFn⟩
      labels := fun i =>
        let hlen := W.labels_length_gb k f (List.ofFn r) List.length_ofFn
        let pair := res.2[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
        have hp := W.validLabel_gb k f (List.ofFn r) List.length_ofFn pair (List.getElem_mem _)
        (⟨pair.1, hp.1⟩, ⟨pair.2, hp.2⟩) }
  rerand gc r' :=
    let res := W.rerand k gc.val (List.ofFn r')
    { circuit := ⟨res.1, W.validGC_rerand k f gc.val (List.ofFn r') gc.property List.length_ofFn⟩
      perm := fun i =>
        let hlen := W.perm_length_rerand k f gc.val (List.ofFn r') gc.property List.length_ofFn
        let π := res.2[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
        ⟨π, W.validPerm_rerand k f gc.val (List.ofFn r') gc.property List.length_ofFn π
          (List.getElem_mem _)⟩ }
  act π L := ⟨W.act k π.val L.val, W.validLabel_act k f π.val L.val π.property L.property⟩
  comp p q := ⟨W.comp k p.val q.val, W.validPerm_comp k f p.val q.val p.property q.property⟩
  evaluate gc X := W.evaluate k gc.val (List.ofFn fun i => (X i).val)

private theorem encodeWords_ofFn_labels {m : ℕ}
    (labels : List (List Bool × List Bool)) (hl : labels.length = m)
    (x : Fin m → Bool) :
    encodeWords labels (List.ofFn x) =
      List.ofFn fun i : Fin m =>
        if x i then (labels[i.val]'(Nat.lt_of_lt_of_eq i.isLt hl.symm)).2
        else (labels[i.val]'(Nat.lt_of_lt_of_eq i.isLt hl.symm)).1 := by
  apply List.ext_getElem
  · simp [encodeWords, hl]
  · intro i hi _
    simp [encodeWords]

private theorem permEncodingWords_eq_ofFn (k m : ℕ)
    (perms : List (List Bool)) (labels : List (List Bool × List Bool))
    (hp : perms.length = m) (hl : labels.length = m) :
    W.permEncodingWords k perms labels =
      List.ofFn fun i : Fin m =>
        (W.act k (perms[i.val]'(Nat.lt_of_lt_of_eq i.isLt hp.symm))
            (labels[i.val]'(Nat.lt_of_lt_of_eq i.isLt hl.symm)).1,
          W.act k (perms[i.val]'(Nat.lt_of_lt_of_eq i.isLt hp.symm))
            (labels[i.val]'(Nat.lt_of_lt_of_eq i.isLt hl.symm)).2) := by
  apply List.ext_getElem
  · simp [permEncodingWords, hp, hl]
  · intro i hi _
    simp [permEncodingWords]

private theorem permInputWords_eq_ofFn (k m : ℕ)
    (perms input : List (List Bool)) (hp : perms.length = m) (hi : input.length = m) :
    W.permInputWords k perms input =
      List.ofFn fun i : Fin m =>
        W.act k (perms[i.val]'(Nat.lt_of_lt_of_eq i.isLt hp.symm))
          (input[i.val]'(Nat.lt_of_lt_of_eq i.isLt hi.symm)) := by
  apply List.ext_getElem
  · simp [permInputWords, hp, hi]
  · intro i hi' _
    simp [permInputWords]

/-- Under word-level correctness `W.Correct`, each finite slice `W.toFinite k f` satisfies
`RerandomizableGarbling.Correct`. -/
theorem toFinite_correct (hc : W.Correct) (k : ℕ) (f : Fn) :
    (W.toFinite k f).Correct := by
  intro _ x r
  dsimp only [RerandomizableGarbling.evalGarbled, RerandomizableGarbling.encode, toFinite]
  have hlen := W.labels_length_gb_ofFn k f r
  simp only [apply_ite Subtype.val]
  rw [← encodeWords_ofFn_labels _ hlen x]
  exact hc k f (List.ofFn x) (List.ofFn r) List.length_ofFn List.length_ofFn

private theorem toFiniteRC_garble_explainGb (rc : W.RandomnessComposition) (k : ℕ) (f : Fn)
    (r : BitString (W.coinLen k f)) (r' : BitString (W.rerandCoinLen k f)) :
    (W.toFinite k f).garble ()
        (BitString.ofList (W.coinLen k f) (rc.explainGb k f (List.ofFn r) (List.ofFn r'))) =
      (W.toFinite k f).rerandGarbled ((W.toFinite k f).garble () r) r' := by
  have he := BitString.ofFn_ofList
    (rc.explainGb_length k f (List.ofFn r) (List.ofFn r') List.length_ofFn List.length_ofFn)
  -- Compare the garbled circuits first, then both labels on each input wire.
  refine RerandomizableGarbling.Garbled.ext (Subtype.ext ?_) (funext fun i => Prod.ext ?_ ?_)
  · change (W.gb k f _).1 = (W.rerand k (W.gb k f (List.ofFn r)).1 (List.ofFn r')).1
    rw [he, rc.gb_explainGb_circuit k f (List.ofFn r) (List.ofFn r')
      List.length_ofFn List.length_ofFn]
  all_goals
    apply Subtype.ext
    have hlab := rc.gb_explainGb_labels k f (List.ofFn r) (List.ofFn r')
      List.length_ofFn List.length_ofFn
    have hlen1 := W.labels_length_gb k f
      (rc.explainGb k f (List.ofFn r) (List.ofFn r'))
      (rc.explainGb_length k f (List.ofFn r) (List.ofFn r') List.length_ofFn List.length_ofFn)
    have hgb : (W.gb k f (List.ofFn (BitString.ofList (W.coinLen k f)
        (rc.explainGb k f (List.ofFn r) (List.ofFn r'))))).2 =
        (W.gb k f (rc.explainGb k f (List.ofFn r) (List.ofFn r'))).2 :=
      congrArg Prod.snd (congrArg (W.gb k f) he)
    have h1 := List.getElem_of_eq hgb (i := i.val)
      (Nat.lt_of_lt_of_eq i.isLt (W.labels_length_gb_ofFn k f _).symm)
    have h2 := List.getElem_of_eq hlab (i := i.val) (Nat.lt_of_lt_of_eq i.isLt hlen1.symm)
    simp only [permEncodingWords, List.getElem_map, List.getElem_zip] at h2
    dsimp only [toFinite, RerandomizableGarbling.rerandGarbled, RerandomizableGarbling.permEncoding]
    first | exact congrArg Prod.fst (h1.trans h2) | exact congrArg Prod.snd (h1.trans h2)

private theorem toFiniteRC_rerand_explainRerand (rc : W.RandomnessComposition) (k : ℕ) (f : Fn)
    (r : BitString (W.coinLen k f)) (r₁ r₂ : BitString (W.rerandCoinLen k f)) :
    (W.toFinite k f).rerand ((W.toFinite k f).garble () r).circuit
        (BitString.ofList (W.rerandCoinLen k f)
          (rc.explainRerand k f (List.ofFn r₁) (List.ofFn r₂))) =
      (W.toFinite k f).rerandTwice ((W.toFinite k f).garble () r).circuit r₁ r₂ := by
  have he := BitString.ofFn_ofList
    (rc.explainRerand_length k f (List.ofFn r₁) (List.ofFn r₂) List.length_ofFn List.length_ofFn)
  -- Compare the rerandomized circuits first, then the composed wire permutations.
  refine RerandomizableGarbling.Rerandomized.ext (Subtype.ext ?_) (funext fun i => Subtype.ext ?_)
  · dsimp only [toFinite, RerandomizableGarbling.rerandTwice]
    rw [he, rc.rerand_explainRerand_circuit k f (List.ofFn r) (List.ofFn r₁) (List.ofFn r₂)
      List.length_ofFn List.length_ofFn List.length_ofFn]
  · have hperm := rc.rerand_explainRerand_perm k f (List.ofFn r) (List.ofFn r₁) (List.ofFn r₂)
      List.length_ofFn List.length_ofFn List.length_ofFn
    have hgc := W.validGC_gb_ofFn k f r
    have hl0 : (W.rerand k (W.gb k f (List.ofFn r)).1
        (rc.explainRerand k f (List.ofFn r₁) (List.ofFn r₂))).2.length = W.inLen f :=
      W.perm_length_rerand k f _ _ hgc
        (rc.explainRerand_length k f (List.ofFn r₁) (List.ofFn r₂)
          List.length_ofFn List.length_ofFn)
    have hrer : (W.rerand k (W.gb k f (List.ofFn r)).1 (List.ofFn (BitString.ofList
        (W.rerandCoinLen k f) (rc.explainRerand k f (List.ofFn r₁) (List.ofFn r₂))))).2 =
        (W.rerand k (W.gb k f (List.ofFn r)).1
          (rc.explainRerand k f (List.ofFn r₁) (List.ofFn r₂))).2 :=
      congrArg Prod.snd (congrArg (W.rerand k (W.gb k f (List.ofFn r)).1) he)
    have h1 := List.getElem_of_eq hrer (i := i.val)
      (Nat.lt_of_lt_of_eq i.isLt (W.perm_length_rerand_ofFn k f hgc _).symm)
    have h2 := List.getElem_of_eq hperm (i := i.val) (Nat.lt_of_lt_of_eq i.isLt hl0.symm)
    simp only [List.getElem_map, List.getElem_zip] at h2
    dsimp only [toFinite, RerandomizableGarbling.rerandTwice]
    exact h1.trans h2

/-- Project word-level randomness composition `rc` onto the finite slice `W.toFinite k f`. -/
def toFiniteRC (rc : W.RandomnessComposition) (k : ℕ) (f : Fn) :
    (W.toFinite k f).RandomnessComposition where
  explainGb r r' := BitString.ofList (W.coinLen k f) (rc.explainGb k f (List.ofFn r) (List.ofFn r'))
  explainRerand r₁ r₂ :=
    BitString.ofList (W.rerandCoinLen k f) (rc.explainRerand k f (List.ofFn r₁) (List.ofFn r₂))
  garble_explainGb _ r r' := W.toFiniteRC_garble_explainGb rc k f r r'
  rerand_explainRerand _ r r₁ r₂ := W.toFiniteRC_rerand_explainRerand rc k f r r₁ r₂

/-- `toFiniteRC` projects `explainGb` through `List.ofFn` and `BitString.ofList`. -/
@[simp] theorem toFiniteRC_explainGb (rc : W.RandomnessComposition) (k : ℕ) (f : Fn)
    (r : BitString (W.coinLen k f)) (r' : BitString (W.rerandCoinLen k f)) :
    (W.toFiniteRC rc k f).explainGb r r' =
      BitString.ofList (W.coinLen k f) (rc.explainGb k f (List.ofFn r) (List.ofFn r')) := by
  rfl

/-- `toFiniteRC` projects `explainRerand` through `List.ofFn` and `BitString.ofList`. -/
@[simp] theorem toFiniteRC_explainRerand (rc : W.RandomnessComposition) (k : ℕ) (f : Fn)
    (r₁ r₂ : BitString (W.rerandCoinLen k f)) :
    (W.toFiniteRC rc k f).explainRerand r₁ r₂ =
      BitString.ofList (W.rerandCoinLen k f)
        (rc.explainRerand k f (List.ofFn r₁) (List.ofFn r₂)) := by
  rfl

private theorem bitString_bijective_of_inj {n : ℕ} (g : List Bool → List Bool)
    (hlen : ∀ w, w.length = n → (g w).length = n)
    (hinj : ∀ w₁ w₂, w₁.length = n → w₂.length = n → g w₁ = g w₂ → w₁ = w₂) :
    Function.Bijective (fun r : BitString n => BitString.ofList n (g (List.ofFn r))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h => ?_, rfl⟩
  have hof := BitString.ofList_injOn n (hlen (List.ofFn r₁) List.length_ofFn)
    (hlen (List.ofFn r₂) List.length_ofFn) h
  exact List.ofFn_injective (hinj _ _ List.length_ofFn List.length_ofFn hof)

private noncomputable def toFiniteInvRerand {rc : W.RandomnessComposition}
    (hinv : W.WordInvertible rc) (k : ℕ) (f : Fn) :
    BitString (W.rerandCoinLen k f) ≃ BitString (W.rerandCoinLen k f) :=
  Equiv.ofBijective
    (fun r' => BitString.ofList (W.rerandCoinLen k f) (hinv.invRerand k f (List.ofFn r')))
    (bitString_bijective_of_inj (hinv.invRerand k f)
      (hinv.invRerand_length k f) (hinv.invRerand_inj k f))

private theorem toFiniteInvertible_unexplainGb_explainGb {rc : W.RandomnessComposition}
    (hinv : W.WordInvertible rc) (k : ℕ) (f : Fn)
    (r : BitString (W.coinLen k f)) (r' : BitString (W.rerandCoinLen k f)) :
    BitString.ofList (W.coinLen k f)
        (hinv.unexplainGb k f (List.ofFn ((W.toFiniteRC rc k f).explainGb r r')) (List.ofFn r')) =
      r := by
  dsimp only [toFiniteRC, toFinite] at r r' ⊢
  rw [BitString.ofFn_ofList (rc.explainGb_length k f (List.ofFn r) (List.ofFn r')
      List.length_ofFn List.length_ofFn),
    hinv.unexplainGb_explainGb k f (List.ofFn r) (List.ofFn r') List.length_ofFn List.length_ofFn,
    BitString.ofList_ofFn]

private theorem toFiniteInvertible_explainGb_unexplainGb {rc : W.RandomnessComposition}
    (hinv : W.WordInvertible rc) (k : ℕ) (f : Fn)
    (r : BitString (W.coinLen k f)) (r' : BitString (W.rerandCoinLen k f)) :
    (W.toFiniteRC rc k f).explainGb
        (BitString.ofList (W.coinLen k f) (hinv.unexplainGb k f (List.ofFn r) (List.ofFn r'))) r' =
      r := by
  dsimp only [toFiniteRC, toFinite] at r r' ⊢
  rw [BitString.ofFn_ofList (hinv.unexplainGb_length k f (List.ofFn r) (List.ofFn r')
      List.length_ofFn List.length_ofFn),
    hinv.explainGb_unexplainGb k f (List.ofFn r) (List.ofFn r') List.length_ofFn List.length_ofFn,
    BitString.ofList_ofFn]

private theorem toFiniteInvertible_rerand_invRerand {rc : W.RandomnessComposition}
    (hinv : W.WordInvertible rc) (k : ℕ) (f : Fn)
    (gc : (W.toFinite k f).GC) (r' : BitString (W.rerandCoinLen k f)) :
    ((W.toFinite k f).rerand ((W.toFinite k f).rerand gc r').circuit
        (W.toFiniteInvRerand hinv k f r')).circuit = gc := by
  apply Subtype.ext
  dsimp only [toFinite, toFiniteInvRerand, Equiv.ofBijective_apply] at gc r' ⊢
  rw [BitString.ofFn_ofList (hinv.invRerand_length k f (List.ofFn r') List.length_ofFn)]
  exact hinv.rerand_invRerand k f gc.val (List.ofFn r') gc.property List.length_ofFn

private theorem toFiniteInvertible_act_invRerand {rc : W.RandomnessComposition}
    (hinv : W.WordInvertible rc) (k : ℕ) (f : Fn)
    (gc : (W.toFinite k f).GC) (r' : BitString (W.rerandCoinLen k f))
    (i : Fin (W.inLen f)) (L : (W.toFinite k f).Label) :
    (W.toFinite k f).act
        (((W.toFinite k f).rerand ((W.toFinite k f).rerand gc r').circuit
          (W.toFiniteInvRerand hinv k f r')).perm i)
        ((W.toFinite k f).act (((W.toFinite k f).rerand gc r').perm i) L) = L := by
  apply Subtype.ext
  dsimp only [toFinite] at gc r' L ⊢
  have hc₂ : List.ofFn (W.toFiniteInvRerand hinv k f r') = hinv.invRerand k f (List.ofFn r') :=
    BitString.ofFn_ofList (hinv.invRerand_length k f (List.ofFn r') List.length_ofFn)
  have hq₂ := congrArg (fun c => (W.rerand k (W.rerand k gc.val (List.ofFn r')).1 c).2) hc₂
  have hgc₁ := W.validGC_rerand k f gc.val (List.ofFn r') gc.property List.length_ofFn
  have hperm₂ := List.getElem_of_eq hq₂ (i := i.val)
    (Nat.lt_of_lt_of_eq i.isLt (W.perm_length_rerand_ofFn k f hgc₁ _).symm)
  have hbase := hinv.act_invRerand k f gc.val (List.ofFn r') i L.val
    gc.property List.length_ofFn L.property
  dsimp only at hbase
  exact (congrArg (fun π => W.act k π _) hperm₂).trans hbase

/-- Project word-level inverse data `hinv` onto the finite slice `W.toFinite k f`. -/
noncomputable def toFiniteInvertible {rc : W.RandomnessComposition}
    (hinv : W.WordInvertible rc) (k : ℕ) (f : Fn) : (W.toFiniteRC rc k f).Invertible where
  unexplainGb r r' :=
    BitString.ofList (W.coinLen k f) (hinv.unexplainGb k f (List.ofFn r) (List.ofFn r'))
  unexplainGb_explainGb := W.toFiniteInvertible_unexplainGb_explainGb hinv k f
  explainGb_unexplainGb := W.toFiniteInvertible_explainGb_unexplainGb hinv k f
  explainRerand_bijective r₂ :=
    bitString_bijective_of_inj (fun r₁ => rc.explainRerand k f r₁ (List.ofFn r₂))
      (fun r₁ hr₁ => rc.explainRerand_length k f r₁ (List.ofFn r₂) hr₁ List.length_ofFn)
      (fun r₁ r₁' hr₁ hr₁' => hinv.explainRerand_inj k f r₁ r₁' (List.ofFn r₂)
        hr₁ hr₁' List.length_ofFn)
  invRerand := W.toFiniteInvRerand hinv k f
  rerand_invRerand := W.toFiniteInvertible_rerand_invRerand hinv k f
  act_invRerand := W.toFiniteInvertible_act_invRerand hinv k f

/-- `toFiniteInvertible` projects `unexplainGb` through `List.ofFn` and `BitString.ofList`. -/
@[simp] theorem toFiniteInvertible_unexplainGb {rc : W.RandomnessComposition}
    (hinv : W.WordInvertible rc) (k : ℕ) (f : Fn)
    (r : BitString (W.coinLen k f)) (r' : BitString (W.rerandCoinLen k f)) :
    (W.toFiniteInvertible hinv k f).unexplainGb r r' =
      BitString.ofList (W.coinLen k f) (hinv.unexplainGb k f (List.ofFn r) (List.ofFn r')) := by
  rfl

/-- `toFiniteInvertible` projects `invRerand` through `List.ofFn` and `BitString.ofList`. -/
@[simp] theorem toFiniteInvertible_invRerand {rc : W.RandomnessComposition}
    (hinv : W.WordInvertible rc) (k : ℕ) (f : Fn)
    (r' : BitString (W.rerandCoinLen k f)) :
    (W.toFiniteInvertible hinv k f).invRerand r' =
      BitString.ofList (W.rerandCoinLen k f) (hinv.invRerand k f (List.ofFn r')) := by
  rfl

/-- Under randomness composition `rc`, word-level correctness implies rerandomization correctness
via `RerandomizableGarbling.rerandCorrect_of_correct`. -/
theorem rerandCorrect_of_correct (rc : W.RandomnessComposition) (hc : W.Correct) :
    W.RerandCorrect := by
  intro k f x r r' hx hr hr'
  -- Convert word-level inputs and coins to finite `BitString`s and invoke finite correctness.
  let xFin : Fin (W.inLen f) → Bool := BitString.ofList (W.inLen f) x
  let rFin : BitString (W.coinLen k f) := BitString.ofList (W.coinLen k f) r
  let r'Fin : BitString (W.rerandCoinLen k f) := BitString.ofList (W.rerandCoinLen k f) r'
  have hrc := RerandomizableGarbling.rerandCorrect_of_correct (W.toFiniteRC rc k f)
    (W.toFinite_correct hc k f) () xFin rFin r'Fin
  dsimp only [RerandomizableGarbling.evalGarbled, RerandomizableGarbling.rerandGarbled,
    RerandomizableGarbling.encode, RerandomizableGarbling.permEncoding, toFinite] at hrc
  have hrFin : List.ofFn rFin = r := BitString.ofFn_ofList hr
  have hr'Fin : List.ofFn r'Fin = r' := BitString.ofFn_ofList hr'
  have hxFin : List.ofFn xFin = x := BitString.ofFn_ofList hx
  have hlenl := W.labels_length_gb k f r hr
  have hlenp := W.perm_length_rerand k f (W.gb k f r).1 r' (W.validGC_gb k f r hr) hr'
  have hpe := W.permEncodingWords_eq_ofFn k (W.inLen f) (W.rerand k (W.gb k f r).1 r').2
    (W.gb k f r).2 hlenp hlenl
  have hlenpe : (W.permEncodingWords k (W.rerand k (W.gb k f r).1 r').2 (W.gb k f r).2).length =
      W.inLen f := by
    simp [permEncodingWords, hlenp, hlenl]
  have henc := encodeWords_ofFn_labels _ hlenpe xFin
  simp only [hrFin, hr'Fin, hxFin, apply_ite Subtype.val] at hrc henc ⊢
  rw [henc]
  convert hrc using 2
  simp [hpe]

/-! ### Word experiments -/

/-- The word-level rerandomization-privacy view sampler at parameter `k` and query `q`.
`b = true` yields the real rerandomized view; `b = false` yields the ideal view with independent
coins `r` and fresh garbling coins `s`. -/
@[expose] noncomputable def rerandWordView (k : ℕ) (q : Query Fn) (b : Bool) :
    ProbComp WordRerandView := do
  if b then
    let r ← BitString.sampleList (W.coinLen k q.fn)
    let r' ← BitString.sampleList (W.rerandCoinLen k q.fn)
    let g := W.gb k q.fn r
    let qr := W.rerand k g.1 r'
    return {
      coins := r
      circuit := qr.1
      input := W.permInputWords k qr.2 (encodeWords g.2 q.input) }
  else
    let r ← BitString.sampleList (W.coinLen k q.fn)
    let s ← BitString.sampleList (W.coinLen k q.fn)
    let g := W.gb k q.fn s
    return { coins := r, circuit := g.1, input := encodeWords g.2 q.input }

/-- The word-level explainable-garbling view sampler at parameter `k` and query `q`. -/
@[expose] noncomputable def explainGbWordView (rc : W.RandomnessComposition) (k : ℕ)
    (q : Query Fn) (b : Bool) : ProbComp WordExplainGbView := do
  if b then
    let r ← BitString.sampleList (W.coinLen k q.fn)
    let r' ← BitString.sampleList (W.rerandCoinLen k q.fn)
    let g := W.gb k q.fn r
    return {
      input := encodeWords g.2 q.input
      base := g.1
      candidate := (W.rerand k g.1 r').1
      coins := rc.explainGb k q.fn r r' }
  else
    let r ← BitString.sampleList (W.coinLen k q.fn)
    let s ← BitString.sampleList (W.coinLen k q.fn)
    let g := W.gb k q.fn r
    return {
      input := encodeWords g.2 q.input
      base := g.1
      candidate := (W.gb k q.fn s).1
      coins := s }

/-- The word-level explainable-rerandomization view sampler at parameter `k` and query `q`. -/
@[expose] noncomputable def explainRerandWordView (rc : W.RandomnessComposition) (k : ℕ)
    (q : Query Fn) (b : Bool) : ProbComp WordExplainRerandView := do
  if b then
    let r ← BitString.sampleList (W.coinLen k q.fn)
    let r₁ ← BitString.sampleList (W.rerandCoinLen k q.fn)
    let r₂ ← BitString.sampleList (W.rerandCoinLen k q.fn)
    let g := W.gb k q.fn r
    let qr := W.rerand k g.1 r₁
    return {
      base := g.1
      input := W.permInputWords k qr.2 (encodeWords g.2 q.input)
      rerandomized := qr.1
      candidate := (W.rerand k qr.1 r₂).1
      coins := rc.explainRerand k q.fn r₁ r₂ }
  else
    let r ← BitString.sampleList (W.coinLen k q.fn)
    let r₁ ← BitString.sampleList (W.rerandCoinLen k q.fn)
    let s ← BitString.sampleList (W.rerandCoinLen k q.fn)
    let g := W.gb k q.fn r
    let qr := W.rerand k g.1 r₁
    return {
      base := g.1
      input := W.permInputWords k qr.2 (encodeWords g.2 q.input)
      rerandomized := qr.1
      candidate := (W.rerand k g.1 s).1
      coins := s }

/-- The word-level two-stage rerandomization-privacy experiment. -/
@[expose] noncomputable def rerandWordExperiment (k : ℕ)
    (A : TwoStage Unit (Query Fn) (Option WordRerandView) Bool σ) (b : Bool) : Experiment := do
  let (q, st) ← A.choose ()
  if q.input.length = W.inLen q.fn then
    let view ← W.rerandWordView k q b
    A.guess st (some view)
  else
    A.guess st none

/-- The word-level two-stage explainable-garbling experiment. -/
@[expose] noncomputable def explainGbWordExperiment (rc : W.RandomnessComposition) (k : ℕ)
    (A : TwoStage Unit (Query Fn) (Option WordExplainGbView) Bool σ) (b : Bool) : Experiment := do
  let (q, st) ← A.choose ()
  if q.input.length = W.inLen q.fn then
    let view ← W.explainGbWordView rc k q b
    A.guess st (some view)
  else
    A.guess st none

/-- The word-level two-stage explainable-rerandomization experiment. -/
@[expose] noncomputable def explainRerandWordExperiment (rc : W.RandomnessComposition) (k : ℕ)
    (A : TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) (b : Bool) :
    Experiment := do
  let (q, st) ← A.choose ()
  if q.input.length = W.inLen q.fn then
    let view ← W.explainRerandWordView rc k q b
    A.guess st (some view)
  else
    A.guess st none

/-! ### Uniform strict-PPT word reductions -/

/-- Word-level reduction from explainable garbling to rerandomization privacy, mirroring
`RerandomizableGarbling.explainGbReduction`. -/
@[expose] noncomputable def explainGbReductionWord
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainGbView) Bool σ) :
    ℕ → TwoStage Unit (Query Fn) (Option WordRerandView) Bool (RerandReductionState Fn σ) :=
  fun k =>
    { choose := fun _ => do
        let (q, st) ← (D k).choose ()
        pure (q, ⟨st, q⟩)
      guess := fun s optView =>
        optView.elim ((D k).guess s.state none) fun v =>
          (D k).guess s.state (some {
            input := v.input
            base := v.circuit
            candidate := (W.gb k s.query.fn v.coins).1
            coins := v.coins }) }

/-- First word-level reduction from explainable rerandomization to rerandomization privacy,
mirroring `RerandomizableGarbling.explainRerandReductionLeft`. -/
@[expose] noncomputable def explainRerandReductionLeftWord
    (unexplainGb : ℕ → Fn → List Bool → List Bool → List Bool)
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) :
    ℕ → TwoStage Unit (Query Fn) (Option WordRerandView) Bool (RerandReductionState Fn σ) :=
  fun k =>
    { choose := fun _ => do
        let (q, st) ← (D k).choose ()
        pure (q, ⟨st, q⟩)
      guess := fun s optView =>
        optView.elim ((D k).guess s.state none) fun v => do
          let coins ← BitString.sampleList (W.rerandCoinLen k s.query.fn)
          let base := (W.gb k s.query.fn (unexplainGb k s.query.fn v.coins coins)).1
          (D k).guess s.state (some {
            base := base
            input := v.input
            rerandomized := v.circuit
            candidate := (W.rerand k base coins).1
            coins := coins }) }

/-- Second word-level reduction from explainable rerandomization to rerandomization privacy,
mirroring `RerandomizableGarbling.explainRerandReductionRight`. -/
@[expose] noncomputable def explainRerandReductionRightWord
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) :
    ℕ → TwoStage Unit (Query Fn) (Option WordRerandView) Bool (RerandReductionState Fn σ) :=
  fun k =>
    { choose := fun _ => do
        let (q, st) ← (D k).choose ()
        pure (q, ⟨st, q⟩)
      guess := fun s optView =>
        optView.elim ((D k).guess s.state none) fun v => do
          let coins ← BitString.sampleList (W.rerandCoinLen k s.query.fn)
          let base := (W.gb k s.query.fn v.coins).1
          (D k).guess s.state (some {
            base := base
            input := v.input
            rerandomized := v.circuit
            candidate := (W.rerand k base coins).1
            coins := coins }) }

/-! ### Uniform strict-PPT certificates -/

section PPTCertificates

variable {encFn : Fn ↪ List Bool} {encσ : σ ↪ List Bool}

/-- **PPT certificate for `explainGbReductionWord`.** When `W` is efficient and `D` is uniform
strict two-stage PPT, `W.explainGbReductionWord D` is uniform strict two-stage PPT. -/
theorem isPPT_explainGbReductionWord
    {D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainGbView) Bool σ}
    (heff : W.IsEfficient encFn)
    (hD : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordExplainGbView)
      encBool encσ D) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordRerandView)
      encBool (encRerandReductionState Fn σ encFn encσ) (W.explainGbReductionWord D) where
  choose := by realize_ppt [explainGbReductionWord]
  guess := by realize_ppt [explainGbReductionWord]

/-- **PPT certificate for `explainRerandReductionLeftWord`.** When `W` is efficient,
`unexplainGb` is polynomial-time computable, and `D` is uniform strict two-stage PPT,
`W.explainRerandReductionLeftWord unexplainGb D` is uniform strict two-stage PPT. -/
theorem isPPT_explainRerandReductionLeftWord
    {unexplainGb : ℕ → Fn → List Bool → List Bool → List Bool}
    {D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ}
    (heff : W.IsEfficient encFn)
    (hunexplain : ComputableInPolyTime
      (fun p : ℕ × Fn × List Bool × List Bool => unexplainGb p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encParamFnBitsPair encFn) encBits)
    (hD : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordExplainRerandView)
      encBool encσ D) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordRerandView)
      encBool (encRerandReductionState Fn σ encFn encσ)
      (W.explainRerandReductionLeftWord unexplainGb D) where
  choose := by realize_ppt [explainRerandReductionLeftWord]
  guess := by realize_ppt [explainRerandReductionLeftWord]

/-- **PPT certificate for `explainRerandReductionRightWord`.** When `W` is efficient and `D` is
uniform strict two-stage PPT, `W.explainRerandReductionRightWord D` is uniform strict two-stage
PPT. -/
theorem isPPT_explainRerandReductionRightWord
    {D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ}
    (heff : W.IsEfficient encFn)
    (hD : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordExplainRerandView)
      encBool encσ D) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordRerandView)
      encBool (encRerandReductionState Fn σ encFn encσ)
      (W.explainRerandReductionRightWord D) where
  choose := by realize_ppt [explainRerandReductionRightWord]
  guess := by realize_ppt [explainRerandReductionRightWord]

end PPTCertificates

/-! ### Bridges to `RerandomizableGarbling` -/

/-- Project a finite `RerandView` onto a `WordRerandView`. -/
@[expose] def toWordRerandView {k : ℕ} {f : Fn} (v : (W.toFinite k f).RerandView) :
    WordRerandView :=
  { coins := List.ofFn v.coins
    circuit := v.circuit.val
    input := List.ofFn fun i => (v.input i).val }

/-- Project a finite `ExplainGbView` onto a `WordExplainGbView`. -/
@[expose] def toWordExplainGbView {k : ℕ} {f : Fn} (v : (W.toFinite k f).ExplainGbView) :
    WordExplainGbView :=
  { input := List.ofFn fun i => (v.input i).val
    base := v.base.val
    candidate := v.candidate.val
    coins := List.ofFn v.coins }

/-- Project a finite `ExplainRerandView` onto a `WordExplainRerandView`. -/
@[expose] def toWordExplainRerandView {k : ℕ} {f : Fn} (v : (W.toFinite k f).ExplainRerandView) :
    WordExplainRerandView :=
  { base := v.base.val
    input := List.ofFn fun i => (v.input i).val
    rerandomized := v.rerandomized.val
    candidate := v.candidate.val
    coins := List.ofFn v.coins }

private theorem encodeWords_gb_ofFn (k : ℕ) (f : Fn) (r : BitString (W.coinLen k f))
    (x : List Bool) (hx : x.length = W.inLen f) :
    encodeWords (W.gb k f (List.ofFn r)).2 x =
      List.ofFn fun i : Fin (W.inLen f) =>
        ((W.toFinite k f).encode ((W.toFinite k f).garble () r).labels
          (BitString.ofList (W.inLen f) x) i).val := by
  have henc := encodeWords_ofFn_labels _ (W.labels_length_gb_ofFn k f r)
    (BitString.ofList (W.inLen f) x)
  rw [BitString.ofFn_ofList hx] at henc
  rw [henc]
  refine congrArg List.ofFn (funext fun i => ?_)
  dsimp only [RerandomizableGarbling.encode, toFinite]
  split_ifs <;> rfl

private theorem permInputWords_encodeWords_gb_ofFn (k : ℕ) (f : Fn)
    (r : BitString (W.coinLen k f)) (r' : BitString (W.rerandCoinLen k f))
    (x : List Bool) (hx : x.length = W.inLen f) :
    W.permInputWords k (W.rerand k (W.gb k f (List.ofFn r)).1 (List.ofFn r')).2
        (encodeWords (W.gb k f (List.ofFn r)).2 x) =
      List.ofFn fun i : Fin (W.inLen f) =>
        ((W.toFinite k f).permInput
          ((W.toFinite k f).rerand ((W.toFinite k f).garble () r).circuit r').perm
          ((W.toFinite k f).encode ((W.toFinite k f).garble () r).labels
            (BitString.ofList (W.inLen f) x)) i).val := by
  have hp := W.perm_length_rerand_ofFn k f (W.validGC_gb_ofFn k f r) r'
  rw [W.encodeWords_gb_ofFn k f r x hx,
    W.permInputWords_eq_ofFn k (W.inLen f) _ _ hp List.length_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [List.getElem_ofFn]
  rfl

private theorem rerandWordView_eq_map (k : ℕ) (q : Query Fn) (hx : q.input.length = W.inLen q.fn)
    (b : Bool) :
    ProbComp.eval (W.rerandWordView k q b) =
      (ProbComp.eval (if b then
          (W.toFinite k q.fn).rerandRealView () (BitString.ofList (W.inLen q.fn) q.input)
        else
          (W.toFinite k q.fn).rerandIdealView () (BitString.ofList (W.inLen q.fn) q.input))).map
        W.toWordRerandView := by
  cases b with
  | true =>
    dsimp only [rerandWordView, RerandomizableGarbling.rerandRealView]
    simp only [↓reduceIte, pmf_norm, BitString.eval_sampleList, BitString.uniformList,
      ProbComp.eval_uniform]
    refine congrArg _ (funext fun r => congrArg _ (funext fun r' => congrArg PMF.pure ?_))
    exact WordRerandView.ext rfl rfl (W.permInputWords_encodeWords_gb_ofFn k q.fn r r' q.input hx)
  | false =>
    dsimp only [rerandWordView, RerandomizableGarbling.rerandIdealView]
    simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList,
      BitString.uniformList, ProbComp.eval_uniform]
    refine congrArg _ (funext fun r => congrArg _ (funext fun s => congrArg PMF.pure ?_))
    exact WordRerandView.ext rfl rfl (W.encodeWords_gb_ofFn k q.fn s q.input hx)

private theorem explainGbWordView_eq_map (rc : W.RandomnessComposition) (k : ℕ) (q : Query Fn)
    (hx : q.input.length = W.inLen q.fn) (b : Bool) :
    ProbComp.eval (W.explainGbWordView rc k q b) =
      (ProbComp.eval (if b then
          (W.toFinite k q.fn).explainGbRealView (W.toFiniteRC rc k q.fn) ()
            (BitString.ofList (W.inLen q.fn) q.input)
        else
          (W.toFinite k q.fn).explainGbIdealView ()
            (BitString.ofList (W.inLen q.fn) q.input))).map
        W.toWordExplainGbView := by
  cases b with
  | true =>
    dsimp only [explainGbWordView, RerandomizableGarbling.explainGbRealView,
      RerandomizableGarbling.explainGbFixedRealView]
    simp only [↓reduceIte, pmf_norm, BitString.eval_sampleList, BitString.uniformList,
      ProbComp.eval_uniform]
    refine congrArg _ (funext fun r => congrArg _ (funext fun r' => congrArg PMF.pure ?_))
    have hec := BitString.ofFn_ofList (rc.explainGb_length k q.fn (List.ofFn r) (List.ofFn r')
      List.length_ofFn List.length_ofFn)
    exact WordExplainGbView.ext (W.encodeWords_gb_ofFn k q.fn r q.input hx) rfl rfl hec.symm
  | false =>
    dsimp only [explainGbWordView, RerandomizableGarbling.explainGbIdealView,
      RerandomizableGarbling.explainGbFixedIdealView]
    simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList,
      BitString.uniformList, ProbComp.eval_uniform]
    refine congrArg _ (funext fun r => congrArg _ (funext fun s => congrArg PMF.pure ?_))
    exact WordExplainGbView.ext (W.encodeWords_gb_ofFn k q.fn r q.input hx) rfl rfl rfl

private theorem explainRerandWordView_eq_map (rc : W.RandomnessComposition) (k : ℕ) (q : Query Fn)
    (hx : q.input.length = W.inLen q.fn) (b : Bool) :
    ProbComp.eval (W.explainRerandWordView rc k q b) =
      (ProbComp.eval (if b then
          (W.toFinite k q.fn).explainRerandRealView (W.toFiniteRC rc k q.fn) ()
            (BitString.ofList (W.inLen q.fn) q.input)
        else
          (W.toFinite k q.fn).explainRerandIdealView ()
            (BitString.ofList (W.inLen q.fn) q.input))).map
        W.toWordExplainRerandView := by
  cases b with
  | true =>
    dsimp only [explainRerandWordView, RerandomizableGarbling.explainRerandRealView,
      RerandomizableGarbling.explainRerandFixedRealView]
    simp only [↓reduceIte, pmf_norm, BitString.eval_sampleList, BitString.uniformList,
      ProbComp.eval_uniform]
    refine congrArg _ (funext fun r => congrArg _ (funext fun r₁ =>
      congrArg _ (funext fun r₂ => congrArg PMF.pure ?_)))
    have hec := BitString.ofFn_ofList (rc.explainRerand_length k q.fn (List.ofFn r₁) (List.ofFn r₂)
      List.length_ofFn List.length_ofFn)
    exact WordExplainRerandView.ext rfl
      (W.permInputWords_encodeWords_gb_ofFn k q.fn r r₁ q.input hx) rfl rfl hec.symm
  | false =>
    dsimp only [explainRerandWordView, RerandomizableGarbling.explainRerandIdealView,
      RerandomizableGarbling.explainRerandFixedIdealView]
    simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList,
      BitString.uniformList, ProbComp.eval_uniform]
    refine congrArg _ (funext fun r => congrArg _ (funext fun r₁ =>
      congrArg _ (funext fun s => congrArg PMF.pure ?_)))
    exact WordExplainRerandView.ext rfl
      (W.permInputWords_encodeWords_gb_ofFn k q.fn r r₁ q.input hx) rfl rfl rfl

private theorem eval_rerandWordExperiment_of_onSome {V : Type} (k : ℕ)
    (D : TwoStage Unit (Query Fn) (Option V) Bool σ) (b : Bool)
    (onSome : RerandReductionState Fn σ → WordRerandView → ProbComp Bool)
    (R : (p : Query Fn × σ) → (W.toFinite k p.1.fn).RerandView → ProbComp Bool)
    (hR : ∀ p, p.1.input.length = W.inLen p.1.fn → ∀ v,
      ProbComp.eval (onSome ⟨p.2, p.1⟩ (W.toWordRerandView v)) = ProbComp.eval (R p v)) :
    ProbComp.eval (W.rerandWordExperiment k
        { choose := fun _ => do
            let (q, st) ← D.choose ()
            pure (q, ⟨st, q⟩)
          guess := fun s opt => opt.elim (D.guess s.state none) (onSome s) } b) =
      (ProbComp.eval (D.choose ())).bind fun p =>
        if p.1.input.length = W.inLen p.1.fn then
          if b then
            ProbComp.eval ((W.toFinite k p.1.fn).rerandRealExperiment ()
              (BitString.ofList (W.inLen p.1.fn) p.1.input) (R p))
          else
            ProbComp.eval ((W.toFinite k p.1.fn).rerandIdealExperiment ()
              (BitString.ofList (W.inLen p.1.fn) p.1.input) (R p))
        else ProbComp.eval (D.guess p.2 none) := by
  dsimp only [rerandWordExperiment]
  simp only [ProbComp.eval_bind, bind_assoc, pure_bind]
  refine congrArg _ (funext fun p => ?_)
  by_cases hv : p.1.input.length = W.inLen p.1.fn
  · cases b <;>
      simp [hv, RerandomizableGarbling.rerandRealExperiment,
        RerandomizableGarbling.rerandIdealExperiment, W.rerandWordView_eq_map k p.1 hv,
        Function.comp_def, hR p hv]
  · simp [hv]

/-- Equality bridging `explainGbReductionWord` to `RerandomizableGarbling.explainGbReduction`
across both the real (`b = true`) and ideal (`b = false`) rerandomization-privacy experiments. -/
theorem eval_rerandWordExperiment_explainGbReductionWord
    (k : ℕ) (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainGbView) Bool σ) (b : Bool) :
    ProbComp.eval (W.rerandWordExperiment k (W.explainGbReductionWord D k) b) =
      (ProbComp.eval ((D k).choose ())).bind fun p =>
        if p.1.input.length = W.inLen p.1.fn then
          if b then
            ProbComp.eval ((W.toFinite k p.1.fn).rerandRealExperiment ()
              (BitString.ofList (W.inLen p.1.fn) p.1.input)
              ((W.toFinite k p.1.fn).explainGbReduction () fun view =>
                (D k).guess p.2 (some (W.toWordExplainGbView view))))
          else
            ProbComp.eval ((W.toFinite k p.1.fn).rerandIdealExperiment ()
              (BitString.ofList (W.inLen p.1.fn) p.1.input)
              ((W.toFinite k p.1.fn).explainGbReduction () fun view =>
                (D k).guess p.2 (some (W.toWordExplainGbView view))))
        else ProbComp.eval ((D k).guess p.2 none) :=
  W.eval_rerandWordExperiment_of_onSome k (D k) b _ _ fun _ _ _ => rfl

private theorem eval_explainRerandReductionLeft_eq (rc : W.RandomnessComposition)
    (hinv : W.WordInvertible rc) (k : ℕ) (f : Fn)
    (D : WordExplainRerandView → ProbComp Bool) (v : (W.toFinite k f).RerandView) :
    ProbComp.eval (do
        let coins ← BitString.sampleList (W.rerandCoinLen k f)
        let base := (W.gb k f (hinv.unexplainGb k f (W.toWordRerandView v).coins coins)).1
        D {
          base := base
          input := (W.toWordRerandView v).input
          rerandomized := (W.toWordRerandView v).circuit
          candidate := (W.rerand k base coins).1
          coins := coins }) =
      ProbComp.eval ((W.toFinite k f).explainRerandReductionLeft
        (W.toFiniteInvertible hinv k f) () (fun view => D (W.toWordExplainRerandView view)) v) := by
  dsimp only [RerandomizableGarbling.explainRerandReductionLeft,
    toWordRerandView, toWordExplainRerandView, toFinite, toFiniteInvertible]
  simp only [pmf_norm, BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform]
  refine congrArg _ (funext fun s => ?_)
  rw [BitString.ofFn_ofList (hinv.unexplainGb_length k f (List.ofFn v.coins)
    (List.ofFn s) List.length_ofFn List.length_ofFn)]

private theorem eval_explainRerandReductionRight_eq (k : ℕ) (f : Fn)
    (D : WordExplainRerandView → ProbComp Bool) (v : (W.toFinite k f).RerandView) :
    ProbComp.eval (do
        let coins ← BitString.sampleList (W.rerandCoinLen k f)
        let base := (W.gb k f (W.toWordRerandView v).coins).1
        D {
          base := base
          input := (W.toWordRerandView v).input
          rerandomized := (W.toWordRerandView v).circuit
          candidate := (W.rerand k base coins).1
          coins := coins }) =
      ProbComp.eval ((W.toFinite k f).explainRerandReductionRight () (fun view =>
        D (W.toWordExplainRerandView view)) v) := by
  dsimp only [RerandomizableGarbling.explainRerandReductionRight,
    toWordRerandView, toWordExplainRerandView, toFinite]
  simp only [pmf_norm, BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform]

private theorem toWordRerandView_injective {k : ℕ} {f : Fn} :
    Function.Injective (W.toWordRerandView (k := k) (f := f)) := by
  rintro ⟨c₁, g₁, i₁⟩ ⟨c₂, g₂, i₂⟩ h
  simp only [toWordRerandView, WordRerandView.mk.injEq] at h
  obtain ⟨hc, hg, hi⟩ := h
  have hc' : c₁ = c₂ := List.ofFn_injective hc
  have hg' : g₁ = g₂ := Subtype.ext hg
  have hi' : i₁ = i₂ := funext fun j => Subtype.ext (congrFun (List.ofFn_injective hi) j)
  subst hc' hg' hi'
  rfl

/-- Encoding of a finite rerandomization-privacy slice input `(k, f, st)` paired with a typed
`(W.toFinite k f).RerandView`, obtained by projecting the view through `toWordRerandView`. -/
@[expose] def encFiniteRerandView (encFn : Fn ↪ List Bool) (encσ : σ ↪ List Bool) :
    (Σ (k : ℕ) (f : Fn), σ × (W.toFinite k f).RerandView) ↪ List Bool :=
  ⟨fun ⟨k, f, st, v⟩ =>
      encProd encUnary (encProd encFn (encProd encσ encWordRerandView))
        (k, f, st, W.toWordRerandView v), by
    rintro ⟨k₁, f₁, st₁, v₁⟩ ⟨k₂, f₂, st₂, v₂⟩ h
    have h' := (encProd _ _).injective h
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl, hv⟩
    have hv' := W.toWordRerandView_injective hv
    subst hv'
    rfl⟩

/-- **PPT certificate for `RerandomizableGarbling.explainGbReduction` on finite slices.** When `W`
is efficient and the single-stage distinguisher `D` is uniform strict PPT, the single-instance
reduction `(W.toFinite k f).explainGbReduction` is uniform strict PPT on valid finite slice
views. -/
theorem isPPTOn_explainGbReduction {encFn : Fn ↪ List Bool} {encσ : σ ↪ List Bool}
    {D : ℕ → σ → WordExplainGbView → ProbComp Bool}
    (heff : W.IsEfficient encFn)
    (hD : IsPPTOn (encProd encUnary (encProd encσ encWordExplainGbView)) encBool
      (fun p => D p.1 p.2.1 p.2.2)) :
    IsPPTOn (W.encFiniteRerandView encFn encσ) encBool
      (fun ⟨k, f, st, v⟩ => (W.toFinite k f).explainGbReduction ()
        (fun view => D k st (W.toWordExplainGbView view)) v) :=
  (by realize_ppt :
      IsPPTOn (encProd encUnary (encProd encFn (encProd encσ encWordRerandView))) encBool
        (fun p : ℕ × Fn × σ × WordRerandView =>
          D p.1 p.2.2.1 {
            input := p.2.2.2.input
            base := p.2.2.2.circuit
            candidate := (W.gb p.1 p.2.1 p.2.2.2.coins).1
            coins := p.2.2.2.coins })).congr_enc
    (fun ⟨k, f, st, v⟩ => (k, f, st, W.toWordRerandView v))
    (fun _ => rfl) (fun _ => rfl)

/-- **PPT certificate for `RerandomizableGarbling.explainRerandReductionLeft` on finite slices.**
When `W` is efficient, `hinv.unexplainGb` is polynomial-time computable, and the single-stage
distinguisher `D` is uniform strict PPT, `(W.toFinite k f).explainRerandReductionLeft` is uniform
strict PPT on valid finite slice views. -/
theorem isPPTOn_explainRerandReductionLeft {encFn : Fn ↪ List Bool} {encσ : σ ↪ List Bool}
    (rc : W.RandomnessComposition) (hinv : W.WordInvertible rc)
    {D : ℕ → σ → WordExplainRerandView → ProbComp Bool}
    (heff : W.IsEfficient encFn)
    (hunexplain : ComputableInPolyTime
      (fun ⟨k, f, r₁, r₂⟩ => hinv.unexplainGb k f r₁ r₂)
      (encParamFnBitsPair encFn) encBits)
    (hD : IsPPTOn (encProd encUnary (encProd encσ encWordExplainRerandView)) encBool
      (fun p => D p.1 p.2.1 p.2.2)) :
    IsPPTOn (W.encFiniteRerandView encFn encσ) encBool
      (fun ⟨k, f, st, v⟩ => (W.toFinite k f).explainRerandReductionLeft
        (W.toFiniteInvertible hinv k f) ()
        (fun view => D k st (W.toWordExplainRerandView view)) v) :=
  (by realize_ppt :
      IsPPTOn (encProd encUnary (encProd encFn (encProd encσ encWordRerandView))) encBool
        (fun p : ℕ × Fn × σ × WordRerandView => do
          let coins ← BitString.sampleList (W.rerandCoinLen p.1 p.2.1)
          let base := (W.gb p.1 p.2.1 (hinv.unexplainGb p.1 p.2.1 p.2.2.2.coins coins)).1
          D p.1 p.2.2.1 {
            base := base
            input := p.2.2.2.input
            rerandomized := p.2.2.2.circuit
            candidate := (W.rerand p.1 base coins).1
            coins := coins })).congr_enc
    (fun ⟨k, f, st, v⟩ => (k, f, st, W.toWordRerandView v))
    (fun _ => rfl)
    (fun ⟨k, f, st, v⟩ => congrArg (PMF.map encBool)
      (W.eval_explainRerandReductionLeft_eq rc hinv k f (D k st) v).symm)

/-- **PPT certificate for `RerandomizableGarbling.explainRerandReductionRight` on finite slices.**
When `W` is efficient and the single-stage distinguisher `D` is uniform strict PPT,
`(W.toFinite k f).explainRerandReductionRight` is uniform strict PPT on valid finite slice
views. -/
theorem isPPTOn_explainRerandReductionRight {encFn : Fn ↪ List Bool} {encσ : σ ↪ List Bool}
    {D : ℕ → σ → WordExplainRerandView → ProbComp Bool}
    (heff : W.IsEfficient encFn)
    (hD : IsPPTOn (encProd encUnary (encProd encσ encWordExplainRerandView)) encBool
      (fun p => D p.1 p.2.1 p.2.2)) :
    IsPPTOn (W.encFiniteRerandView encFn encσ) encBool
      (fun ⟨k, f, st, v⟩ => (W.toFinite k f).explainRerandReductionRight ()
        (fun view => D k st (W.toWordExplainRerandView view)) v) :=
  (by realize_ppt :
      IsPPTOn (encProd encUnary (encProd encFn (encProd encσ encWordRerandView))) encBool
        (fun p : ℕ × Fn × σ × WordRerandView => do
          let coins ← BitString.sampleList (W.rerandCoinLen p.1 p.2.1)
          let base := (W.gb p.1 p.2.1 p.2.2.2.coins).1
          D p.1 p.2.2.1 {
            base := base
            input := p.2.2.2.input
            rerandomized := p.2.2.2.circuit
            candidate := (W.rerand p.1 base coins).1
            coins := coins })).congr_enc
    (fun ⟨k, f, st, v⟩ => (k, f, st, W.toWordRerandView v))
    (fun _ => rfl)
    (fun ⟨k, f, st, v⟩ => congrArg (PMF.map encBool)
      (W.eval_explainRerandReductionRight_eq k f (D k st) v).symm)

/-- Equality bridging `explainRerandReductionLeftWord` to
`RerandomizableGarbling.explainRerandReductionLeft` across both the real (`b = true`) and ideal
(`b = false`) rerandomization-privacy experiments. -/
theorem eval_rerandWordExperiment_explainRerandReductionLeftWord
    (rc : W.RandomnessComposition) (hinv : W.WordInvertible rc) (k : ℕ)
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) (b : Bool) :
    ProbComp.eval
        (W.rerandWordExperiment k (W.explainRerandReductionLeftWord hinv.unexplainGb D k) b) =
      (ProbComp.eval ((D k).choose ())).bind fun p =>
        if p.1.input.length = W.inLen p.1.fn then
          if b then
            ProbComp.eval ((W.toFinite k p.1.fn).rerandRealExperiment ()
              (BitString.ofList (W.inLen p.1.fn) p.1.input)
              ((W.toFinite k p.1.fn).explainRerandReductionLeft
                (W.toFiniteInvertible hinv k p.1.fn) () fun view =>
                (D k).guess p.2 (some (W.toWordExplainRerandView view))))
          else
            ProbComp.eval ((W.toFinite k p.1.fn).rerandIdealExperiment ()
              (BitString.ofList (W.inLen p.1.fn) p.1.input)
              ((W.toFinite k p.1.fn).explainRerandReductionLeft
                (W.toFiniteInvertible hinv k p.1.fn) () fun view =>
                (D k).guess p.2 (some (W.toWordExplainRerandView view))))
        else ProbComp.eval ((D k).guess p.2 none) :=
  W.eval_rerandWordExperiment_of_onSome k (D k) b _ _ fun p _ v =>
    W.eval_explainRerandReductionLeft_eq rc hinv k p.1.fn
      (fun view => (D k).guess p.2 (some view)) v

/-- Equality bridging `explainRerandReductionRightWord` to
`RerandomizableGarbling.explainRerandReductionRight` across both the real (`b = true`) and ideal
(`b = false`) rerandomization-privacy experiments. -/
theorem eval_rerandWordExperiment_explainRerandReductionRightWord
    (k : ℕ) (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) (b : Bool) :
    ProbComp.eval (W.rerandWordExperiment k (W.explainRerandReductionRightWord D k) b) =
      (ProbComp.eval ((D k).choose ())).bind fun p =>
        if p.1.input.length = W.inLen p.1.fn then
          if b then
            ProbComp.eval ((W.toFinite k p.1.fn).rerandRealExperiment ()
              (BitString.ofList (W.inLen p.1.fn) p.1.input)
              ((W.toFinite k p.1.fn).explainRerandReductionRight () fun view =>
                (D k).guess p.2 (some (W.toWordExplainRerandView view))))
          else
            ProbComp.eval ((W.toFinite k p.1.fn).rerandIdealExperiment ()
              (BitString.ofList (W.inLen p.1.fn) p.1.input)
              ((W.toFinite k p.1.fn).explainRerandReductionRight () fun view =>
                (D k).guess p.2 (some (W.toWordExplainRerandView view))))
        else ProbComp.eval ((D k).guess p.2 none) :=
  W.eval_rerandWordExperiment_of_onSome k (D k) b _ _ fun p _ v =>
    W.eval_explainRerandReductionRight_eq k p.1.fn
      (fun view => (D k).guess p.2 (some view)) v

/-! ### Asymptotic explainability security from rerandomization privacy -/

private theorem eval_explainGbWordExperiment_eq_reduction
    (rc : W.RandomnessComposition) (hinv : W.WordInvertible rc) (k : ℕ)
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainGbView) Bool σ) (b : Bool) :
    ProbComp.eval (W.explainGbWordExperiment rc k (D k) b) =
      ProbComp.eval (W.rerandWordExperiment k (W.explainGbReductionWord D k) b) := by
  rw [W.eval_rerandWordExperiment_explainGbReductionWord k D b]
  simp only [explainGbWordExperiment, ProbComp.eval_bind]
  refine congrArg _ (funext fun p => ?_)
  by_cases hv : p.1.input.length = W.inLen p.1.fn
  · simp only [hv, ↓reduceIte]
    cases b
    · rw [ProbComp.eval_bind, W.explainGbWordView_eq_map rc k p.1 hv false]
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_map]
      exact (ProbComp.eval_bind _ _).symm.trans
        (RerandomizableGarbling.eval_explainGbIdealExperiment ()
          (BitString.ofList (W.inLen p.1.fn) p.1.input)
          (fun view => (D k).guess p.2 (some (W.toWordExplainGbView view))))
    · rw [ProbComp.eval_bind, W.explainGbWordView_eq_map rc k p.1 hv true]
      simp only [↓reduceIte, PMF.bind_map]
      exact (ProbComp.eval_bind _ _).symm.trans
        (RerandomizableGarbling.eval_explainGbRealExperiment (W.toFiniteRC rc k p.1.fn)
          (W.toFiniteInvertible hinv k p.1.fn) () (BitString.ofList (W.inLen p.1.fn) p.1.input)
          (fun view => (D k).guess p.2 (some (W.toWordExplainGbView view))))
  · simp [hv]

private theorem eval_explainRerandWordExperiment_true_eq_left
    (rc : W.RandomnessComposition) (hinv : W.WordInvertible rc)
    (hcomp : ∀ k f p q L, W.ValidPerm k f p → W.ValidPerm k f q → W.ValidLabel k f L →
      W.act k (W.comp k p q) L = W.act k q (W.act k p L))
    (k : ℕ) (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) :
    ProbComp.eval (W.explainRerandWordExperiment rc k (D k) true) =
      ProbComp.eval (W.rerandWordExperiment k
        (W.explainRerandReductionLeftWord hinv.unexplainGb D k) true) := by
  rw [W.eval_rerandWordExperiment_explainRerandReductionLeftWord rc hinv k D true]
  simp only [explainRerandWordExperiment, ProbComp.eval_bind, ↓reduceIte]
  refine congrArg _ (funext fun p => ?_)
  split_ifs with hv
  · rw [ProbComp.eval_bind, W.explainRerandWordView_eq_map rc k p.1 hv true]
    simp only [↓reduceIte, PMF.bind_map]
    exact (ProbComp.eval_bind _ _).symm.trans
      (RerandomizableGarbling.eval_explainRerandRealExperiment (W.toFiniteRC rc k p.1.fn)
        (W.toFiniteInvertible hinv k p.1.fn)
        (fun a b L =>
          Subtype.ext (hcomp k p.1.fn a.val b.val L.val a.property b.property L.property))
        () (BitString.ofList (W.inLen p.1.fn) p.1.input)
        (fun view => (D k).guess p.2 (some (W.toWordExplainRerandView view))))
  · rfl

private theorem eval_explainRerandWordExperiment_false_eq_right
    (rc : W.RandomnessComposition) (k : ℕ)
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) :
    ProbComp.eval (W.rerandWordExperiment k (W.explainRerandReductionRightWord D k) true) =
      ProbComp.eval (W.explainRerandWordExperiment rc k (D k) false) := by
  rw [W.eval_rerandWordExperiment_explainRerandReductionRightWord k D true]
  simp only [explainRerandWordExperiment, ProbComp.eval_bind, ↓reduceIte]
  refine congrArg _ (funext fun p => ?_)
  split_ifs with hv
  · rw [ProbComp.eval_bind, W.explainRerandWordView_eq_map rc k p.1 hv false]
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_map]
    exact (congrArg ProbComp.eval
      (RerandomizableGarbling.rerandRealExperiment_explainRerandReductionRight ()
        (BitString.ofList (W.inLen p.1.fn) p.1.input)
        (fun view => (D k).guess p.2 (some (W.toWordExplainRerandView view))))).trans
      (ProbComp.eval_bind _ _)
  · rfl

private theorem eval_rerandWordExperiment_right_false_eq_left_false
    (rc : W.RandomnessComposition) (hinv : W.WordInvertible rc) (k : ℕ)
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) :
    ProbComp.eval (W.rerandWordExperiment k (W.explainRerandReductionRightWord D k) false) =
      ProbComp.eval (W.rerandWordExperiment k
        (W.explainRerandReductionLeftWord hinv.unexplainGb D k) false) := by
  rw [W.eval_rerandWordExperiment_explainRerandReductionRightWord k D false,
    W.eval_rerandWordExperiment_explainRerandReductionLeftWord rc hinv k D false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine congrArg _ (funext fun p => ?_)
  split_ifs with hv
  · exact RerandomizableGarbling.eval_rerandIdealExperiment_explainRerandReductionRight
      (W.toFiniteRC rc k p.1.fn) (W.toFiniteInvertible hinv k p.1.fn)
      () (BitString.ofList (W.inLen p.1.fn) p.1.input)
      (fun view => (D k).guess p.2 (some (W.toWordExplainRerandView view)))
  · rfl

/-- **Asymptotic explainable garbling from rerandomization privacy.** For an efficient
word-level rerandomizable garbling family `W` with invertible randomness composition `(rc, hinv)`,
if `W` satisfies rerandomization privacy against every uniform strict two-stage PPT adversary,
then `W` satisfies explainable garbling against every uniform strict two-stage PPT adversary. -/
theorem explainGbSecure_of_rerandPrivacy
    (encFn : Fn ↪ List Bool) (rc : W.RandomnessComposition) (hinv : W.WordInvertible rc)
    (heff : W.IsEfficient encFn)
    (hRerand : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.Indistinguishable
        (fun A k => ProbComp.eval (W.rerandWordExperiment k (A k) true))
        (fun A k => ProbComp.eval (W.rerandWordExperiment k (A k) false))
        (TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordRerandView)
          encBool encσ)) :
    ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.Indistinguishable
        (fun A k => ProbComp.eval (W.explainGbWordExperiment rc k (A k) true))
        (fun A k => ProbComp.eval (W.explainGbWordExperiment rc k (A k) false))
        (TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordExplainGbView)
          encBool encσ) := by
  intro σ encσ D hD
  have hneg := hRerand (encRerandReductionState Fn σ encFn encσ) (W.explainGbReductionWord D)
    (W.isPPT_explainGbReductionWord heff hD)
  refine hneg.congr fun k => ?_
  simp only [Game.advantage, W.eval_explainGbWordExperiment_eq_reduction rc hinv k D]

/-- **Asymptotic explainable rerandomization from rerandomization privacy.** For an efficient
word-level rerandomizable garbling family `W` with invertible randomness composition `(rc, hinv)`
whose permutation action respects `comp` and whose `unexplainGb` runs in polynomial time,
rerandomization privacy against uniform strict two-stage PPT adversaries implies explainable
rerandomization against uniform strict two-stage PPT adversaries. -/
theorem explainRerandSecure_of_rerandPrivacy
    (encFn : Fn ↪ List Bool) (rc : W.RandomnessComposition) (hinv : W.WordInvertible rc)
    (heff : W.IsEfficient encFn)
    (hunexplain : ComputableInPolyTime
      (fun p : ℕ × Fn × List Bool × List Bool => hinv.unexplainGb p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encParamFnBitsPair encFn) encBits)
    (hcomp : ∀ k f p q L, W.ValidPerm k f p → W.ValidPerm k f q → W.ValidLabel k f L →
      W.act k (W.comp k p q) L = W.act k q (W.act k p L))
    (hRerand : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.Indistinguishable
        (fun A k => ProbComp.eval (W.rerandWordExperiment k (A k) true))
        (fun A k => ProbComp.eval (W.rerandWordExperiment k (A k) false))
        (TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordRerandView)
          encBool encσ)) :
    ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.Indistinguishable
        (fun A k => ProbComp.eval (W.explainRerandWordExperiment rc k (A k) true))
        (fun A k => ProbComp.eval (W.explainRerandWordExperiment rc k (A k) false))
        (TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordExplainRerandView)
          encBool encσ) := by
  intro σ encσ D hD
  have hL := hRerand (encRerandReductionState Fn σ encFn encσ)
    (W.explainRerandReductionLeftWord hinv.unexplainGb D)
    (W.isPPT_explainRerandReductionLeftWord heff hunexplain hD)
  have hR := hRerand (encRerandReductionState Fn σ encFn encσ)
    (W.explainRerandReductionRightWord D)
    (W.isPPT_explainRerandReductionRightWord heff hD)
  negligible using fun k => by
    dsimp only
    rewrite [W.eval_explainRerandWordExperiment_true_eq_left rc hinv hcomp k D,
      ← W.eval_explainRerandWordExperiment_false_eq_right rc k D]
    exact (Game.advantage_triangle _ (ProbComp.eval (W.rerandWordExperiment k
      (W.explainRerandReductionLeftWord hinv.unexplainGb D k) false)) _).trans
      (add_le_add le_rfl ((Game.advantage_comm _ _).trans (congrArg (Game.advantage _)
        (W.eval_rerandWordExperiment_right_false_eq_left_false rc hinv k D).symm)).le)

end WordRerandomizableGarbling

end Cslib.Crypto.Garbling
