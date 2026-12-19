/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game

import CslibFrontier.Languages.Probabilistic.Sharing

/-!
# Non-Adaptive Probing-Security Abstractions for Additive Masking

This module formalizes intermediate **non-adaptive, glitch-free, distribution-level (`PMF`)**
probing-security abstractions for additive masking gadgets of arbitrary masking order `d` (`d + 1`
shares) over a finite additive commutative group `F`. These definitions and implications are
intermediate non-adaptive steps rather than registered published adaptive or glitch-extended
endpoints (adaptive and hardware-glitch-extended extensions and endpoint registration are tracked
in `#18294`).

A secret `s : F` is encoded as a `(d + 1)`-tuple `x : Sharing F d := Fin (d + 1) → F` summing to
`s` (`decode x = ∑ i, x i`). Uniform additive encoding (`encodeSecret d s`) draws the first `d`
shares uniformly and determines the final share from the sum constraint, delegating to
`Cslib.ProbComp.completeShares`; any coalition of at most `d` shares is jointly uniform and
independent of `s` (`encodeSecret_map_restrict`).

Randomized unary and binary masking gadgets (`UnaryGadget`, `BinaryGadget`) emit an execution trace
`GadgetTrace F d Wire` pairing all probeable internal wires with the output sharing. Probing a
fixed, non-adaptive set of internal wires `O_int` and output shares `O_out` restricts the trace to a
`ProbeView`. Over this non-adaptive, glitch-free model we define four probing-security abstractions
motivated by the masking literature:

* **Non-adaptive `t`-probing security** (`IsTProbingSecure`, motivated by the probing model of
  Ishai, Sahai, and Wagner): on freshly encoded secrets, any `≤ t` non-adaptive probes have a
  distribution independent of the secret inputs.
* **Non-adaptive `t`-Non-Interference (`IsTNI`)** and **`t`-Strong Non-Interference (`IsTSNI`)**
  (motivated by Barthe et al.): any `|O_int| + |O_out| ≤ t` non-adaptive probes are exactly
  simulatable from at most `|O_int| + |O_out|` (respectively at most `|O_int|`) shares of each input
  sharing.
* **Non-adaptive `t`-Probe-Isolating Non-Interference (`IsTPINI`)** (motivated by Cassiers and
  Standaert): any `|O_int| + |O_out| ≤ t` non-adaptive probes are simulatable from input shares in
  `S ∪ O_out` for a single share-domain set `S` of size at most `|O_int|`.

All definitions are purely distribution-level (`PMF`) security properties for fixed probe sets
`(O_int, O_out)`; no machine execution, running-time, adaptive-probe, or hardware-glitch claim is
made here.

## Main definitions

* `Cslib.Crypto.Primitives.Masking.Sharing`, `Cslib.Crypto.Primitives.Masking.decode`,
  `Cslib.Crypto.Primitives.Masking.encodeSecret`: additive `(d + 1)`-sharings, decoding, and
  uniform secret encoding.
* `Cslib.Crypto.Primitives.Masking.GadgetTrace`, `Cslib.Crypto.Primitives.Masking.ProbeView`,
  `Cslib.Crypto.Primitives.Masking.UnaryGadget`, `Cslib.Crypto.Primitives.Masking.BinaryGadget`:
  randomized probing gadgets and probe observations.
* `Cslib.Crypto.Primitives.Masking.UnaryGadget.IsTProbingSecure`,
  `Cslib.Crypto.Primitives.Masking.UnaryGadget.IsTNI`,
  `Cslib.Crypto.Primitives.Masking.UnaryGadget.IsTSNI`,
  `Cslib.Crypto.Primitives.Masking.UnaryGadget.IsTPINI` (and binary counterparts): non-adaptive,
  glitch-free probing-security abstractions.
* `Cslib.Crypto.Primitives.Masking.idGadget`: deterministic identity gadget separating `t`-PINI
  (and `t`-NI) from `t`-SNI.

## Main results

* `Cslib.Crypto.Primitives.Masking.decode_encodeSecret`,
  `Cslib.Crypto.Primitives.Masking.encodeSecret_map_decode`,
  `Cslib.Crypto.Primitives.Masking.encodeSecret_map_restrict`: correctness and `d`-share uniformity
  of additive masking.
* `Cslib.Crypto.Primitives.Masking.UnaryGadget.IsTSNI.toIsTNI`,
  `Cslib.Crypto.Primitives.Masking.UnaryGadget.IsTSNI.toIsTPINI`,
  `Cslib.Crypto.Primitives.Masking.UnaryGadget.IsTPINI.toIsTNI`,
  `Cslib.Crypto.Primitives.Masking.BinaryGadget.IsTSNI.toIsTNI`,
  `Cslib.Crypto.Primitives.Masking.BinaryGadget.IsTPINI.toIsTNI`: non-adaptive hierarchy
  implications.
* `Cslib.Crypto.Primitives.Masking.UnaryGadget.IsTNI.probingSecure_of_uniformSharing`,
  `Cslib.Crypto.Primitives.Masking.BinaryGadget.IsTNI.probingSecure_of_uniformSharing`: non-adaptive
  `t`-NI implies non-adaptive `t`-probing security on uniformly masked inputs whenever `t ≤ d`.
* `Cslib.Crypto.Primitives.Masking.UnaryGadget.IsTProbingSecure.advantage_eq_zero`,
  `Cslib.Crypto.Primitives.Masking.BinaryGadget.IsTProbingSecure.advantage_eq_zero`: zero
  distinguishing advantage (`Cslib.Crypto.Game.advantage`) under non-adaptive `t`-probing security.
* `Cslib.Crypto.Primitives.Masking.idGadget_isTPINI`,
  `Cslib.Crypto.Primitives.Masking.not_idGadget_isTSNI`: separation showing `t`-PINI does not imply
  `t`-SNI.

## Background

The definitions and lemmas in this module formalize intermediate non-adaptive, glitch-free
distribution-level steps motivated by the following literature, rather than registered published
endpoints (adaptive and glitch-extended extensions are tracked in `#18294`):

* Y. Ishai, A. Sahai, D. Wagner, *Private Circuits: Securing Hardware against Probing Attacks*,
  CRYPTO 2003.
* G. Barthe, S. Belaïd, F. Dupressoir, P.-A. Fouque, B. Grégoire, P.-Y. Strub, R. Zucchini,
  *Strong Non-Interference and Type-Directed Higher-Order Masking*, ACM CCS 2016.
* G. Cassiers, F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets with Probe
  Isolating Non-Interference*, IACR TCHES 2020(2).
-/

public section

namespace Cslib.Crypto.Primitives.Masking

open Cslib.Crypto Cslib.Probability

/-! ### Additive sharings and uniform secret encoding -/

/-- An additive masking of masking order `d` over `F`, consisting of `d + 1` shares. -/
abbrev Sharing (F : Type*) (d : ℕ) : Type _ := Fin (d + 1) → F

/-- Reconstruct the unmasked secret by summing all `d + 1` additive shares. -/
@[expose] def decode {F : Type*} [AddCommMonoid F] {d : ℕ} (x : Sharing F d) : F :=
  ∑ i : Fin (d + 1), x i

@[simp]
theorem decode_zero {F : Type*} [AddCommMonoid F] {d : ℕ} :
    decode (0 : Sharing F d) = 0 := by
  simp [decode]

@[simp]
theorem decode_add {F : Type*} [AddCommMonoid F] {d : ℕ} (x y : Sharing F d) :
    decode (x + y) = decode x + decode y := by
  simp [decode, Finset.sum_add_distrib]

@[simp]
theorem decode_neg {F : Type*} [AddCommGroup F] {d : ℕ} (x : Sharing F d) :
    decode (-x) = -decode x := by
  simp [decode, Finset.sum_neg_distrib]

@[simp]
theorem decode_sub {F : Type*} [AddCommGroup F] {d : ℕ} (x y : Sharing F d) :
    decode (x - y) = decode x - decode y := by
  simp [decode, Finset.sum_sub_distrib]

/-- Uniform additive `(d + 1)`-sharing of a secret `s : F`: draws the first `d` shares uniformly at
random and sets the final share so all `d + 1` shares sum to `s`. -/
noncomputable def encodeSecret {F : Type*} [AddCommGroup F] [Fintype F]
    (d : ℕ) (s : F) : PMF (Sharing F d) :=
  (PMF.uniformOfFintype (Fin d → F)).map (Cslib.ProbComp.completeShares (d + 1) s)

/-- Every sharing in the support of `encodeSecret d s` decodes to `s`. -/
theorem decode_encodeSecret {F : Type*} [AddCommGroup F] [Fintype F]
    {d : ℕ} {s : F} {x : Sharing F d} (hx : x ∈ (encodeSecret d s).support) :
    decode x = s := by
  simp only [encodeSecret, PMF.mem_support_map_iff] at hx
  obtain ⟨init, _, rfl⟩ := hx
  exact Cslib.ProbComp.sum_completeShares (d + 1) s init

/-- A sharing lies in the support of `encodeSecret d s` iff its shares sum to `s`. -/
theorem mem_support_encodeSecret_iff {F : Type*} [AddCommGroup F] [Fintype F]
    {d : ℕ} {s : F} (x : Sharing F d) :
    x ∈ (encodeSecret d s).support ↔ decode x = s := by
  constructor
  · exact decode_encodeSecret
  · intro h
    simp only [encodeSecret, PMF.mem_support_map_iff]
    refine ⟨Cslib.ProbComp.initOfShares (d + 1) x, ?_,
      Cslib.ProbComp.completeShares_initOfShares (d + 1) h⟩
    simp [PMF.mem_support_iff]

/-- Decoding a fresh `encodeSecret d s` yields `PMF.pure s`. -/
@[simp]
theorem encodeSecret_map_decode {F : Type*} [AddCommGroup F] [Fintype F]
    (d : ℕ) (s : F) :
    (encodeSecret d s).map decode = PMF.pure s := by
  rw [encodeSecret, PMF.map_comp]
  have hcomp : decode ∘ Cslib.ProbComp.completeShares (d + 1) s = Function.const _ s :=
    funext fun init => Cslib.ProbComp.sum_completeShares (d + 1) s init
  rw [hcomp, PMF.map_const]

/-- **Share uniformity**: any subset `I` of at most `d` shares of `encodeSecret d s` is jointly
uniform on `(i : I) → F` and independent of `s`. -/
theorem encodeSecret_map_restrict {F : Type*} [AddCommGroup F] [Fintype F]
    {d : ℕ} {I : Finset (Fin (d + 1))} (hI : I.card ≤ d) (s : F) :
    (encodeSecret d s).map I.restrict = PMF.uniformOfFintype ((i : I) → F) := by
  rw [encodeSecret, PMF.map_comp]
  have hne : I ≠ Finset.univ := by
    intro huniv
    subst huniv
    simp at hI
  exact Cslib.ProbComp.uniformOfFintype_map_restrict_completeShares I hne s

/-! ### Probing gadgets and observation views -/

/-- Execution trace of a masking gadget of order `d` over `F` with internal wires `Wire`. -/
@[ext]
structure GadgetTrace (F : Type*) (d : ℕ) (Wire : Type*) where
  /-- Valuation of all probeable internal wires during execution. -/
  wires : Wire → F
  /-- Output `(d + 1)`-sharing produced by the gadget. -/
  output : Sharing F d

/-- Joint observation produced by probing internal wires `O_int` and output shares `O_out`. -/
@[ext]
structure ProbeView (F : Type*) {d : ℕ} {Wire : Type*}
    (O_int : Finset Wire) (O_out : Finset (Fin (d + 1))) where
  /-- Values observed on the probed internal wires. -/
  internal : (w : O_int) → F
  /-- Values observed on the probed output shares. -/
  output : (i : O_out) → F

/-- Project a gadget execution trace onto the probes `(O_int, O_out)`. -/
@[expose] def GadgetTrace.observe {F : Type*} {d : ℕ} {Wire : Type*}
    (O_int : Finset Wire) (O_out : Finset (Fin (d + 1)))
    (tr : GadgetTrace F d Wire) : ProbeView F O_int O_out where
  internal := O_int.restrict tr.wires
  output := O_out.restrict tr.output

/-- A randomized unary masking gadget of order `d` over `F` with internal wire set `Wire`. -/
structure UnaryGadget (F : Type*) (d : ℕ) (Wire : Type*) where
  /-- Joint distribution over internal wire valuations and output sharing on input `a`. -/
  eval : Sharing F d → PMF (GadgetTrace F d Wire)

/-- A randomized binary masking gadget of order `d` over `F` with internal wire set `Wire`. -/
structure BinaryGadget (F : Type*) (d : ℕ) (Wire : Type*) where
  /-- Joint distribution over internal wire valuations and output sharing on inputs `(a, b)`. -/
  eval : Sharing F d → Sharing F d → PMF (GadgetTrace F d Wire)

/-- Distribution of probe observations `(O_int, O_out)` produced by a unary gadget on input `a`. -/
@[expose] noncomputable def UnaryGadget.observe {F : Type*} {d : ℕ} {Wire : Type*}
    (G : UnaryGadget F d Wire) (O_int : Finset Wire) (O_out : Finset (Fin (d + 1)))
    (a : Sharing F d) : PMF (ProbeView F O_int O_out) :=
  (G.eval a).map (GadgetTrace.observe O_int O_out)

/-- Distribution of the output sharing of a unary gadget on input `a`. -/
@[expose] noncomputable def UnaryGadget.outputDist {F : Type*} {d : ℕ} {Wire : Type*}
    (G : UnaryGadget F d Wire) (a : Sharing F d) : PMF (Sharing F d) :=
  (G.eval a).map GadgetTrace.output

/-- Distribution of probe observations `(O_int, O_out)` produced by a binary gadget on `(a, b)`. -/
@[expose] noncomputable def BinaryGadget.observe {F : Type*} {d : ℕ} {Wire : Type*}
    (G : BinaryGadget F d Wire) (O_int : Finset Wire) (O_out : Finset (Fin (d + 1)))
    (a b : Sharing F d) : PMF (ProbeView F O_int O_out) :=
  (G.eval a b).map (GadgetTrace.observe O_int O_out)

/-- Distribution of the output sharing of a binary gadget on inputs `(a, b)`. -/
@[expose] noncomputable def BinaryGadget.outputDist {F : Type*} {d : ℕ} {Wire : Type*}
    (G : BinaryGadget F d Wire) (a b : Sharing F d) : PMF (Sharing F d) :=
  (G.eval a b).map GadgetTrace.output

/-! ### Security notions: `t`-probing, `t`-NI, `t`-SNI, and `t`-PINI -/

/-- Non-adaptive, glitch-free `t`-probing security for a unary gadget (intermediate `PMF`
abstraction motivated by the ISW probing model; adaptive and glitch-extended extensions are tracked
in `#18294`): on a freshly uniformly encoded secret `a ← encodeSecret d s`, any `≤ t` fixed probes
are distributed independently of `s`. -/
@[expose] def UnaryGadget.IsTProbingSecure {F : Type*} [AddCommGroup F] [Fintype F]
    {d : ℕ} {Wire : Type*} (G : UnaryGadget F d Wire) (t : ℕ) : Prop :=
  ∀ (O_int : Finset Wire) (O_out : Finset (Fin (d + 1))),
    O_int.card + O_out.card ≤ t →
    ∃ sim : PMF (ProbeView F O_int O_out),
      ∀ s : F, (encodeSecret d s).bind (G.observe O_int O_out) = sim

/-- Non-adaptive, glitch-free `t`-probing security for a binary gadget (intermediate `PMF`
abstraction motivated by the ISW probing model; adaptive and glitch-extended extensions are tracked
in `#18294`): on independently uniformly encoded secrets `(a, b)`, any `≤ t` fixed probes are
distributed independently of `(s₁, s₂)`. -/
@[expose] def BinaryGadget.IsTProbingSecure {F : Type*} [AddCommGroup F] [Fintype F]
    {d : ℕ} {Wire : Type*} (G : BinaryGadget F d Wire) (t : ℕ) : Prop :=
  ∀ (O_int : Finset Wire) (O_out : Finset (Fin (d + 1))),
    O_int.card + O_out.card ≤ t →
    ∃ sim : PMF (ProbeView F O_int O_out),
      ∀ s₁ s₂ : F,
        (encodeSecret d s₁).bind (fun a => (encodeSecret d s₂).bind (G.observe O_int O_out a)) =
          sim

/-- Non-adaptive, glitch-free `t`-Non-Interference (`t`-NI) for a unary gadget (intermediate `PMF`
abstraction motivated by Barthe et al.; adaptive and glitch-extended models are tracked in
`#18294`): any `|O_int| + |O_out| ≤ t` fixed probes are simulatable using at most
`|O_int| + |O_out|` shares of the input sharing. -/
@[expose] def UnaryGadget.IsTNI {F : Type*} {d : ℕ} {Wire : Type*}
    (G : UnaryGadget F d Wire) (t : ℕ) : Prop :=
  ∀ (O_int : Finset Wire) (O_out : Finset (Fin (d + 1))),
    O_int.card + O_out.card ≤ t →
    ∃ (I : Finset (Fin (d + 1))) (sim : ((i : I) → F) → PMF (ProbeView F O_int O_out)),
      I.card ≤ O_int.card + O_out.card ∧
      ∀ a : Sharing F d, G.observe O_int O_out a = sim (I.restrict a)

/-- Non-adaptive, glitch-free `t`-Strong Non-Interference (`t`-SNI) for a unary gadget (intermediate
`PMF` abstraction motivated by Barthe et al.; adaptive and glitch-extended models are tracked in
`#18294`): any `|O_int| + |O_out| ≤ t` fixed probes are simulatable using at most `|O_int|` input
shares, independent of the number of output probes `|O_out|`. -/
@[expose] def UnaryGadget.IsTSNI {F : Type*} {d : ℕ} {Wire : Type*}
    (G : UnaryGadget F d Wire) (t : ℕ) : Prop :=
  ∀ (O_int : Finset Wire) (O_out : Finset (Fin (d + 1))),
    O_int.card + O_out.card ≤ t →
    ∃ (I : Finset (Fin (d + 1))) (sim : ((i : I) → F) → PMF (ProbeView F O_int O_out)),
      I.card ≤ O_int.card ∧
      ∀ a : Sharing F d, G.observe O_int O_out a = sim (I.restrict a)

/-- Non-adaptive, glitch-free `t`-Probe-Isolating Non-Interference (`t`-PINI) for a unary gadget
(intermediate `PMF` abstraction motivated by Cassiers and Standaert; adaptive and glitch-extended
models are tracked in `#18294`): any `|O_int| + |O_out| ≤ t` fixed probes are simulatable from input
shares indexed by `S ∪ O_out` for some set `S` of size at most `|O_int|`. -/
@[expose] def UnaryGadget.IsTPINI {F : Type*} {d : ℕ} {Wire : Type*}
    (G : UnaryGadget F d Wire) (t : ℕ) : Prop :=
  ∀ (O_int : Finset Wire) (O_out : Finset (Fin (d + 1))),
    O_int.card + O_out.card ≤ t →
    ∃ (S : Finset (Fin (d + 1)))
      (sim : (↥(S ∪ O_out) → F) → PMF (ProbeView F O_int O_out)),
      S.card ≤ O_int.card ∧
      ∀ a : Sharing F d, G.observe O_int O_out a = sim ((S ∪ O_out).restrict a)

/-- Non-adaptive, glitch-free `t`-Non-Interference (`t`-NI) for a binary gadget (intermediate `PMF`
abstraction motivated by Barthe et al.; adaptive and glitch-extended models are tracked in
`#18294`): any `|O_int| + |O_out| ≤ t` fixed probes are simulatable using at most
`|O_int| + |O_out|` shares from each of the two input sharings. -/
@[expose] def BinaryGadget.IsTNI {F : Type*} {d : ℕ} {Wire : Type*}
    (G : BinaryGadget F d Wire) (t : ℕ) : Prop :=
  ∀ (O_int : Finset Wire) (O_out : Finset (Fin (d + 1))),
    O_int.card + O_out.card ≤ t →
    ∃ (I_a I_b : Finset (Fin (d + 1)))
      (sim : ((i : I_a) → F) → ((i : I_b) → F) → PMF (ProbeView F O_int O_out)),
      I_a.card ≤ O_int.card + O_out.card ∧
      I_b.card ≤ O_int.card + O_out.card ∧
      ∀ a b : Sharing F d, G.observe O_int O_out a b = sim (I_a.restrict a) (I_b.restrict b)

/-- Non-adaptive, glitch-free `t`-Strong Non-Interference (`t`-SNI) for a binary gadget
(intermediate `PMF` abstraction motivated by Barthe et al.; adaptive and glitch-extended models are
tracked in `#18294`): any `|O_int| + |O_out| ≤ t` fixed probes are simulatable using at most
`|O_int|` shares from each input sharing, strictly independent of `|O_out|`. -/
@[expose] def BinaryGadget.IsTSNI {F : Type*} {d : ℕ} {Wire : Type*}
    (G : BinaryGadget F d Wire) (t : ℕ) : Prop :=
  ∀ (O_int : Finset Wire) (O_out : Finset (Fin (d + 1))),
    O_int.card + O_out.card ≤ t →
    ∃ (I_a I_b : Finset (Fin (d + 1)))
      (sim : ((i : I_a) → F) → ((i : I_b) → F) → PMF (ProbeView F O_int O_out)),
      I_a.card ≤ O_int.card ∧
      I_b.card ≤ O_int.card ∧
      ∀ a b : Sharing F d, G.observe O_int O_out a b = sim (I_a.restrict a) (I_b.restrict b)

/-- Non-adaptive, glitch-free `t`-Probe-Isolating Non-Interference (`t`-PINI) for a binary gadget
(intermediate `PMF` abstraction motivated by Cassiers and Standaert; adaptive and glitch-extended
models are tracked in `#18294`): any `|O_int| + |O_out| ≤ t` fixed probes are simulatable from
shares indexed by `S ∪ O_out` on both inputs for a single shared domain set `S` of size at most
`|O_int|`. -/
@[expose] def BinaryGadget.IsTPINI {F : Type*} {d : ℕ} {Wire : Type*}
    (G : BinaryGadget F d Wire) (t : ℕ) : Prop :=
  ∀ (O_int : Finset Wire) (O_out : Finset (Fin (d + 1))),
    O_int.card + O_out.card ≤ t →
    ∃ (S : Finset (Fin (d + 1)))
      (sim : (↥(S ∪ O_out) → F) → (↥(S ∪ O_out) → F) → PMF (ProbeView F O_int O_out)),
      S.card ≤ O_int.card ∧
      ∀ a b : Sharing F d,
        G.observe O_int O_out a b = sim ((S ∪ O_out).restrict a) ((S ∪ O_out).restrict b)

/-! ### Hierarchy implications and bridge to non-adaptive `t`-probing security -/

/-- Every non-adaptive `t`-SNI unary gadget is `t`-NI. -/
theorem UnaryGadget.IsTSNI.toIsTNI {F : Type*} {d : ℕ} {Wire : Type*}
    {G : UnaryGadget F d Wire} {t : ℕ} (h : G.IsTSNI t) : G.IsTNI t := by
  intro O_int O_out hle
  obtain ⟨I, sim, hcard, hsim⟩ := h O_int O_out hle
  exact ⟨I, sim, hcard.trans (Nat.le_add_right _ _), hsim⟩

/-- Intermediate non-adaptive, glitch-free probing-security step (motivated by the
`t`-SNI-to-`t`-PINI implication of Cassiers and Standaert; not a registered glitch-extended
endpoint, tracked in `#18294`): every non-adaptive `t`-SNI unary gadget is `t`-PINI. -/
theorem UnaryGadget.IsTSNI.toIsTPINI {F : Type*} {d : ℕ} {Wire : Type*}
    {G : UnaryGadget F d Wire} {t : ℕ} (h : G.IsTSNI t) : G.IsTPINI t := by
  intro O_int O_out hle
  obtain ⟨I, sim, hcard, hsim⟩ := h O_int O_out hle
  refine ⟨I, fun x => sim (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_left x),
    hcard, fun a => ?_⟩
  exact hsim a

/-- Every non-adaptive `t`-PINI unary gadget is `t`-NI. -/
theorem UnaryGadget.IsTPINI.toIsTNI {F : Type*} {d : ℕ} {Wire : Type*}
    {G : UnaryGadget F d Wire} {t : ℕ} (h : G.IsTPINI t) : G.IsTNI t := by
  intro O_int O_out hle
  obtain ⟨S, sim, hcard, hsim⟩ := h O_int O_out hle
  exact ⟨S ∪ O_out, sim, (Finset.card_union_le S O_out).trans (Nat.add_le_add_right hcard _), hsim⟩

/-- Every non-adaptive `t`-SNI binary gadget is `t`-NI. -/
theorem BinaryGadget.IsTSNI.toIsTNI {F : Type*} {d : ℕ} {Wire : Type*}
    {G : BinaryGadget F d Wire} {t : ℕ} (h : G.IsTSNI t) : G.IsTNI t := by
  intro O_int O_out hle
  obtain ⟨I_a, I_b, sim, ha, hb, hsim⟩ := h O_int O_out hle
  exact ⟨I_a, I_b, sim, ha.trans (Nat.le_add_right _ _), hb.trans (Nat.le_add_right _ _), hsim⟩

/-- Every non-adaptive `t`-PINI binary gadget is `t`-NI. -/
theorem BinaryGadget.IsTPINI.toIsTNI {F : Type*} {d : ℕ} {Wire : Type*}
    {G : BinaryGadget F d Wire} {t : ℕ} (h : G.IsTPINI t) : G.IsTNI t := by
  intro O_int O_out hle
  obtain ⟨S, sim, hcard, hsim⟩ := h O_int O_out hle
  have hle' : (S ∪ O_out).card ≤ O_int.card + O_out.card :=
    (Finset.card_union_le S O_out).trans (Nat.add_le_add_right hcard _)
  exact ⟨S ∪ O_out, S ∪ O_out, sim, hle', hle', hsim⟩

/-- Intermediate non-adaptive, glitch-free probing-security step: any non-adaptive `t`-NI unary
gadget satisfies non-adaptive `t`-probing security when its input is freshly masked with order
`d ≥ t`. -/
theorem UnaryGadget.IsTNI.probingSecure_of_uniformSharing {F : Type*} [AddCommGroup F] [Fintype F]
    {d t : ℕ} {Wire : Type*} {G : UnaryGadget F d Wire}
    (h : G.IsTNI t) (ht : t ≤ d) : G.IsTProbingSecure t := by
  intro O_int O_out hle
  obtain ⟨I, sim, hcard, hsim⟩ := h O_int O_out hle
  refine ⟨(PMF.uniformOfFintype ((i : I) → F)).bind sim, fun s => ?_⟩
  have hI : I.card ≤ d := hcard.trans (hle.trans ht)
  calc (encodeSecret d s).bind (G.observe O_int O_out)
      = (encodeSecret d s).bind (fun a => sim (I.restrict a)) := by
          congr 1
          funext a
          exact hsim a
    _ = ((encodeSecret d s).map I.restrict).bind sim := (PMF.bind_map _ _ _).symm
    _ = (PMF.uniformOfFintype ((i : I) → F)).bind sim := by
          rw [encodeSecret_map_restrict hI s]

/-- Intermediate non-adaptive, glitch-free probing-security step: any non-adaptive `t`-NI binary
gadget satisfies non-adaptive `t`-probing security when both inputs are independently freshly
masked with order `d ≥ t`. -/
theorem BinaryGadget.IsTNI.probingSecure_of_uniformSharing {F : Type*} [AddCommGroup F] [Fintype F]
    {d t : ℕ} {Wire : Type*} {G : BinaryGadget F d Wire}
    (h : G.IsTNI t) (ht : t ≤ d) : G.IsTProbingSecure t := by
  intro O_int O_out hle
  obtain ⟨I_a, I_b, sim, hca, hcb, hsim⟩ := h O_int O_out hle
  refine ⟨(PMF.uniformOfFintype ((i : I_a) → F)).bind fun aI =>
    (PMF.uniformOfFintype ((i : I_b) → F)).bind fun bI => sim aI bI, fun s₁ s₂ => ?_⟩
  have hIa : I_a.card ≤ d := hca.trans (hle.trans ht)
  have hIb : I_b.card ≤ d := hcb.trans (hle.trans ht)
  calc (encodeSecret d s₁).bind (fun a => (encodeSecret d s₂).bind (G.observe O_int O_out a))
      = (encodeSecret d s₁).bind (fun a =>
          (encodeSecret d s₂).bind (fun b => sim (I_a.restrict a) (I_b.restrict b))) := by
          congr 1
          funext a
          congr 1
          funext b
          exact hsim a b
    _ = (encodeSecret d s₁).bind (fun a =>
          ((encodeSecret d s₂).map I_b.restrict).bind (sim (I_a.restrict a))) := by
          congr 1
          funext a
          exact (PMF.bind_map _ _ _).symm
    _ = ((encodeSecret d s₁).map I_a.restrict).bind (fun aI =>
          (PMF.uniformOfFintype ((i : I_b) → F)).bind (sim aI)) := by
          simp_rw [encodeSecret_map_restrict hIb s₂]
          exact (PMF.bind_map (encodeSecret d s₁) I_a.restrict
            (fun aI => (PMF.uniformOfFintype ((i : I_b) → F)).bind (sim aI))).symm
    _ = (PMF.uniformOfFintype ((i : I_a) → F)).bind (fun aI =>
          (PMF.uniformOfFintype ((i : I_b) → F)).bind (sim aI)) := by
          rw [encodeSecret_map_restrict hIa s₁]

/-- Under `t`-probing security, every distinguisher on at most `t` probes of a unary gadget has
exact `Game.advantage = 0` between any two secrets `s₀` and `s₁`. -/
theorem UnaryGadget.IsTProbingSecure.advantage_eq_zero {F : Type*} [AddCommGroup F] [Fintype F]
    {d t : ℕ} {Wire : Type*} {G : UnaryGadget F d Wire} (h : G.IsTProbingSecure t)
    {O_int : Finset Wire} {O_out : Finset (Fin (d + 1))} (hle : O_int.card + O_out.card ≤ t)
    (D : ProbeView F O_int O_out → Bool) (s₀ s₁ : F) :
    Game.advantage
      (((encodeSecret d s₀).bind (G.observe O_int O_out)).map D)
      (((encodeSecret d s₁).bind (G.observe O_int O_out)).map D) = 0 := by
  obtain ⟨sim, hsim⟩ := h O_int O_out hle
  rw [hsim s₀, hsim s₁, Game.advantage_self]

/-- Under `t`-probing security, every distinguisher on at most `t` probes of a binary gadget has
exact `Game.advantage = 0` between any two secret pairs `(s₀, t₀)` and `(s₁, t₁)`. -/
theorem BinaryGadget.IsTProbingSecure.advantage_eq_zero {F : Type*} [AddCommGroup F] [Fintype F]
    {d t : ℕ} {Wire : Type*} {G : BinaryGadget F d Wire} (h : G.IsTProbingSecure t)
    {O_int : Finset Wire} {O_out : Finset (Fin (d + 1))} (hle : O_int.card + O_out.card ≤ t)
    (D : ProbeView F O_int O_out → Bool) (s₀ t₀ s₁ t₁ : F) :
    Game.advantage
      (((encodeSecret d s₀).bind fun a =>
        (encodeSecret d t₀).bind (G.observe O_int O_out a)).map D)
      (((encodeSecret d s₁).bind fun a =>
        (encodeSecret d t₁).bind (G.observe O_int O_out a)).map D) = 0 := by
  obtain ⟨sim, hsim⟩ := h O_int O_out hle
  rw [hsim s₀ t₀, hsim s₁ t₁, Game.advantage_self]

/-! ### Separation witness: identity gadget is `t`-PINI but not `t`-SNI -/

/-- Deterministic identity gadget returning its input sharing unchanged with no internal wires. -/
@[expose] noncomputable def idGadget (F : Type*) (d : ℕ) : UnaryGadget F d Empty where
  eval a := PMF.pure ⟨Empty.elim, a⟩

/-- The identity gadget is `t`-PINI for every order `t`. -/
theorem idGadget_isTPINI (F : Type*) (d t : ℕ) : (idGadget F d).IsTPINI t := by
  intro O_int O_out _
  refine ⟨∅, fun x =>
    PMF.pure ⟨fun w => Empty.elim w.val,
      Finset.restrict₂ (π := fun _ => F) (Finset.subset_union_right (s₁ := ∅)) x⟩,
    by simp, fun a => ?_⟩
  simp only [UnaryGadget.observe, idGadget, PMF.pure_map]
  congr 1

/-- Over any nontrivial type `F`, the identity gadget is not `t`-SNI for `1 ≤ t`, separating
`t`-PINI (and `t`-NI) from `t`-SNI. -/
theorem not_idGadget_isTSNI {F : Type*} [Nontrivial F] {d t : ℕ} (ht : 1 ≤ t) :
    ¬ (idGadget F d).IsTSNI t := by
  intro h
  obtain ⟨I, sim, hcard, hsim⟩ := h ∅ {0} (by simpa using ht)
  have hI : I = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne F
  have hrest : I.restrict (fun _ : Fin (d + 1) => x) = I.restrict (fun _ : Fin (d + 1) => y) := by
    funext ⟨i, hi⟩
    simp [hI] at hi
  have heq : (idGadget F d).observe ∅ {0} (fun _ => x) =
      (idGadget F d).observe ∅ {0} (fun _ => y) := by
    rw [hsim, hsim, hrest]
  simp only [UnaryGadget.observe, idGadget, PMF.pure_map] at heq
  have hsupp := congrArg PMF.support heq
  simp only [PMF.support_pure, Set.singleton_eq_singleton_iff] at hsupp
  exact hxy (congrFun (congrArg ProbeView.output hsupp) ⟨0, Finset.mem_singleton_self 0⟩)

end Cslib.Crypto.Primitives.Masking
