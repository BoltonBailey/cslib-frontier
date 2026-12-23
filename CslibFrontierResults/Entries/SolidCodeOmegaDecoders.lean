/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidDecoderOmega

/-!
# Collected results: state-invariant decoders on infinite inputs
-/

register_result "solid-codes-state-invariant-omega-decoders" where
  title := "State-invariant decoders of solid codes decode infinite messages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.3 (ϑ = ω), with the ϑ-decoders described on p. 588",
      locator := "Vol. 1, Ch. 8, §11, pp. 588–590" }
  ]
  theorems := [
    Cslib.Language.isSolid_range_iff_exists_omegaDecoder
  ]
  corollaries := [
    Cslib.Language.IsStateInvariantDecoder.omegaOutputs
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21296 at commit \
    950d341fbf against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. \
    516–519 and 585–590 from rendered page images; scan SHA-256 10c9ada5…a83bab); it matched \
    OmegaOutputs to the p. 588 formula and accepted that finite outputs on infinite inputs are not \
    modelled: \
    https://github.com/cslib-community/cslib-frontier/pull/21296#issuecomment-7989250869; agent \
    review, not human review."
  scope := "Decoders are CSLib sequential transducers, as in the entry \
    solid-codes-state-invariant-decoders. Definition 11.1 only constrains the outputs on the \
    finite words f x and their proper prefixes, so for ϑ = ω it defines the same transducers \
    as for finite words, and the equivalence of Theorem 11.3 is the finite-word one. The added \
    content is the meaning of infinite inputs: SequentialTransducer.OmegaOutputs A q w v says \
    that the outputs of A from q on the finite prefixes of the infinite input w are prefixes \
    of the infinite word v and are arbitrarily long, which describes the extended output \
    function μ(q, w₀w₁⋯) = μ(q, w₀)μ(δ(q, w₀), w₁⋯) of p. 588 when its value is infinite. \
    Every state-invariant decoder (no injectivity or finiteness needed) outputs x₀x₁⋯ from \
    every state on the infinite message f(x₀)f(x₁)⋯. For injective f with X finite, Set.range f \
    is a solid code iff a finite-state state-invariant decoder exists, and every such decoder \
    decodes all infinite messages. The assumptions |X|, |Y| > 1 are not needed. [Inhabited Y] \
    is needed by ωSequence.flatten."
