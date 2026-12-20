/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidDecoder

/-!
# Collected results: solid codes and state-invariant decoders
-/

register_result "solid-codes-state-invariant-decoders" where
  title := "Solid codes are the codes with state-invariant decoders without look-ahead"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definition 11.1 and Theorem 11.3 (finite words)",
      locator := "Vol. 1, Ch. 8, §11, pp. 588–590" }
  ]
  theorems := [
    Cslib.Language.isSolid_range_iff_exists_decoder
  ]
  corollaries := [
    Cslib.Language.IsStateInvariantDecoder.isSolid,
    Cslib.Language.isStateInvariantDecoder_solidDecoder
  ]
  review := .recorded
  scope := "Decoders are CSLib sequential transducers Cslib.Automata.SequentialTransducer Q Y X \
    (a transition function, a start state and a word-valued output per transition); \
    IsStateInvariantDecoder A f states Definition 11.1 for finite input words: from every \
    state q, A.evalFrom q outputs [x] on f x and nothing on any proper prefix of f x. For an \
    injective f : X → List Y with X finite, Set.range f is a solid code iff such a decoder \
    exists with finitely many states. The decoder built for a solid code keeps the longest \
    suffix of the input that is a proper prefix of a codeword, as in the chapter's proof. Only \
    finite input words are covered (the theorem also allows infinite ones), and the assumptions \
    that both alphabets have at least two letters are not needed."
