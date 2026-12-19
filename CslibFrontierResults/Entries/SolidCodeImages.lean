/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidMorphism

/-!
# Collected results: morphic images of solid codes
-/

register_result "solid-codes-morphic-images" where
  title := "Morphisms that map every solid code to a solid code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.6 (second part)",
      locator := "Vol. 1, Ch. 8, §11, p. 591" }
  ]
  theorems := [
    Cslib.Language.forall_isSolid_image_iff,
    Cslib.Language.IsSolid.image,
    Cslib.Language.IsSolid.exists_eq_take_of_flatten_eq
  ]
  corollaries := [
    Cslib.Language.isSolid_iff_forall_pair
  ]
  review := .recorded
  scope := "For every morphism f : Language.Hom α β, f maps every solid code K ⊆ List α to a \
    solid code f '' K iff a ↦ f [a] is injective and {f [a], f [b]} is a solid code for all \
    letters a, b. The source assumes f non-erasing; this premise is dropped because each side \
    of the equivalence already forces f [a] ≠ [] for every letter a. The sufficiency proof uses \
    the synchronization property IsSolid.exists_eq_take_of_flatten_eq: an occurrence of a \
    codeword in a product of codewords of a solid code is one of the factors. No finiteness \
    of the alphabets is assumed."
