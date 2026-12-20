/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Hamming.PropertyDistance

/-!
# Collected results: relative Hamming distance and property distance
-/

register_result "odonnell-property-distance" where
  title := "Distance to a property, ε-closeness, and ε-farness"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Definition 1.29",
      locator := "arXiv:2105.10386v1, §1.6, printed p. 31" }
  ]
  theorems := [
    Cslib.Hamming.exists_mem_relDist_eq_relDistToProperty,
    Cslib.Hamming.relDistToProperty_eq_zero_iff,
    Cslib.Hamming.isEpsClose_iff_relDistToProperty_le,
    Cslib.Hamming.isEpsFar_iff_lt_relDistToProperty,
    Cslib.Hamming.isEpsFar_iff_not_isEpsClose
  ]
  scope := "For functions on any finite domain α (specializing to the Boolean cube ι → Bool via \
    relDist_bitString_eq and relDistToProperty_bitString_eq) and any nonempty property \
    P : Set (∀ a, β a) with witness hP : P.Nonempty: relDistToProperty f P hP = \
    min_{g ∈ P} relDist f g is attained (via Nat.find, avoiding empty-set junk values), vanishes \
    iff f ∈ P, and characterizes IsEpsClose f P ε (relDistToProperty f P hP ≤ ε) and \
    IsEpsFar f P ε (ε < relDistToProperty f P hP, equivalently ¬ IsEpsClose f P ε), matching \
    O'Donnell's 'otherwise we say they are ε-far'."
