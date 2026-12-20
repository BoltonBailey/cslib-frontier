/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Computability.Languages.Slice
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime

/-!
# Framed Hardwiring Helper for Sharp Hardness Magnification

Provides `complexity_slice_hardwire_delimit_le`, bounding the De Morgan circuit complexity of
restricting a language slice to framed words `delimit (u ++ y) ++ w` by at most two additional
gates. Used by `AsymptoticMagnification.lean` to extract small circuits for hashed slices in the
asymptotic magnification theorems of Chen, Li, and Yang (CCC 2022, ECCC TR22-086).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.BitString

/-- Hardwiring a framed prefix `u` and suffix `w` around `ℓ` input bits (`delimit (u ++ y) ++ w`)
adds at most two De Morgan gates compared to the slice at length
`2 * (u.length + ℓ) + 1 + w.length`. -/
theorem complexity_slice_hardwire_delimit_le (L : Language Bool) (u w : List Bool) {ℓ : ℕ}
    {g : BitString ℓ → Bool}
    (hg : ∀ y : BitString ℓ, g y = true ↔ Cslib.Encoding.delimit (u ++ List.ofFn y) ++ w ∈ L) :
    complexity Boolean.interpretation (single g) ≤
      complexity Boolean.interpretation (single (L.slice (2 * (u.length + ℓ) + 1 + w.length))) +
        2 := by
  let frame := Boolean.frameWiring (u.length + ℓ) w.length
  let fixSuffix := Boolean.appendInputs (n := u.length + ℓ) w.get
  let fixPrefix := Boolean.prependInputs (n := ℓ) u.get
  let wire := fun j => (frame j).elim (fun i => (fixSuffix i).elim fixPrefix Sum.inr) Sum.inr
  have heq : g = fun y => L.slice (2 * (u.length + ℓ) + 1 + w.length)
      (Boolean.substitute wire y) := by
    funext y
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, hg]
    simp only [wire, frame, fixPrefix, fixSuffix, Boolean.substitute_bind,
      Boolean.substitute_prependInputs, Boolean.substitute_appendInputs,
      Boolean.ofFn_substitute_frameWiring, List.ofFn_fin_append, List.ofFn_get]
  rw [heq]
  exact Boolean.complexity_substitute_le _ _

end Cslib.MCSP.SharpMagnification
