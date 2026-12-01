/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SpectralPorts

/-!
# Library ports of a characteristic

[OpenAI, Section 2.2][OpenAI2026HamiltonianPermanent] defines ports for a characteristic `χ`: the
class `𝒳_χ` of Hadamard spaces that carry spectral prices over a field of characteristic `χ`
admits ports when regular multigraphs of one fixed degree and unbounded orders have one constant
`C` bounding, for every placement of their vertices in a space of the class, the mean squared
distance of two independent uniform vertices by `C` times the mean squared length of a uniform arc.
Every bound of [Anonymous][Anonymous2026MonotoneCNF] is a proof by cases on this property.

The library tests ports with its own prices. `Cslib.PartyTensor.HasPorts K` fixes one field `K`,
and is `Cslib.RotationMap.HasPorts` of the complete CAT(0) spaces whose distances are prices over
`K` in the library's sense (`Cslib.PartyTensor.hasPorts_iff_metricPorts`), prices given by
multiplicative upper functionals (`Cslib.PartyTensor.SpectralPoint`). This module states the same
test uniformly over a characteristic:

* `Cslib.PartyTensor.CharPriceSpace p`: the complete CAT(0) spaces whose distances are library
  prices over some field of characteristic `p`;
* `Cslib.PartyTensor.HasCharPorts p`: the **library ports predicate of the characteristic**, that
  this class admits ports (`Cslib.RotationMap.HasPorts`);
* it holds exactly when the fields of characteristic `p` have library ports with one degree, one
  constant and the same graphs (`Cslib.PartyTensor.hasCharPorts_iff`), so it gives
  `Cslib.PartyTensor.HasPorts K` for every field of characteristic `p`
  (`Cslib.PartyTensor.HasCharPorts.hasPorts`), and a field without library ports shows that the
  characteristic has none.

**This is not the predicate of [OpenAI, Section 2.2].** The paper's spectral points are additive on
direct sums (its Section 2.1), and its class `𝒳_χ` is defined with them. Additive points satisfy
the covering inequality of the library's multiplicative upper functionals, as
`CslibFrontier/Computability/Circuit/Frontier/TensorNetwork/SpectralPorts.lean` records, so graphs
passing the library's test also pass the paper's: library ports give the paper's ports. The
converse is not known here: failure of the library test does not show that the characteristic has
no ports in the paper's sense, so the no-ports branch of [Anonymous][Anonymous2026MonotoneCNF]
cannot be entered from `¬HasCharPorts p` without that comparison, which stays open in #8623. The
paper also proves that `𝒳_χ` depends only on `χ`; the analogous converse of
`Cslib.PartyTensor.HasCharPorts.hasPorts` for a single field is not formalized either.

## Main definitions

* `Cslib.PartyTensor.CharPriceSpace`: a complete CAT(0) library price space over a field of
  characteristic `p`.
* `Cslib.PartyTensor.HasCharPorts`: the library ports predicate of the characteristic `p`.

## Main results

* `Cslib.PartyTensor.hasCharPorts_iff`: library ports of a characteristic are uniform field ports.
* `Cslib.PartyTensor.HasCharPorts.hasPorts`: they give library field ports.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 2.1 and 2.2][OpenAI2026HamiltonianPermanent]
* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 4.2][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib

namespace PartyTensor

/-- A complete CAT(0) space whose distances are library prices (`Cslib.PartyTensor.IsPrice`) over
some field of characteristic `p`: the library's counterpart of the class `𝒳_p` of
[OpenAI, Section 2.2][OpenAI2026HamiltonianPermanent], which is defined with additive spectral
points. -/
structure CharPriceSpace (p : ℕ) where
  /-- The field. -/
  K : Type
  [field : Field K]
  [charP : CharP K p]
  /-- The price space over the field. -/
  space : HadamardPriceSpace.{0} K

attribute [instance] CharPriceSpace.field CharPriceSpace.charP

/-- **The library ports predicate of the characteristic `p`**: the complete CAT(0) library price
spaces over fields of characteristic `p` admit ports. It implies, but is not known to be equivalent
to, ports of the characteristic in the sense of [OpenAI, Section 2.2]
[OpenAI2026HamiltonianPermanent]; see the module documentation. -/
@[expose] def HasCharPorts (p : ℕ) : Prop :=
  RotationMap.HasPorts fun X : CharPriceSpace p => X.space.Carrier

/-- **Library ports of a characteristic are uniform field ports**: one degree, one constant and
regular graphs of unbounded order pass the library's finite spectral-point test over every field
of characteristic `p`. -/
theorem hasCharPorts_iff (p : ℕ) :
    HasCharPorts p ↔ ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (b : ℝ), 0 ≤ b ∧
      ∀ n : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : RotationMap V D),
        n ≤ Fintype.card V ∧
          ∀ (K : Type) [Field K] [CharP K p], G.HasWirePoincareBound K b := by
  constructor <;> rintro ⟨D, dD, nD, b, hb, h⟩ <;> refine ⟨D, dD, nD, b, hb, fun n => ?_⟩
  · obtain ⟨V, fV, nV, G, hv, hG⟩ := h n
    exact ⟨V, fV, nV, G, hv, fun K _ _ =>
      (G.hasWirePoincareBound_iff.{0} K).2 fun X => hG ⟨K, X⟩⟩
  · obtain ⟨V, fV, nV, G, hv, hG⟩ := h n
    exact ⟨V, fV, nV, G, hv, fun X =>
      (G.hasWirePoincareBound_iff.{0} X.K).1 (hG X.K) X.space⟩

/-- **Library ports of a characteristic give library field ports** over every field of that
characteristic, with the same graphs and constant. -/
theorem HasCharPorts.hasPorts {p : ℕ} (h : HasCharPorts p) (K : Type) [Field K] [CharP K p] :
    HasPorts K := by
  obtain ⟨D, dD, nD, b, hb, h⟩ := (hasCharPorts_iff p).1 h
  refine ⟨D, dD, nD, b, hb, fun n => ?_⟩
  obtain ⟨V, fV, nV, G, hv, hG⟩ := h n
  exact ⟨V, fV, nV, G, hv, hG K⟩

end PartyTensor

end Cslib
