/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.ODE.DescriptorTransferFunction
public import CslibFrontier.Languages.Electrical.NetlistCertificate
import CslibFrontier.Foundations.Analysis.ODE.Feedback

/-!
# The transfer function of a circuit from its modified nodal equations

The checked realization of a circuit (`Cslib.Electrical.Netlist.sparseRealization`) is built
from a structured index-one decoupling of the modified nodal equations `E ż = F z + G u + b`,
which is untrusted data. Its transfer function from the input ports to the probes is
nevertheless that of the equations themselves: `H (s E - F)⁻¹ G`, with the probe rows `H`,
wherever the pencil `s E - F` is invertible
(`Cslib.Electrical.Netlist.sparseRealization_transferFunction_eq`, from
`Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling.transferFunction_realization`).

For an accepted certificate of the text pipeline (`Cslib.Electrical.Text.NetlistCert`), the
Lyapunov certificate makes the reduced state matrix Hurwitz, so the pencil is invertible on the
closed right half-plane
(`Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling.isUnit_pencil_iff`). There the
transfer function is `H (s E - F)⁻¹ G` (`Cslib.Electrical.Text.NetlistCert.transferFunction_eq`).
This does not mention the certificate, so all accepted certificates for the same circuit give
the same transfer function there.

## Main results

* `Cslib.Electrical.Netlist.sparseRealization_transferFunction_eq`
* `Cslib.Electrical.Text.NetlistCert.transferFunction_eq`
-/

public section

open Matrix Cslib.LinearAlgebra
open Cslib.ForMathlib.DescriptorSystem (pencil)
open Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling (transferFunction_realization
  isUnit_pencil_iff)

namespace Cslib.Electrical

variable {c : Netlist}

/-- **The checked realization has the transfer function of the modified nodal equations.** For
an accepted structured decoupling `d` with accepted input data `e`, at every `s` where the pencil
`s E - F` of `c.mna` is invertible, the transfer function of `c.sparseRealization d e probes` is
`H (s E - F)⁻¹ G`, with the probe rows `H` and the input matrix `G`. -/
theorem Netlist.sparseRealization_transferFunction_eq {d : SparseDecouplingCert}
    {e : SparseRealizationCert} (hd : d.check c.size c.eSparse c.fSparse = true)
    (he : e.check d c.size c.eSparse c.fSparse c.gSparse = true) (probes : List Probe) {s : ℂ}
    (hs : IsUnit (pencil c.mna s)) :
    (c.sparseRealization d e probes).transferFunction s =
      (realOfRows probes.length c.size (c.probeRows probes)).map (algebraMap ℝ ℂ) *
        (pencil c.mna s)⁻¹ * c.mna.G.map (algebraMap ℝ ℂ) := by
  rw [← transferFunction_realization (SparseDecouplingCert.toDecoupling Netlist.mna_E_eq
    Netlist.mna_F_eq hd) _ hs, ← realOfSparse_sparseOfRows,
    SparseRealizationCert.realization_toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq
      Netlist.mna_G_eq hd he]
  rfl

namespace Text.NetlistCert

/-- **The transfer function of an accepted certificate on the closed right half-plane.** If
`cert` is accepted for `c`, then at every `s` with `0 ≤ re s` the pencil `s E - F` of `c.mna` is
invertible and the checked realization has the transfer function `H (s E - F)⁻¹ G`. -/
theorem transferFunction_eq {cert : NetlistCert} (h : cert.check c = true) (probes : List Probe)
    {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit (pencil c.mna s) ∧
      (c.sparseRealization cert.dec cert.real probes).transferFunction s =
        (realOfRows probes.length c.size (c.probeRows probes)).map (algebraMap ℝ ℂ) *
          (pencil c.mna s)⁻¹ * c.mna.G.map (algebraMap ℝ ℂ) := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, hd⟩, he⟩, -⟩, hl⟩ := h
  have hu : IsUnit (pencil c.mna s) := by
    refine (Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling.isUnit_pencil_iff
      (SparseDecouplingCert.toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq hd)).2 ?_
    rw [SparseDecouplingCert.A_toDecoupling]
    exact Cslib.ForMathlib.LTISystem.isUnit_smul_one_sub_map_of_isHurwitz
      (isHurwitz_of_isExponentiallyStable (LyapunovCert.isExponentiallyStable_of_check hl)) hs
  exact ⟨hu, Netlist.sparseRealization_transferFunction_eq hd he probes hu⟩

end Text.NetlistCert

end Cslib.Electrical
