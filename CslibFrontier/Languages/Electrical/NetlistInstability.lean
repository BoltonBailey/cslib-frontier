/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistCertificate
import CslibFrontier.Foundations.Analysis.ODE.DescriptorGrowth

/-!
# Certified instability of a circuit from its netlist text

The instability counterpart of `CslibFrontier.Languages.Electrical.NetlistCertificate`:
`Cslib.Electrical.Text.checkInstabilityText s cert` reads the netlist text `s` with the same
reader (`Cslib.Electrical.Text.parse`), requires a nonnegative rate and checks the certificate
against the circuit it describes. The certificate
(`Cslib.Electrical.Text.NetlistInstabilityCert`) is untrusted data
from a numerical tool: a structured index-one decoupling of the modified nodal equations
(`Cslib.LinearAlgebra.SparseDecouplingCert`), an operating point, and an instability certificate
for the reduced state matrix (`Cslib.LinearAlgebra.InstabilityCert`): a rate `ε`, a symmetric
matrix `P`, a reduced state `x₀` with `x₀ᵀ P x₀ < 0` and an `LDLᵀ` witness for
`-((A - ε • 1)ᵀ P + P (A - ε • 1)) ⪰ 0`. Every check is an exact rational computation that the
kernel evaluates.

`Cslib.Electrical.Text.exists_parse_of_checkInstabilityText` is the end-to-end theorem. If
`checkInstabilityText s cert` holds, then `s` parses to a netlist `P`, and the guarantee
`Cslib.Electrical.Text.NetlistInstabilityCert.Guarantee` holds for the circuit `P.netlist` with
Kirchhoff semantics (`Cslib.Electrical.Netlist.IsTrajectoryOn`), with the operating point
`z₀ = cert.z₀`:

1. `z₀` is a constant trajectory with zero input (the DC operating point);
2. some consistent initial state, with differential state `x₀` relative to `z₀` (read through
   the first `cert.dec.k` rows of `cert.dec.Uᵢ`), starts a circuit trajectory on `[0, ∞)` with
   zero input: the guarantee is not vacuous;
3. there is a constant `C > 0` such that every circuit trajectory with zero input from such a
   state satisfies `C exp (ε t) ≤ ‖(φ t, i t) - z₀‖` for `t ≥ 0`, in the Euclidean norm of all
   node potentials and branch currents, with `ε = cert.inst.rate`.

With `ε ≥ 0` the trajectory does not converge to the operating point
(`NetlistInstabilityCert.Guarantee.exists_not_tendsto`), and with `ε > 0` it is unbounded
(`NetlistInstabilityCert.Guarantee.exists_tendsto_norm_atTop`). The more general
`checkGrowthBoundText` also allows `ε < 0`, which bounds how fast the circuit can settle.

The proof goes through the reconstruction of the decoupling: along a trajectory with zero input,
the differential state `x t = Uᵢ₁ (z t - z₀)` solves `ẋ = A x`, so `x t = exp (t A) x₀`, and
`‖x t‖ ≤ ‖Uᵢ₁‖ ‖z t - z₀‖` turns the growth bound of the reduced system
(`Cslib.LinearAlgebra.InstabilityCert.sqrt_mul_exp_le_norm_of_check`) into one for the circuit
(`Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling.exists_mul_exp_le_norm`). The constant `C`
is that of the reduced system divided by `‖Uᵢ₁‖ + 1`, so it is not computed.

The two checkers are consistent: no netlist text is accepted both by `checkText` and
`checkInstabilityText`
(`Cslib.Electrical.Text.checkInstabilityText_eq_false_of_checkText`). The trust boundary is that
of `NetlistCertificate`: the text and the semantics of `parse`. Failure of this check is
inconclusive; it is not a stability proof.

## Main definitions

* `Cslib.Electrical.Text.NetlistInstabilityCert`,
  `Cslib.Electrical.Text.NetlistInstabilityCert.check`.
* `Cslib.Electrical.Text.NetlistInstabilityCert.Guarantee`: the guarantee.
* `Cslib.Electrical.Text.checkGrowthBoundText`, `Cslib.Electrical.Text.checkInstabilityText`.

## Main results

* `Cslib.Electrical.Netlist.exists_mul_exp_le_norm_of_decoupling`,
  `Cslib.Electrical.Netlist.exists_mul_exp_le_norm_of_sparseChecks`: the circuit-level growth
  bound from a decoupling.
* `Cslib.Electrical.Text.NetlistInstabilityCert.guarantee_of_check`,
  `Cslib.Electrical.Text.exists_parse_of_checkInstabilityText`.
* `Cslib.Electrical.Text.NetlistInstabilityCert.Guarantee.exists_not_tendsto`,
  `Cslib.Electrical.Text.NetlistInstabilityCert.Guarantee.exists_tendsto_norm_atTop`.
* `Cslib.Electrical.Text.NetlistInstabilityCert.rate_neg_of_check`,
  `Cslib.Electrical.Text.checkInstabilityText_eq_false_of_checkText`: consistency with the
  stability checker.
-/

public section

open Set Matrix Filter Topology Cslib.LinearAlgebra
open Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling (exists_mul_exp_le_norm)

namespace Cslib.Electrical.Netlist

variable {c : Netlist}

/-- **Growth of a circuit trajectory from a decoupling.** Let the netlist be well formed, `D` an
index-one decoupling of its modified nodal equations, `z₀` an equilibrium, and let the solution
`exp (t A) x₀` of `ẋ = A x` for the state matrix of `D` satisfy `C exp (ε t) ≤ ‖exp (t A) x₀‖`
for `t ≥ 0`, with `C > 0`. Then, with zero input,

1. `z₀` is a (constant) circuit trajectory;
2. some circuit trajectory on `[0, ∞)` has the differential state `Q₁' ((φ 0, i 0) - z₀) = x₀`;
3. for a constant `C' > 0`, every such trajectory satisfies
   `C' exp (ε t) ≤ ‖(φ t, i t) - z₀‖` for `t ≥ 0`, in the Euclidean norm of all potentials and
   branch currents. -/
theorem exists_mul_exp_le_norm_of_decoupling {κ ρ : Type*} [Fintype κ] [Fintype ρ]
    [DecidableEq κ] [DecidableEq ρ] (hc : c.check = true) (D : c.mna.IndexOneDecoupling κ ρ)
    {z₀ : Fin c.size → ℝ} (heq : c.mna.IsEquilibrium z₀) {x₀ : κ → ℝ} {C ε : ℝ} (hC : 0 < C)
    (hx : ∀ t ≥ 0, C * Real.exp (ε * t) ≤ ‖WithLp.toLp 2 (NormedSpace.exp (t • D.A) *ᵥ x₀)‖) :
    c.IsTrajectoryOn 0 (fun _ j => z₀ (Fin.castAdd _ j)) (fun _ b => z₀ (Fin.natAdd _ b))
        (Ici 0) ∧
      (∃ φ i, c.IsTrajectoryOn 0 φ i (Ici 0) ∧ D.Q₁' *ᵥ (Fin.append (φ 0) (i 0) - z₀) = x₀) ∧
      ∃ C' : ℝ, 0 < C' ∧ ∀ φ i, c.IsTrajectoryOn 0 φ i (Ici 0) →
        D.Q₁' *ᵥ (Fin.append (φ 0) (i 0) - z₀) = x₀ → ∀ t ≥ 0,
          C' * Real.exp (ε * t) ≤ ‖WithLp.toLp 2 (Fin.append (φ t) (i t) - z₀)‖ := by
  have hs := uniqueDiffOn_Ici (0 : ℝ)
  obtain ⟨⟨z, hz, h0⟩, C', hC', hb⟩ := exists_mul_exp_le_norm D heq hC hx
  refine ⟨?_, ⟨fun t j => z t (Fin.castAdd _ j), fun t b => z t (Fin.natAdd _ b), ?_, ?_⟩,
    C', hC', fun φ i h h₀ t ht => hb _ ((isTrajectoryOn_iff hc hs).1 h) h₀ t ht⟩
  · rw [isTrajectoryOn_iff hc hs]
    simpa only [Fin.append_castAdd_natAdd] using heq.isSolutionOn (Ici 0)
  · rw [isTrajectoryOn_iff hc hs]
    simpa only [Fin.append_castAdd_natAdd] using hz
  · simpa only [Fin.append_castAdd_natAdd] using h0

/-- **Growth of a circuit trajectory, structured certificate.** The conclusions of
`exists_mul_exp_le_norm_of_decoupling` for an accepted structured decoupling `d`, an exactly
checked equilibrium `z₀` (`isEquilibriumSparse`) and a growth bound for the checked reduced
matrix `d.A`; the differential coordinates are the first `d.k` rows of `d.Uᵢ`. -/
theorem exists_mul_exp_le_norm_of_sparseChecks {d : SparseDecouplingCert} {z₀ : List ℚ}
    (hc : c.check = true) (hd : d.check c.size c.eSparse c.fSparse = true)
    (hz : isEquilibriumSparse c.size c.fSparse c.bList z₀ = true) {x₀ : Fin d.k → ℝ} {C ε : ℝ}
    (hC : 0 < C) (hx : ∀ t ≥ 0, C * Real.exp (ε * t) ≤
      ‖WithLp.toLp 2 (NormedSpace.exp (t • realOfRows d.k d.k d.A) *ᵥ x₀)‖) :
    c.IsTrajectoryOn 0 (fun _ j => realOfList c.size z₀ (Fin.castAdd _ j))
        (fun _ b => realOfList c.size z₀ (Fin.natAdd _ b)) (Ici 0) ∧
      (∃ φ i, c.IsTrajectoryOn 0 φ i (Ici 0) ∧
        realOfSparse d.k c.size d.Uᵢ *ᵥ (Fin.append (φ 0) (i 0) - realOfList c.size z₀) = x₀) ∧
      ∃ C' : ℝ, 0 < C' ∧ ∀ φ i, c.IsTrajectoryOn 0 φ i (Ici 0) →
        realOfSparse d.k c.size d.Uᵢ *ᵥ (Fin.append (φ 0) (i 0) - realOfList c.size z₀) = x₀ →
        ∀ t ≥ 0, C' * Real.exp (ε * t) ≤
          ‖WithLp.toLp 2 (Fin.append (φ t) (i t) - realOfList c.size z₀)‖ := by
  have := exists_mul_exp_le_norm_of_decoupling hc
    (SparseDecouplingCert.toDecoupling mna_E_eq mna_F_eq hd)
    (isEquilibrium_of_isEquilibriumSparse mna_F_eq rfl hz) hC
    (by rw [SparseDecouplingCert.A_toDecoupling]; exact hx)
  rwa [SparseDecouplingCert.Q₁'_toDecoupling] at this

end Cslib.Electrical.Netlist

namespace Cslib.Electrical.Text

/-- An untrusted lower bound on growth relative to the operating point. -/
structure NetlistInstabilityCert where
  /-- The structured index-one decoupling of the modified nodal equations. -/
  dec : SparseDecouplingCert
  /-- The operating point: all node potentials, then all branch currents. -/
  z₀ : List ℚ
  /-- The symmetric (indefinite) matrix of the instability certificate for `dec.A`. -/
  P : List (List ℚ)
  /-- The rate, the reduced initial state and the `LDLᵀ` witness for
  `-((A - ε • 1)ᵀ P + P (A - ε • 1))`. -/
  inst : InstabilityCert

/-- Whether `cert` is accepted for the circuit `c`: the netlist is well formed, and the
decoupling, the operating point and the growth bound are accepted at the given rate. -/
@[expose] def NetlistInstabilityCert.check (cert : NetlistInstabilityCert) (c : Netlist) : Bool :=
  c.check && cert.dec.check c.size c.eSparse c.fSparse &&
    isEquilibriumSparse c.size c.fSparse c.bList cert.z₀ &&
    cert.inst.check cert.dec.k cert.dec.A cert.P

/-- Check a growth lower bound at any rate. A negative rate allows convergence. -/
@[expose] def checkGrowthBoundText (s : String) (cert : NetlistInstabilityCert) : Bool :=
  match parse s with
  | .ok P => cert.check P.netlist
  | .error _ => false

/-- Certify failure to converge to the operating point, including the zero-rate case. -/
@[expose] def checkInstabilityText (s : String) (cert : NetlistInstabilityCert) : Bool :=
  decide (0 ≤ cert.inst.rate) && checkGrowthBoundText s cert

/-- **The guarantee of an accepted growth lower bound** for a netlist `P`, with the
operating point `z₀ = cert.z₀`, the differential coordinates given by the first `cert.dec.k`
rows of `cert.dec.Uᵢ`, the certified reduced state `x₀ = cert.inst.x₀` and the rate
`ε = cert.inst.rate`:

1. `z₀` is a constant trajectory with zero input (the DC operating point);
2. some trajectory on `[0, ∞)` with zero input has the differential state
   `Uᵢ₁ ((φ 0, i 0) - z₀) = x₀`;
3. for a constant `C > 0`, every trajectory on `[0, ∞)` with zero input and that differential
   state satisfies `C exp (ε t) ≤ ‖(φ t, i t) - z₀‖` for `t ≥ 0`, in the Euclidean norm of all
   node potentials and branch currents. -/
@[expose] def NetlistInstabilityCert.Guarantee (cert : NetlistInstabilityCert)
    (P : ParsedNetlist) : Prop :=
  P.netlist.IsTrajectoryOn 0 (fun _ j => realOfList P.netlist.size cert.z₀ (Fin.castAdd _ j))
      (fun _ b => realOfList P.netlist.size cert.z₀ (Fin.natAdd _ b)) (Ici 0) ∧
    (∃ φ i, P.netlist.IsTrajectoryOn 0 φ i (Ici 0) ∧
      realOfSparse cert.dec.k P.netlist.size cert.dec.Uᵢ *ᵥ
          (Fin.append (φ 0) (i 0) - realOfList P.netlist.size cert.z₀) =
        realOfList cert.dec.k cert.inst.x₀) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ φ i, P.netlist.IsTrajectoryOn 0 φ i (Ici 0) →
      realOfSparse cert.dec.k P.netlist.size cert.dec.Uᵢ *ᵥ
          (Fin.append (φ 0) (i 0) - realOfList P.netlist.size cert.z₀) =
        realOfList cert.dec.k cert.inst.x₀ →
      ∀ t ≥ 0, C * Real.exp (cert.inst.rate * t) ≤
        ‖WithLp.toLp 2 (Fin.append (φ t) (i t) - realOfList P.netlist.size cert.z₀)‖

/-- The guarantee holds when the growth bound is accepted for the netlist. -/
theorem NetlistInstabilityCert.guarantee_of_check {cert : NetlistInstabilityCert}
    {P : ParsedNetlist} (h : cert.check P.netlist = true) : cert.Guarantee P := by
  simp only [NetlistInstabilityCert.check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, hd⟩, hz⟩, hl⟩ := h
  exact Netlist.exists_mul_exp_le_norm_of_sparseChecks hc hd hz
    (InstabilityCert.sqrt_pos_of_check hl)
    fun _ ht => InstabilityCert.sqrt_mul_exp_le_norm_of_check hl ht

/-- The growth checker certifies the lower bound for the circuit parsed from the text. -/
theorem exists_parse_of_checkGrowthBoundText {s : String} {cert : NetlistInstabilityCert}
    (h : checkGrowthBoundText s cert = true) : ∃ P, parse s = .ok P ∧ cert.Guarantee P := by
  unfold checkGrowthBoundText at h
  split at h
  · rename_i P hP
    exact ⟨P, hP, NetlistInstabilityCert.guarantee_of_check h⟩
  · exact absurd h Bool.false_ne_true

/-- Accepted instability certificates always supply the nonnegative rate needed by
`NetlistInstabilityCert.Guarantee.exists_not_tendsto`. -/
theorem exists_parse_of_checkInstabilityText {s : String} {cert : NetlistInstabilityCert}
    (h : checkInstabilityText s cert = true) :
    ∃ P, parse s = .ok P ∧ 0 ≤ cert.inst.rate ∧ cert.Guarantee P := by
  rw [checkInstabilityText, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨P, hp, hg⟩ := exists_parse_of_checkGrowthBoundText h.2
  exact ⟨P, hp, h.1, hg⟩

namespace NetlistInstabilityCert

variable {cert : NetlistInstabilityCert} {P : ParsedNetlist}

/-- **No convergence to the operating point.** Under the guarantee with a nonnegative rate,
some trajectory of the circuit with zero input does not converge to the operating point. -/
theorem Guarantee.exists_not_tendsto (hg : cert.Guarantee P) (hε : 0 ≤ cert.inst.rate) :
    ∃ φ i, P.netlist.IsTrajectoryOn 0 φ i (Ici 0) ∧
      ¬Tendsto (fun t => Fin.append (φ t) (i t)) atTop
        (𝓝 (realOfList P.netlist.size cert.z₀)) := by
  obtain ⟨-, ⟨φ, i, hφ, h0⟩, C, hC, hb⟩ := hg
  refine ⟨φ, i, hφ, fun ht => ?_⟩
  have hn : Tendsto (fun t => ‖WithLp.toLp 2 (Fin.append (φ t) (i t) -
      realOfList P.netlist.size cert.z₀)‖) atTop (𝓝 0) := by
    have := ((PiLp.continuous_toLp 2 _).tendsto _).comp (ht.sub_const
      (realOfList P.netlist.size cert.z₀))
    rw [sub_self] at this
    simpa using this.norm
  obtain ⟨t, hlt, ht₀⟩ :=
    ((hn.eventually (gt_mem_nhds hC)).and (eventually_ge_atTop (0 : ℝ))).exists
  have := hb φ i hφ h0 t ht₀
  have he : 1 ≤ Real.exp (cert.inst.rate * t) := Real.one_le_exp (by positivity)
  nlinarith

/-- **An unbounded trajectory.** Under the guarantee with a positive rate, some trajectory of the
circuit with zero input tends to infinity in the Euclidean norm of all node potentials and
branch currents. -/
theorem Guarantee.exists_tendsto_norm_atTop (hg : cert.Guarantee P) (hε : 0 < cert.inst.rate) :
    ∃ φ i, P.netlist.IsTrajectoryOn 0 φ i (Ici 0) ∧
      Tendsto (fun t => ‖WithLp.toLp 2 (Fin.append (φ t) (i t))‖) atTop atTop := by
  obtain ⟨-, ⟨φ, i, hφ, h0⟩, C, hC, hb⟩ := hg
  refine ⟨φ, i, hφ, ?_⟩
  have hg : Tendsto (fun t : ℝ => C * Real.exp (cert.inst.rate * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (Rat.cast_pos.2 hε))).const_mul_atTop
      hC
  have hd : Tendsto (fun t => ‖WithLp.toLp 2 (Fin.append (φ t) (i t) -
      realOfList P.netlist.size cert.z₀)‖) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hb φ i hφ h0 t ht)
      hg
  refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right atTop
    (-‖WithLp.toLp 2 (realOfList P.netlist.size cert.z₀)‖) hd)
  have := norm_sub_le (WithLp.toLp 2 (Fin.append (φ t) (i t)))
    (WithLp.toLp 2 (realOfList P.netlist.size cert.z₀))
  rw [← WithLp.toLp_sub] at this
  linarith

/-- **Consistency with the stability checker.** If a stability certificate `stab` and an
instability certificate `cert` are both accepted for the same netlist, the rate of `cert` is
negative: every trajectory converges to the stable operating point
(`NetlistCert.Guarantee.tendsto`), the constant one too, so the two operating points agree, and
then no trajectory can stay away from it at a nonnegative rate. -/
theorem rate_neg_of_check {stab : NetlistCert} {c : Netlist} (hs : stab.check c = true)
    (hu : cert.check c = true) : cert.inst.rate < 0 := by
  by_contra hε
  let P : ParsedNetlist := ⟨c, [], [], []⟩
  have hs' : stab.Guarantee P := NetlistCert.guarantee_of_check hs
  have hg : cert.Guarantee P := guarantee_of_check hu
  have hz : realOfList c.size cert.z₀ = realOfList c.size stab.z₀ := by
    have := hs'.tendsto hg.1
    simp only [Fin.append_castAdd_natAdd] at this
    exact tendsto_nhds_unique tendsto_const_nhds this
  obtain ⟨φ, i, hφ, hn⟩ := hg.exists_not_tendsto (not_lt.1 hε)
  rw [hz] at hn
  exact hn (hs'.tendsto hφ)

end NetlistInstabilityCert

/-- The stability and instability checkers never both accept the same text. -/
theorem checkInstabilityText_eq_false_of_checkText {s : String} {stab : NetlistCert}
    {cert : NetlistInstabilityCert} (hs : checkText s stab = true) :
    checkInstabilityText s cert = false := by
  refine Bool.eq_false_iff.2 fun hu => ?_
  rw [checkInstabilityText, Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨hε, hc⟩ := hu
  unfold checkText at hs
  unfold checkGrowthBoundText at hc
  cases hp : parse s with
  | error _ => simp [hp] at hs
  | ok P =>
    rw [hp] at hs hc
    exact (not_le.2 (NetlistInstabilityCert.rate_neg_of_check hs hc)) hε

end Cslib.Electrical.Text
