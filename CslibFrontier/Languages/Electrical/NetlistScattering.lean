/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.GaussianRational
public import CslibFrontier.Algorithms.LinearAlgebra.PencilCertificate
public import CslibFrontier.Languages.Electrical.FosterReactance
public import CslibFrontier.Languages.Electrical.LosslessModes
public import CslibFrontier.Languages.Electrical.PortWiring.GroundReferenced
public import CslibFrontier.Languages.Electrical.Scattering
import CslibFrontier.Languages.Electrical.PortWiring.TwoPort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The scattering parameters of a netlist at one frequency

A netlist `c` with ports `ports` has, at a complex frequency `s`, the phasor port behaviour
`Netlist.PhasorPortBehavior c ports s` of `CslibFrontier.Languages.Electrical.PhasorCircuit`: the
port voltages `V` and inward port currents `I` of its phasor solutions with zero input. The
**impedance matrix**, the **scattering matrix** (reference impedance `z0`) and, for two-ports, the
**transmission (`ABCD`) matrix** of the netlist at `s` are the matrices describing exactly this
relation (`Cslib.Electrical.Netlist.HasImpedanceAt`, `Netlist.HasScatteringAt`,
`Netlist.HasABCDAt`). Each is unique when it exists (`Netlist.HasScatteringAt.unique`, for a
reference impedance `z0 ≠ 0`; `impedance_ext` and `TwoPort.abcd_ext` for the others).

## Agreement with the conversions

The scattering description of the netlist is the conversion of its impedance or `ABCD`
description by the formulas of `CslibFrontier.Languages.Electrical.Scattering`, under the same
invertibility hypotheses, and conversely:

* `Netlist.HasImpedanceAt.hasScatteringAt`: `S = (Z - z0 1)(Z + z0 1)⁻¹` (for `z0 ≠ 0`);
  `Netlist.HasScatteringAt.hasImpedanceAt`: `Z = z0 (1 + S)(1 - S)⁻¹`;
* `Netlist.HasABCDAt.hasScatteringAt` and `Netlist.HasScatteringAt.hasABCDAt`: the closed forms
  `TwoPort.ofABCD` and `TwoPort.toABCD` (for `z0 ≠ 0`);
* `Netlist.ImpedanceAt.hasScatteringAt`: a one-port with impedance `z`
  (`Netlist.ImpedanceAt` of `CslibFrontier.Languages.Electrical.FosterReactance`, which is the
  one-port impedance matrix: `Netlist.impedanceAt_iff_hasImpedanceAt`) has reflection coefficient
  `(z - z0) / (z + z0)` (for `z0 ≠ 0` and `z + z0 ≠ 0`).

**Cascades.** If a netlist `N` is joined, by a checked decomposition, from two parts whose
ports are referenced to the ground, the second port of the first wired to the first port of the
second, then its scattering matrix is the Redheffer star product of the parts' scattering
matrices (`Netlist.HasScatteringAt.star`) and its `ABCD` matrix is the product of theirs
(`Netlist.HasABCDAt.mul`). The wiring step is the phasor cascade theorem
`Text.Decomposition.phasorPortBehavior_iff_cascade` of
`CslibFrontier.Languages.Electrical.PortWiring.TwoPort` (part of
cslib-community/cslib-frontier#9014). In the last clients below, the `ABCD` matrix of the T pad
followed by the LC section is the product of the stages' certified matrices, and a certificate
for the wired netlist itself gives the same matrix.

## Certified port matrices at a Gaussian-rational frequency

With zero input, the phasor equations of `c.withPorts ports` are the pencil
`(s E - F) z = 0` (`Netlist.pencilAt` of `CslibFrontier.Languages.Electrical.LosslessModes`) of
the modified nodal equations `E ż = F z + G u + b` of
`CslibFrontier.Languages.Electrical.LinearCircuit`, for the unknowns `z = (φ, i)`
(`Netlist.isPhasor_zero_iff`), and the port voltages and currents are rows applied to `z`
(`Netlist.phasorPortBehavior_iff`). So a port matrix `M` relating chosen free signals `f` to
dependent signals `g` (`g = M f`) has a certificate in the style of `Netlist.PortCert`: solutions
`D` of the pencil with unit free signals, and multipliers `W` combining the equations into
`g - M f` (`Cslib.LinearAlgebra.PencilCert`, `PencilCert.exists_iff` in
`CslibFrontier.Algorithms.LinearAlgebra.PencilCertificate`). Over the Gaussian
rationals `ℚ(i)` at `s = σ` (`Netlist.pencilEval`) the checks are exact and decided by the
kernel, and give the impedance matrix (`Netlist.hasImpedanceAt_of_pencilCert`) or the `ABCD`
matrix (`Netlist.hasABCDAt_of_pencilCert`) of the netlist at `toComplex σ`. The certificates in
the clients are computed outside Lean; only the checks are trusted.

## Main definitions

* `Cslib.Electrical.Netlist.HasImpedanceAt`, `Netlist.HasScatteringAt`, `Netlist.HasABCDAt`.
* `Cslib.Electrical.Netlist.pencilEval`, `Netlist.portVoltageRows`, `Netlist.portCurrentRows`,
  `Netlist.abcdFreeRows`, `Netlist.abcdDepRows`.

## Main results

* `Netlist.isPhasor_zero_iff`, `Netlist.phasorPortBehavior_iff`: the phasor port behaviour
  through the pencil.
* `Netlist.hasImpedanceAt_of_pencilCert`, `Netlist.hasABCDAt_of_pencilCert`: certified port
  matrices over `ℚ(i)`.
* `Netlist.impedanceAt_iff_hasImpedanceAt`, `Netlist.ImpedanceAt.hasScatteringAt`: one-ports.
* `Netlist.HasScatteringAt.star`, `Netlist.HasABCDAt.mul`: cascades of netlists.

## References

The conversions and the cascade product are those of `CslibFrontier.Languages.Electrical.Scattering`
and `CslibFrontier.Languages.Electrical.TwoPort` ([Pozar2012], [DesoerKuh1969]); the statements
connecting them to netlists and the pencil certificate are not taken from a source.
-/

public section

open Matrix Complex
open Cslib.LinearAlgebra (toComplex toComplex_apply PencilCert)

namespace Cslib.Electrical

namespace Netlist

/-! ### Port matrices of a netlist at a complex frequency -/

section PortMatrices

variable (c : Netlist) {n : ℕ} (ports : Fin n → Port) (s : ℂ)

/-- The netlist `c` with ports `ports` **has impedance matrix `Z` at `s`**: its phasor port
behaviour at `s` is exactly `V = Z I`. -/
@[expose] def HasImpedanceAt (Z : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ V I, c.PhasorPortBehavior ports s V I ↔ SatisfiesImpedance Z V I

/-- The netlist `c` with ports `ports` **has scattering matrix `S` at `s`** for the reference
impedance `z0`: its phasor port behaviour at `s` is exactly `V - z0 I = S (V + z0 I)`. -/
@[expose] def HasScatteringAt (z0 : ℂ) (S : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ V I, c.PhasorPortBehavior ports s V I ↔ SatisfiesScattering z0 S V I

variable {c ports s}

/-- A netlist has at most one scattering matrix at `s` for a reference impedance `z0 ≠ 0`. -/
theorem HasScatteringAt.unique {z0 : ℂ} (hz0 : z0 ≠ 0) {S S' : Matrix (Fin n) (Fin n) ℂ}
    (h : c.HasScatteringAt ports s z0 S) (h' : c.HasScatteringAt ports s z0 S') : S = S' :=
  scattering_ext hz0 fun V I => (h V I).symm.trans (h' V I)

/-- **The scattering matrix of a netlist is the conversion of its impedance matrix**,
`S = (Z - z0 1)(Z + z0 1)⁻¹`, when `z0 ≠ 0` and `det (Z + z0 1) ≠ 0`. -/
theorem HasImpedanceAt.hasScatteringAt {Z : Matrix (Fin n) (Fin n) ℂ}
    (h : c.HasImpedanceAt ports s Z) {z0 : ℂ} (hz0 : z0 ≠ 0) (hZ : (Z + z0 • 1).det ≠ 0) :
    c.HasScatteringAt ports s z0 (scatteringOfImpedance z0 Z) :=
  fun V I => (h V I).trans (satisfiesScattering_scatteringOfImpedance_iff hz0 hZ V I).symm

/-- **The impedance matrix of a netlist is the conversion of its scattering matrix**,
`Z = z0 (1 + S)(1 - S)⁻¹`, when `det (1 - S) ≠ 0`. -/
theorem HasScatteringAt.hasImpedanceAt {z0 : ℂ} {S : Matrix (Fin n) (Fin n) ℂ}
    (h : c.HasScatteringAt ports s z0 S) (hS : (1 - S).det ≠ 0) :
    c.HasImpedanceAt ports s (impedanceOfScattering z0 S) :=
  fun V I => (h V I).trans (eq_impedanceOfScattering_mulVec_iff hS V I).symm

end PortMatrices

section TwoPorts

/-- The two-port netlist `c` **has transmission matrix `M` at `s`**: its phasor port behaviour at
`s` is exactly `(V₁, I₁) = M (V₂, -I₂)`. -/
@[expose] def HasABCDAt (c : Netlist) (ports : Fin 2 → Port) (s : ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ V I, c.PhasorPortBehavior ports s V I ↔ TwoPort.SatisfiesABCD M V I

variable {c : Netlist} {ports : Fin 2 → Port} {s z0 : ℂ}

/-- **The scattering matrix of a two-port netlist is the conversion of its `ABCD` matrix**
(`TwoPort.ofABCD`), when `z0 ≠ 0` and `A + B / z0 + C z0 + D ≠ 0`. -/
theorem HasABCDAt.hasScatteringAt {M : Matrix (Fin 2) (Fin 2) ℂ} (h : c.HasABCDAt ports s M)
    (hz0 : z0 ≠ 0) (hM : M 0 0 + M 0 1 / z0 + M 1 0 * z0 + M 1 1 ≠ 0) :
    c.HasScatteringAt ports s z0 (TwoPort.ofABCD z0 M) :=
  fun V I => (h V I).trans (TwoPort.satisfiesScattering_ofABCD_iff hz0 hM V I).symm

/-- **The `ABCD` matrix of a two-port netlist is the conversion of its scattering matrix**
(`TwoPort.toABCD`), when `z0 ≠ 0` and `S₂₁ ≠ 0`. -/
theorem HasScatteringAt.hasABCDAt {S : Matrix (Fin 2) (Fin 2) ℂ}
    (h : c.HasScatteringAt ports s z0 S) (hz0 : z0 ≠ 0) (hS : S 1 0 ≠ 0) :
    c.HasABCDAt ports s (TwoPort.toABCD z0 S) :=
  fun V I => (h V I).trans (TwoPort.satisfiesABCD_toABCD_iff hz0 hS V I).symm

variable {N : Text.ParsedNetlist} {D : Text.Decomposition} {p q : Fin D.parts.length}
  {ports : Fin D.parts.length → Fin 2 → Port} {x₁ x₂ x₃ : ℕ}

/-- **The scattering matrix of a cascade of netlists is the star product.** Let `N` be joined by
the checked decomposition `D` from the two parts `p` and `q`, whose ports are referenced to the
ground, the second port of `p` (at node `x₂`) wired to the first port of `q`, with scattering
matrices `SA` and `SB` at `s`. Then `N`, with ports at `x₁` and `x₃`, has the scattering matrix
`SA ⋆ SB` (`TwoPort.star`), when `z0 ≠ 0` and `1 - SA₂₂ SB₁₁ ≠ 0`. -/
theorem HasScatteringAt.star {SA SB : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : (D.part p).netlist.HasScatteringAt (ports p) s z0 SA)
    (hB : (D.part q).netlist.HasScatteringAt (ports q) s z0 SB) (h : D.check N = true)
    (hall : ∀ r, r = p ∨ r = q)
    (hgr : ∀ r, Text.Decomposition.GroundReferenced (D.part r) (ports r))
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0) (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hpA : (fun j => (ports p j).rename (D.part p).node) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (hpB : (fun j => (ports q j).rename (D.part q).node) = ![⟨x₂, 0⟩, ⟨x₃, 0⟩])
    (hz0 : z0 ≠ 0) (hd : 1 - SA 1 1 * SB 0 0 ≠ 0) :
    N.netlist.HasScatteringAt ![⟨x₁, 0⟩, ⟨x₃, 0⟩] s z0 (TwoPort.star SA SB) := by
  intro V I
  rw [Text.Decomposition.phasorPortBehavior_iff_cascade h hall hgr h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hpA hpB,
    TwoPort.satisfiesScattering_star_iff hz0 hd]
  simp only [TwoPort.cascade, hA _ _, hB _ _]

/-- **The `ABCD` matrix of a cascade of netlists is the product.** In the setting of
`HasScatteringAt.star`, if the parts have the `ABCD` matrices `MA` and `MB` at `s`, then `N`, with
ports at `x₁` and `x₃`, has the `ABCD` matrix `MA * MB`. -/
theorem HasABCDAt.mul {MA MB : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : (D.part p).netlist.HasABCDAt (ports p) s MA)
    (hB : (D.part q).netlist.HasABCDAt (ports q) s MB) (h : D.check N = true)
    (hall : ∀ r, r = p ∨ r = q)
    (hgr : ∀ r, Text.Decomposition.GroundReferenced (D.part r) (ports r))
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0) (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hpA : (fun j => (ports p j).rename (D.part p).node) = ![⟨x₁, 0⟩, ⟨x₂, 0⟩])
    (hpB : (fun j => (ports q j).rename (D.part q).node) = ![⟨x₂, 0⟩, ⟨x₃, 0⟩]) :
    N.netlist.HasABCDAt ![⟨x₁, 0⟩, ⟨x₃, 0⟩] s (MA * MB) := by
  intro V I
  rw [Text.Decomposition.phasorPortBehavior_iff_cascade h hall hgr h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hpA hpB,
    TwoPort.satisfiesABCD_mul_iff]
  simp only [TwoPort.cascade, hA _ _, hB _ _]

end TwoPorts

/-! ### The phasor equations as a matrix pencil -/

section Pencil

variable (c : Netlist)

/-- The pencil `X E - F` (`Netlist.pencil`) evaluated at `σ` in a commutative `ℚ`-algebra, with
computable entries `σ E - F`, so that the kernel decides checks on it over `ℚ(i)`
(`pencilEval_eq_map`). Over `ℂ` it is `Netlist.pencilAt`. -/
@[expose] def pencilEval {K : Type*} [CommRing K] [Algebra ℚ K] (σ : K) :
    Matrix (Fin c.size) (Fin c.size) K :=
  Matrix.of fun r j => σ * algebraMap ℚ K (c.eEntry r j) - algebraMap ℚ K (c.fEntry r j)

/-- `pencilEval σ` is the pencil `X E - F` with `σ` substituted for `X`. -/
theorem pencilEval_eq_map {K : Type*} [CommRing K] [Algebra ℚ K] (σ : K) :
    c.pencilEval σ = c.pencil.map (Polynomial.aeval σ) := by
  ext r j
  simp only [pencilEval, pencil, of_apply, map_apply, map_sub, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X]
  ring

/-- The rows of the port voltages `φ_pos - φ_neg` on the unknowns of `c.withPorts ports`. -/
@[expose] def portVoltageRows {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ}
    (ports : Fin n → Port) : Matrix (Fin n) (Fin (c.withPorts ports).size) K :=
  Matrix.of fun k j =>
    algebraMap ℚ K (vrow (c.withPorts ports).nodes (ports k).pos (ports k).neg j)

/-- The rows of the port currents, the potentials of the port nodes, on the unknowns of
`c.withPorts ports`. -/
@[expose] def portCurrentRows {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ}
    (ports : Fin n → Port) : Matrix (Fin n) (Fin (c.withPorts ports).size) K :=
  Matrix.of fun k j => algebraMap ℚ K (vrow (c.withPorts ports).nodes (c.portNode k) 0 j)

variable {c}

/-- The phasor law of an element with zero input is the stamped pencil equation of its row. -/
private theorem Element.phasorLaw_zero_iff {n m : ℕ} (e : Element) (s v i : ℂ) (φ : Fin n → ℂ) :
    e.PhasorLaw s v i φ (0 : Fin m → ℂ) ↔
      s * ((e.stamp.eV : ℂ) * v + (e.stamp.eI : ℂ) * i) -
        ((e.stamp.fV : ℂ) * v + (e.stamp.fI : ℂ) * i +
          (e.stamp.fC : ℂ) * (potential φ e.stamp.cp - potential φ e.stamp.cn)) = 0 := by
  have h0 : ∀ o : Option ℕ, inputValue (0 : Fin m → ℂ) o = 0 := by
    rintro (_ | k) <;> simp [inputValue]
  cases e <;>
  · simp only [Element.PhasorLaw, Element.stamp, h0, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
    constructor <;> intro h <;> first | linear_combination h | linear_combination -h

/-- **Phasor solutions with zero input are the kernel of the pencil** `s E - F`. -/
theorem isPhasor_zero_iff {s : ℂ} {φ : Fin c.nodes → ℂ} {i : Fin c.branches.length → ℂ} :
    c.IsPhasor s 0 φ i ↔ c.pencilAt s *ᵥ Fin.append φ i = 0 := by
  rw [funext_iff, Fin.forall_fin_add]
  simp only [Pi.zero_apply, pencilAt_mulVec_castAdd, pencilAt_mulVec_natAdd]
  exact ⟨fun h => ⟨h.kcl, fun b => (Element.phasorLaw_zero_iff _ _ _ _ _).1 (h.law b)⟩,
    fun h => ⟨h.1, fun b => (Element.phasorLaw_zero_iff _ _ _ _ _).2 (h.2 b)⟩⟩

/-- **The phasor port behaviour through the pencil**: `(V, I)` is a phasor port behaviour at `s`
exactly when some `z` in the kernel of the pencil of `c.withPorts ports` has port voltages `V`
and port currents `I`. -/
theorem phasorPortBehavior_iff {n : ℕ} {ports : Fin n → Port} {s : ℂ} {V I : Fin n → ℂ} :
    c.PhasorPortBehavior ports s V I ↔
      ∃ z, (c.withPorts ports).pencilAt s *ᵥ z = 0 ∧ c.portVoltageRows ports *ᵥ z = V ∧
        c.portCurrentRows ports *ᵥ z = I := by
  have hV : ∀ (φ : Fin (c.withPorts ports).nodes → ℂ)
      (i : Fin (c.withPorts ports).branches.length → ℂ) k,
      (c.portVoltageRows ports *ᵥ Fin.append φ i) k =
        potential φ (ports k).pos - potential φ (ports k).neg := by
    intro φ i k
    simp only [mulVec, dotProduct, portVoltageRows, of_apply, eq_ratCast, sum_vrow]
  have hI : ∀ (φ : Fin (c.withPorts ports).nodes → ℂ)
      (i : Fin (c.withPorts ports).branches.length → ℂ) k,
      (c.portCurrentRows ports *ᵥ Fin.append φ i) k = potential φ (c.portNode k) := by
    intro φ i k
    simp only [mulVec, dotProduct, portCurrentRows, of_apply, eq_ratCast, sum_vrow]
    simp [potential]
  constructor
  · rintro ⟨φ, i, h, hk⟩
    refine ⟨Fin.append φ i, isPhasor_zero_iff.1 h, funext fun k => ?_, funext fun k => ?_⟩
    · rw [hV, (hk k).1]
    · rw [hI, (hk k).2]
  · rintro ⟨z, hz, rfl, rfl⟩
    rw [← Fin.append_castAdd_natAdd (f := z)] at hz ⊢
    exact ⟨_, _, isPhasor_zero_iff.2 hz, fun k => ⟨hV _ _ k, hI _ _ k⟩⟩

end Pencil

end Netlist

/-! ### Certificates for port matrices -/

namespace Netlist

variable {c : Netlist}

/-- The pencil over `ℚ(i)` at `σ` maps to the pencil over `ℂ` at `toComplex σ`. -/
private theorem pencilEval_map (σ : QuadraticAlgebra ℚ (-1) 0) :
    (c.pencilEval σ).map toComplex = c.pencilAt (toComplex σ) := by
  ext r j
  simp [pencilEval, pencilAt_apply, AlgHom.commutes]

private theorem rows_map {n : ℕ} {ports : Fin n → Port} :
    (c.portVoltageRows ports).map toComplex = c.portVoltageRows ports ∧
      (c.portCurrentRows ports).map toComplex = c.portCurrentRows ports := by
  constructor <;> ext k j <;> simp [portVoltageRows, portCurrentRows, AlgHom.commutes]

/-- The free and dependent signals as rows: `g = M f` on the port behaviour. -/
private theorem hasPortMatrix_of_valid {n : ℕ} {ports : Fin n → Port}
    {σ : QuadraticAlgebra ℚ (-1) 0}
    {Fr Gr : Matrix (Fin n) (Fin (c.withPorts ports).size) (QuadraticAlgebra ℚ (-1) 0)}
    {M : Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ (-1) 0)}
    {cert : PencilCert (QuadraticAlgebra ℚ (-1) 0) _ _ n}
    (h : cert.Valid ((c.withPorts ports).pencilEval σ) Fr Gr M) (f g : Fin n → ℂ) :
    (∃ z, (c.withPorts ports).pencilAt (toComplex σ) *ᵥ z = 0 ∧
      Fr.map toComplex *ᵥ z = f ∧ Gr.map toComplex *ᵥ z = g) ↔
      g = M.map toComplex *ᵥ f := by
  have := Cslib.LinearAlgebra.PencilCert.exists_iff
    (Cslib.LinearAlgebra.PencilCert.Valid.map h toComplex.toRingHom) f g
  rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pencilEval_map] at this

/-- **A certified impedance matrix.** A valid pencil certificate over `ℚ(i)` at `σ`, with the
port currents free and the port voltages dependent, proves that the netlist has the impedance
matrix `Z` at `toComplex σ`. -/
theorem hasImpedanceAt_of_pencilCert {n : ℕ} {ports : Fin n → Port}
    {σ : QuadraticAlgebra ℚ (-1) 0} {Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ (-1) 0)}
    {cert : PencilCert (QuadraticAlgebra ℚ (-1) 0) _ _ n}
    (h : cert.Valid ((c.withPorts ports).pencilEval σ) (c.portCurrentRows ports)
      (c.portVoltageRows ports) Z) :
    c.HasImpedanceAt ports (toComplex σ) (Z.map toComplex) := by
  intro V I
  rw [phasorPortBehavior_iff, SatisfiesImpedance, ← hasPortMatrix_of_valid h, rows_map.1,
    rows_map.2]
  exact exists_congr fun z => by tauto

/-- The free signals `(V₂, -I₂)` of the `ABCD` description, as rows. -/
@[expose] def abcdFreeRows (c : Netlist) {K : Type*} [CommRing K] [Algebra ℚ K]
    (ports : Fin 2 → Port) :
    Matrix (Fin 2) (Fin (c.withPorts ports).size) K :=
  Matrix.of ![c.portVoltageRows ports 1, -c.portCurrentRows ports 1]

/-- The dependent signals `(V₁, I₁)` of the `ABCD` description, as rows. -/
@[expose] def abcdDepRows (c : Netlist) {K : Type*} [CommRing K] [Algebra ℚ K]
    (ports : Fin 2 → Port) :
    Matrix (Fin 2) (Fin (c.withPorts ports).size) K :=
  Matrix.of ![c.portVoltageRows ports 0, c.portCurrentRows ports 0]

/-- **A certified `ABCD` matrix.** A valid pencil certificate over `ℚ(i)` at `σ`, with free
signals `(V₂, -I₂)` and dependent signals `(V₁, I₁)`, proves that the two-port netlist has the
transmission matrix `M` at `toComplex σ`. -/
theorem hasABCDAt_of_pencilCert {ports : Fin 2 → Port} {σ : QuadraticAlgebra ℚ (-1) 0}
    {M : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)}
    {cert : PencilCert (QuadraticAlgebra ℚ (-1) 0) _ _ 2}
    (h : cert.Valid ((c.withPorts ports).pencilEval σ) (c.abcdFreeRows ports)
      (c.abcdDepRows ports) M) :
    c.HasABCDAt ports (toComplex σ) (M.map toComplex) := by
  intro V I
  have hF : (c.abcdFreeRows ports).map toComplex =
      Matrix.of ![c.portVoltageRows ports 1, -c.portCurrentRows ports 1] := by
    ext k j
    fin_cases k <;> simp [abcdFreeRows, portVoltageRows, portCurrentRows, AlgHom.commutes]
  have hG : (c.abcdDepRows ports).map toComplex =
      Matrix.of ![c.portVoltageRows ports 0, c.portCurrentRows ports 0] := by
    ext k j
    fin_cases k <;> simp [abcdDepRows, portVoltageRows, portCurrentRows, AlgHom.commutes]
  rw [phasorPortBehavior_iff, TwoPort.SatisfiesABCD, ← hasPortMatrix_of_valid h, hF, hG]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  have e1 : (Matrix.of ![c.portVoltageRows ports 1, -c.portCurrentRows ports 1] : Matrix _ _ ℂ)
      *ᵥ z = ![(c.portVoltageRows ports *ᵥ z) 1, -(c.portCurrentRows ports *ᵥ z) 1] := by
    ext k
    fin_cases k <;> simp [mulVec, dotProduct]
  have e2 : (Matrix.of ![c.portVoltageRows ports 0, c.portCurrentRows ports 0] : Matrix _ _ ℂ)
      *ᵥ z = ![(c.portVoltageRows ports *ᵥ z) 0, (c.portCurrentRows ports *ᵥ z) 0] := by
    ext k
    fin_cases k <;> simp [mulVec, dotProduct]
  rw [e1, e2]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    simp only [funext_iff, Fin.forall_fin_two, cons_val_zero, cons_val_one, neg_inj] at h1 h2
    exact ⟨funext (Fin.forall_fin_two.2 ⟨h2.1, h1.1⟩), funext (Fin.forall_fin_two.2 ⟨h2.2, h1.2⟩)⟩

/-! ### One-ports -/

/-- The phasor port behaviour is closed under scaling. -/
private theorem PhasorPortBehavior.smul {n : ℕ} {ports : Fin n → Port} {s : ℂ} {V I : Fin n → ℂ}
    (h : c.PhasorPortBehavior ports s V I) (a : ℂ) :
    c.PhasorPortBehavior ports s (a • V) (a • I) := by
  obtain ⟨z, hz, rfl, rfl⟩ := phasorPortBehavior_iff.1 h
  exact phasorPortBehavior_iff.2 ⟨a • z, by rw [mulVec_smul, hz, smul_zero],
    mulVec_smul _ _ _, mulVec_smul _ _ _⟩

/-- **The one-port impedance is the `1 × 1` impedance matrix**: `Netlist.ImpedanceAt` (a solution
with unit current, and `V = z I` for every solution) says exactly that the phasor port behaviour is
`V = z I`. -/
theorem impedanceAt_iff_hasImpedanceAt {p : Port} {s z : ℂ} :
    c.ImpedanceAt p s z ↔ c.HasImpedanceAt (fun _ : Fin 1 => p) s !![z] := by
  have e : ∀ V I : Fin 1 → ℂ, SatisfiesImpedance !![z] V I ↔ V 0 = z * I 0 := by
    intro V I
    simp [SatisfiesImpedance, funext_iff, Fin.forall_fin_one, dotProduct]
  constructor
  · rintro ⟨h1, h2⟩ V I
    refine ⟨fun h => (e V I).2 (h2 V I h), fun h => ?_⟩
    have := h1.smul (I 0)
    convert this using 1 <;> funext k <;> fin_cases k
    · simp [(e V I).1 h, mul_comm]
    · simp
  · intro h
    refine ⟨(h _ _).2 ((e _ _).2 (by simp)), fun V I hVI => (e V I).1 ((h V I).1 hVI)⟩

/-- **The reflection coefficient of a one-port**: a one-port netlist with impedance `z` at `s`
has the `1 × 1` scattering matrix `(z - z0) / (z + z0)` for every reference impedance `z0 ≠ 0`
with `z + z0 ≠ 0`. -/
theorem ImpedanceAt.hasScatteringAt {p : Port} {s z : ℂ} (h : c.ImpedanceAt p s z) {z0 : ℂ}
    (hz0 : z0 ≠ 0) (hz : z + z0 ≠ 0) :
    c.HasScatteringAt (fun _ : Fin 1 => p) s z0 !![(z - z0) / (z + z0)] := by
  intro V I
  rw [impedanceAt_iff_hasImpedanceAt.1 h V I]
  simp only [SatisfiesImpedance, SatisfiesScattering, funext_iff, Fin.forall_fin_one, mulVec,
    dotProduct, Fin.sum_univ_one, of_apply, cons_val', empty_val',
    cons_val_fin_one, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h'
    rw [h']
    field_simp
  · intro h'
    field_simp at h'
    have h2 : 2 * z0 * (V 0 - z * I 0) = 0 := by linear_combination h'
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hz0))

end Netlist

/-! ### Clients -/

section Clients

open Netlist

/-- A matched `50 Ω` T attenuator (`9.5 dB`): series arms of `25 Ω` from each port to the centre
node `3`, and a `37.5 Ω` shunt arm to the ground. -/
private def tPad : Netlist :=
  ⟨3, 0, [⟨1, 3, .resistor 25⟩, ⟨3, 2, .resistor 25⟩, ⟨3, 0, .resistor (75 / 2)⟩]⟩

/-- Ports `(1, 0)` and `(2, 0)`. -/
private def tPadPorts : Fin 2 → Port := ![⟨1, 0⟩, ⟨2, 0⟩]

/-- The pad's impedance matrix, certified at `s = i / 2` (a resistive network has the same one at
every frequency). -/
private theorem tPad_hasImpedanceAt :
    tPad.HasImpedanceAt tPadPorts (toComplex ⟨0, 1 / 2⟩)
      ((!![⟨125 / 2, 0⟩, ⟨75 / 2, 0⟩; ⟨75 / 2, 0⟩, ⟨125 / 2, 0⟩] :
        Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)).map toComplex) :=
  hasImpedanceAt_of_pencilCert (cert := ⟨
    !![⟨125/2, 0⟩, ⟨75/2, 0⟩; ⟨75/2, 0⟩, ⟨125/2, 0⟩; ⟨75/2, 0⟩, ⟨75/2, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩,
      ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩; ⟨1, 0⟩, ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
    !![⟨125/2, 0⟩, ⟨75/2, 0⟩, ⟨75/2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨125/2, 0⟩,
      ⟨75/2, 0⟩; ⟨75/2, 0⟩, ⟨125/2, 0⟩, ⟨75/2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩,
      ⟨75/2, 0⟩, ⟨125/2, 0⟩]⟩) (by decide +kernel)

/-- The pad's `ABCD` matrix, certified at `s = i / 2`. -/
private theorem tPad_hasABCDAt :
    tPad.HasABCDAt tPadPorts (toComplex ⟨0, 1 / 2⟩)
      ((!![⟨5 / 3, 0⟩, ⟨200 / 3, 0⟩; ⟨2 / 75, 0⟩, ⟨5 / 3, 0⟩] :
        Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)).map toComplex) :=
  hasABCDAt_of_pencilCert (cert := ⟨
    !![⟨5/3, 0⟩, ⟨200/3, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩; ⟨1, 0⟩, ⟨25, 0⟩; ⟨2/75, 0⟩, ⟨5/3, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩;
      ⟨2/75, 0⟩, ⟨5/3, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩; ⟨2/75, 0⟩, ⟨2/3, 0⟩; ⟨2/75, 0⟩, ⟨5/3, 0⟩; ⟨0, 0⟩,
      ⟨-1, 0⟩],
    !![⟨0, 0⟩, ⟨-200/3, 0⟩, ⟨-25, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-5/3, 0⟩, ⟨2/3, 0⟩, ⟨0, 0⟩,
      ⟨-200/3, 0⟩; ⟨-1, 0⟩, ⟨-5/3, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2/75, 0⟩, ⟨2/75, 0⟩,
      ⟨-1, 0⟩, ⟨-5/3, 0⟩]⟩) (by decide +kernel)

/-- The two routes agree: the scattering matrix of the pad's impedance matrix, an inverse the
kernel never computes, is the closed form `ofABCD` of its `ABCD` matrix, `[[0, 1/3], [1/3, 0]]`
(matched, `S₂₁ = 1/3`). -/
private example :
    scatteringOfImpedance 50 ((!![⟨125 / 2, 0⟩, ⟨75 / 2, 0⟩; ⟨75 / 2, 0⟩, ⟨125 / 2, 0⟩] :
        Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)).map toComplex) =
      !![0, 1 / 3; 1 / 3, 0] := by
  have hS := tPad_hasImpedanceAt.hasScatteringAt (z0 := 50) (by norm_num) (by
    simp [det_fin_two]
    norm_num)
  have hS' := tPad_hasABCDAt.hasScatteringAt (z0 := 50) (by norm_num) (by
    simp
    norm_num)
  rw [hS.unique (by norm_num) hS']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TwoPort.ofABCD] <;> norm_num

/-- A lossless low-pass section: a series `50 H` inductor from node `1` to node `2` and a shunt
`1/50 F` capacitor at node `2`, with ports `(1, 0)` and `(2, 0)`. -/
private def lcSection : Netlist :=
  ⟨2, 0, [⟨1, 2, .inductor 50⟩, ⟨2, 0, .capacitor (1 / 50)⟩]⟩

/-- Its `ABCD` matrix at `s = i / 2` is `[[1 + s² L C, s L], [s C, 1]] = [[3/4, 25 i], [i/100, 1]]`.
-/
private theorem lcSection_hasABCDAt :
    lcSection.HasABCDAt tPadPorts (toComplex ⟨0, 1 / 2⟩)
      ((!![⟨3 / 4, 0⟩, ⟨0, 25⟩; ⟨0, 1 / 100⟩, ⟨1, 0⟩] :
        Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)).map toComplex) :=
  hasABCDAt_of_pencilCert (cert := ⟨
    !![⟨3/4, 0⟩, ⟨0, 25⟩; ⟨1, 0⟩, ⟨0, 0⟩; ⟨0, 1/100⟩, ⟨1, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩; ⟨0, 1/100⟩, ⟨1, 0⟩;
      ⟨0, 1/100⟩, ⟨0, 0⟩; ⟨0, 1/100⟩, ⟨1, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
    !![⟨0, 0⟩, ⟨0, -25⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -25⟩, ⟨0, 0⟩, ⟨0, -25⟩; ⟨-1, 0⟩, ⟨-1, 0⟩,
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩]⟩) (by decide +kernel)

/-- So its scattering matrix for `z0 = 50` is `ofABCD 50` of its `ABCD` matrix. -/
private example :
    lcSection.HasScatteringAt tPadPorts (toComplex ⟨0, 1 / 2⟩) 50
      (TwoPort.ofABCD 50 ((!![⟨3 / 4, 0⟩, ⟨0, 25⟩; ⟨0, 1 / 100⟩, ⟨1, 0⟩] :
        Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)).map toComplex)) := by
  refine lcSection_hasABCDAt.hasScatteringAt (by norm_num) ?_
  simp only [map_apply, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, toComplex_apply]
  intro h
  have := congrArg Complex.re h
  norm_num at this

/-- The pad followed by the section, wired as one netlist (nodes `1`, `2` and the pad's centre
`3`, the section's output `4`; ports `(1, 0)` and `(4, 0)`). -/
private def padThenSection : Netlist :=
  ⟨4, 0, [⟨1, 3, .resistor 25⟩, ⟨3, 2, .resistor 25⟩, ⟨3, 0, .resistor (75 / 2)⟩,
    ⟨2, 4, .inductor 50⟩, ⟨4, 0, .capacitor (1 / 50)⟩]⟩

/-- `padThenSection` split into the pad (nodes `1`, `2`, `3`) and the section (nodes `2`, `4`),
each with the ports `(1, 0)` and `(2, 0)`. -/
private def padThenSectionDec : Text.Decomposition where
  parts := [⟨⟨tPad, [1, 2], [1, 2, 3], []⟩, [0, 1, 2]⟩, ⟨⟨lcSection, [1, 2], [2, 4], []⟩, [3, 4]⟩]
  probes := []

/-- **The cascade theorem on a client**: the `ABCD` matrix of the wired netlist at `s = i / 2` is
the product of the stages' certified matrices (`HasABCDAt.mul`). -/
private example :
    padThenSection.HasABCDAt ![⟨1, 0⟩, ⟨4, 0⟩] (toComplex ⟨0, 1 / 2⟩)
      ((!![⟨5 / 3, 0⟩, ⟨200 / 3, 0⟩; ⟨2 / 75, 0⟩, ⟨5 / 3, 0⟩] :
          Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)).map toComplex *
        (!![⟨3 / 4, 0⟩, ⟨0, 25⟩; ⟨0, 1 / 100⟩, ⟨1, 0⟩] :
          Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)).map toComplex) :=
  HasABCDAt.mul (N := ⟨padThenSection, [], [], []⟩) (D := padThenSectionDec)
    (p := ⟨0, by decide⟩) (q := ⟨1, by decide⟩) (ports := fun _ => tPadPorts)
    tPad_hasABCDAt lcSection_hasABCDAt (by decide +kernel) (by decide) (by decide +kernel)
    (x₁ := 1) (x₂ := 2) (x₃ := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-- The same matrix from a certificate for the wired netlist itself, which does not use the
cascade theorem. -/
private example :
    padThenSection.HasABCDAt ![⟨1, 0⟩, ⟨4, 0⟩] (toComplex ⟨0, 1 / 2⟩)
      (((!![⟨5 / 3, 0⟩, ⟨200 / 3, 0⟩; ⟨2 / 75, 0⟩, ⟨5 / 3, 0⟩] *
        !![⟨3 / 4, 0⟩, ⟨0, 25⟩; ⟨0, 1 / 100⟩, ⟨1, 0⟩]) :
        Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)).map toComplex) :=
  hasABCDAt_of_pencilCert (cert := ⟨
    !![⟨5/4, 2/3⟩, ⟨200/3, 125/3⟩; ⟨3/4, 0⟩, ⟨0, 25⟩; ⟨3/4, 1/4⟩, ⟨25, 25⟩; ⟨1, 0⟩, ⟨0, 0⟩;
      ⟨1/50, 1/60⟩, ⟨5/3, 2/3⟩; ⟨0, 0⟩, ⟨-1, 0⟩; ⟨1/50, 1/60⟩, ⟨5/3, 2/3⟩; ⟨0, 1/100⟩, ⟨1, 0⟩;
      ⟨1/50, 1/150⟩, ⟨2/3, 2/3⟩; ⟨0, 1/100⟩, ⟨1, 0⟩; ⟨0, 1/100⟩, ⟨0, 0⟩; ⟨1/50, 1/60⟩, ⟨5/3, 2/3⟩;
      ⟨0, 0⟩, ⟨-1, 0⟩],
    !![⟨0, 0⟩, ⟨-200/3, 0⟩, ⟨-25, 0⟩, ⟨-200/3, -125/3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-5/3, 0⟩,
      ⟨2/3, 0⟩, ⟨-5/3, 0⟩, ⟨-200/3, -125/3⟩, ⟨0, 0⟩, ⟨-200/3, -125/3⟩; ⟨-1, 0⟩, ⟨-5/3, 0⟩, ⟨-1, 0⟩,
      ⟨-5/3, -2/3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2/75, 0⟩, ⟨2/75, 0⟩, ⟨-2/75, 0⟩, ⟨-5/3, -2/3⟩,
      ⟨-1, 0⟩, ⟨-5/3, -2/3⟩]⟩) (by decide +kernel)

end Clients

end Cslib.Electrical
