/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.ODE.StateSpace
public import CslibFrontier.Languages.Digital.DualRailCurrent
import CslibFrontier.Foundations.Analysis.ODE.SingleInputGain
import Mathlib.Tactic.Linarith

/-!
# A declared dual-rail implementation and its signal at a port

`Cslib.Digital.DualRailNetlist.abs_sub_supplyCurrent_le` bounds the data-dependent supply current
of a WDDL netlist that is given gate by gate. For a design whose netlist is not (yet) in the
repository, such as a dual-rail AES core, this module states the same bound from a **declared
implementation** (`Cslib.Digital.DeclaredDualRail`): a record of numbers and hypotheses, none of
them checked against a netlist.

* **Numbers:** the number of rail pairs, the load capacitance of each rail, the rail voltage `V`,
  a pulse shape with a bound `P` on its overlap sum `∑ k < K, |p (t - k T)|`, and a background
  current that is the same for every data value (clock tree, control, everything that is not a
  rail pair).
* **Glitch-freedom under declared timing** (`current_eq`): the supply current on every data value
  is the background plus the pulse train (`Cslib.Digital.pulseTrain`) of the charges of its
  cycles, so no wire switches more than once per cycle and every switching wire draws its charge
  with the one declared pulse shape.
* **Exactly one rail per pair** (`exists_charge_eq`): the charge of every cycle is `C * V` summed
  over exactly one rail of each pair, whatever the data.

The second hypothesis is what the switching theorem of `Cslib.Digital.DualRail` proves for a
WDDL netlist (`Cslib.Digital.DualRailNetlist.toDeclared`, from
`Cslib.Digital.DualRailNetlist.sum_risingWires`); the first is the timing model of
`Cslib.Digital.Netlist.supplyCurrent`.

From the record, the supply currents on any two data values differ by at most
`I = (number of pairs) * (Cmax - Cmin) * V * P` at every time, with the capacitances in
`[Cmin, Cmax]` (`Cslib.Digital.DeclaredDualRail.abs_current_sub_le`, through
`Cslib.Digital.abs_pulseTrain_sub_le`). When this current is one input of a linear
time-invariant port with gain `ε` from that input to an output (`|D i j| + ∫ |h| ≤ ε`, as in
`Cslib.ForMathlib.LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single`), the outputs differ by
at most `ε I` at every `t ≥ 0`, so `d` samples of the output differ by at most `d (ε I)²` in
squared Euclidean norm
(`Cslib.ForMathlib.LTISystem.IsSolutionOn.sum_sq_output_sub_apply_le_of_single`, for any current
bound `I`; `Cslib.Digital.DeclaredDualRail.sum_sq_output_sub_le` with `I` the bound above). That is
the per-trace signal bound `∑ (μ - μ')² ≤ a²` of the Gaussian trace bounds.

## Main definitions

* `Cslib.Digital.DeclaredDualRail`, `Cslib.Digital.DualRailNetlist.toDeclared`.

## Main results

* `Cslib.Digital.DeclaredDualRail.abs_current_sub_le`: the data-dependent current.
* `Cslib.Digital.DeclaredDualRail.sum_sq_output_sub_le`: the per-trace signal at the port.
* `Cslib.Digital.DeclaredDualRail.abs_current_add_sub_le_sum`: the data-dependent current with a
  declared residual charge difference per cycle (nets outside the pairs, such as register outputs
  that do not precharge).
* `Cslib.Digital.DualRailNetlist.sum_abs_toDeclared_C`: the mismatch of a WDDL netlist's record
  as a sum over its pairs.

## References

* [K. Tiri, I. Verbauwhede, *A Logic Level Design Methodology for a Secure DPA Resistant ASIC or
  FPGA Implementation*, §4][TiriVerbauwhede2004]
-/

public section

open Finset Set Matrix MeasureTheory

namespace Cslib.Digital

/-- **A declared dual-rail implementation** with data values in `α`: numbers and hypotheses about
a dual-rail circuit, none of them checked against a netlist. In cycle `k` on the data value `d`,
the circuit draws the charge `charge d k`; its supply current is a data-independent background
plus the pulse train of these charges (glitch-freedom under declared timing), and the charge of
every cycle is that of exactly one rail of each pair. -/
structure DeclaredDualRail (α : Type*) where
  /-- The number of rail pairs. -/
  pairs : ℕ
  /-- The load capacitance of the rails of pair `j`: `C j true` on the true rail, `C j false` on
  the false rail. -/
  C : Fin pairs → Bool → ℝ
  /-- The rail voltage. -/
  V : ℝ
  /-- The rail voltage is nonnegative. -/
  V_nonneg : 0 ≤ V
  /-- The pulse shape with which a cycle's charge is drawn. -/
  pulse : ℝ → ℝ
  /-- The clock period. -/
  T : ℝ
  /-- The number of cycles. -/
  K : ℕ
  /-- A bound on the overlap sum of the pulse. -/
  P : ℝ
  /-- `P` bounds the overlap sum `∑ k < K, |pulse (t - k T)|` at every time. -/
  overlap_le : ∀ t, ∑ k ∈ range K, |pulse (t - k * T)| ≤ P
  /-- The data-independent background current. -/
  background : ℝ → ℝ
  /-- The charge drawn in cycle `k` on the data value `d`. -/
  charge : α → ℕ → ℝ
  /-- The supply current on the data value `d`. -/
  current : α → ℝ → ℝ
  /-- **Glitch-freedom under declared timing**: the current is the background plus the pulse
  train of the cycle charges. -/
  current_eq : ∀ d t, current d t = background t + pulseTrain (charge d) pulse T K t
  /-- **Exactly one rail per pair**: the charge of every cycle is `C * V` summed over one rail of
  each pair. -/
  exists_charge_eq : ∀ d k, ∃ r : Fin pairs → Bool, charge d k = ∑ j, C j (r j) * V

namespace DeclaredDualRail

variable {α : Type*} (R : DeclaredDualRail α)

/-- **The data-dependent charge, pair by pair**: the charges of a cycle on two data values differ
by at most `∑ j, |C j true - C j false| * V`. -/
theorem abs_charge_sub_le (d d' : α) (k : ℕ) :
    |R.charge d k - R.charge d' k| ≤ (∑ j, |R.C j true - R.C j false|) * R.V := by
  obtain ⟨r, hr⟩ := R.exists_charge_eq d k
  obtain ⟨r', hr'⟩ := R.exists_charge_eq d' k
  rw [hr, hr', ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg R.V_nonneg]
  refine mul_le_mul_of_nonneg_right ?_ R.V_nonneg
  cases r j <;> cases r' j <;> simp [abs_sub_comm]

/-- **The data-dependent current, pair by pair**: the supply currents on two data values differ by
at most `(∑ j, |C j true - C j false|) * V * P` at every time. -/
theorem abs_current_sub_le_sum (d d' : α) (t : ℝ) :
    |R.current d t - R.current d' t| ≤ (∑ j, |R.C j true - R.C j false|) * R.V * R.P := by
  rw [R.current_eq, R.current_eq, add_sub_add_left_eq_sub]
  exact abs_pulseTrain_sub_le (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) R.V_nonneg)
    (fun k _ => R.abs_charge_sub_le d d' k) (R.overlap_le t)

/-- **The data-dependent current of a declared dual-rail implementation.** With every load
capacitance in `[Cmin, Cmax]`, the supply currents on two data values differ by at most
`(number of pairs) * (Cmax - Cmin) * V * P` at every time. -/
theorem abs_current_sub_le {Cmin Cmax : ℝ} (hC : ∀ j b, Cmin ≤ R.C j b ∧ R.C j b ≤ Cmax)
    (d d' : α) (t : ℝ) :
    |R.current d t - R.current d' t| ≤ R.pairs * (Cmax - Cmin) * R.V * R.P := by
  have hP0 : 0 ≤ R.P := (sum_nonneg fun _ _ => abs_nonneg _).trans (R.overlap_le t)
  refine (R.abs_current_sub_le_sum d d' t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ R.V_nonneg) hP0)
  calc ∑ j, |R.C j true - R.C j false| ≤ ∑ _j : Fin R.pairs, (Cmax - Cmin) :=
        sum_le_sum fun j _ => abs_sub_le_iff.2
          ⟨by linarith [hC j true, hC j false], by linarith [hC j true, hC j false]⟩
    _ = R.pairs * (Cmax - Cmin) := by simp [mul_sub]

/-- **The data-dependent current with a declared residual.** If the hardware current on each of
two data values is the record's current plus a pulse train of residual charges whose per-cycle
differences are at most `X ≥ 0` on every cycle `k < K` (for example the charge of nets outside
the record's pairs, such as register outputs that do not precharge), the two currents differ by at
most `((∑ j, |C j true - C j false|) * V + X) * P`. -/
theorem abs_current_add_sub_le_sum {res₀ res₁ : ℕ → ℝ} {X : ℝ} (hX : 0 ≤ X)
    (hres : ∀ k < R.K, |res₀ k - res₁ k| ≤ X) (d d' : α) (t : ℝ) :
    |(R.current d t + pulseTrain res₀ R.pulse R.T R.K t) -
        (R.current d' t + pulseTrain res₁ R.pulse R.T R.K t)| ≤
      ((∑ j, |R.C j true - R.C j false|) * R.V + X) * R.P := by
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add (R.abs_current_sub_le_sum d d' t) (abs_pulseTrain_sub_le hX hres (R.overlap_le t)))

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Finite p]
  {S : LTISystem n m p} {j : m} {d₀ d₁ : α} {u₀ u₁ : ℝ → m → ℝ} {x₀ x₁ : ℝ → n → ℝ}
  {Cmin Cmax ε : ℝ}

/-- **The per-trace signal at a port.** Let the supply current of a declared dual-rail
implementation on the data values `d₀`, `d₁` drive input `j` of a linear time-invariant system, the
other inputs being the same, from the same state. If the gain from input `j` to output `i` is at
most `ε` (`|D i j| + ∫₀^∞ |h τ i j| dτ ≤ ε`), the outputs at `i` sampled at `d` times `τ k ≥ 0`
differ by at most `d * (ε * I)²` in squared Euclidean norm, with
`I = (number of pairs) * (Cmax - Cmin) * V * P`: the bound
`Cslib.ForMathlib.LTISystem.IsSolutionOn.sum_sq_output_sub_apply_le_of_single` for the current
bound `abs_current_sub_le`. -/
theorem sum_sq_output_sub_le (hx₀ : S.IsSolutionOn u₀ x₀ (Ici 0))
    (hx₁ : S.IsSolutionOn u₁ x₁ (Ici 0)) (hu₀ : ContinuousOn u₀ (Ici 0))
    (hu₁ : ContinuousOn u₁ (Ici 0)) (h₀ : x₀ 0 = x₁ 0)
    (hj : ∀ s, 0 ≤ s → ∀ j', j' ≠ j → u₀ s j' = u₁ s j')
    (hR₀ : ∀ s, 0 ≤ s → u₀ s j = R.current d₀ s) (hR₁ : ∀ s, 0 ≤ s → u₁ s j = R.current d₁ s)
    (hC : ∀ j b, Cmin ≤ R.C j b ∧ R.C j b ≤ Cmax) (i : p)
    (hi : IntegrableOn (fun τ => S.responseKernel τ i j) (Ioi 0))
    (hε : |S.D i j| + ∫ τ in Ioi 0, |S.responseKernel τ i j| ≤ ε) {d : ℕ} {τ : Fin d → ℝ}
    (hτ : ∀ k, 0 ≤ τ k) :
    ∑ k, ((S.C *ᵥ x₀ (τ k) + S.D *ᵥ u₀ (τ k)) i - (S.C *ᵥ x₁ (τ k) + S.D *ᵥ u₁ (τ k)) i) ^ 2 ≤
      d * (ε * (R.pairs * (Cmax - Cmin) * R.V * R.P)) ^ 2 :=
  Cslib.ForMathlib.LTISystem.IsSolutionOn.sum_sq_output_sub_apply_le_of_single hx₀ hx₁ hu₀ hu₁ h₀ hj
    (fun s hs => by rw [hR₀ s hs, hR₁ s hs]; exact R.abs_current_sub_le hC _ _ s) i hi hε hτ

end DeclaredDualRail

namespace DualRailNetlist

/-- The runs of a dual-rail netlist from valid dual-rail inputs and a valid initial state. -/
structure ValidRun (D : DualRailNetlist) where
  /-- The inputs of every cycle. -/
  us : ℕ → BitString D.netlist.inputs
  /-- The initial state. -/
  x : BitString D.netlist.regs
  /-- The inputs of every cycle are valid dual-rail values. -/
  hu : ∀ k, D.InputsValid (us k)
  /-- The initial state is a valid dual-rail value. -/
  hx : D.StateValid x

/-- **A WDDL netlist is a declared dual-rail implementation**: under the current model of
`Cslib.Digital.Netlist.supplyCurrent` (load capacitances `C`, rail voltage `V`, pulse shape `p`
with overlap bound `P`, no background), its runs from valid dual-rail data satisfy the
exactly-one-rail-per-pair hypothesis, by `Cslib.Digital.DualRailNetlist.sum_risingWires`. -/
@[expose] noncomputable def toDeclared (D : DualRailNetlist) (h : D.isWDDL = true) (C : ℕ → ℝ)
    {V : ℝ} (hV : 0 ≤ V) (p : ℝ → ℝ) (T : ℝ) (K : ℕ) {P : ℝ}
    (hP : ∀ t, ∑ k ∈ range K, |p (t - k * T)| ≤ P) : DeclaredDualRail D.ValidRun where
  pairs := D.pairs.length
  C j b := if b then C D.pairs[j].t else C D.pairs[j].f
  V := V
  V_nonneg := hV
  pulse := p
  T := T
  K := K
  P := P
  overlap_le := hP
  background := 0
  charge r k := switchingCharge C V D.netlist.signalCount D.netlist.precharge
    (D.netlist.signals (r.us k) (D.netlist.run r.us r.x k))
  current r := D.netlist.supplyCurrent C V p T K r.us r.x
  current_eq _ _ := by rw [Pi.zero_apply, zero_add]; rfl
  exists_charge_eq r k := by
    refine ⟨fun j => (D.netlist.signals (r.us k) (D.netlist.run r.us r.x k)).getD D.pairs[j].t
      false, ?_⟩
    rw [switchingCharge, sum_risingWires h (r.hu k) (stateValid_run h r.hx k fun j _ => r.hu j),
      ← List.ofFn_getElem_eq_map, List.sum_ofFn]
    refine sum_congr rfl fun j _ => ?_
    simp only [Fin.getElem_fin, ite_mul]

/-- **The mismatch of a WDDL netlist's record, pair by pair**: the sum over the record's pairs of
`|C j true - C j false|` is the sum over the netlist's pairs of `|C p.t - C p.f|`. -/
theorem sum_abs_toDeclared_C (D : DualRailNetlist) (h : D.isWDDL = true) (C : ℕ → ℝ) {V : ℝ}
    (hV : 0 ≤ V) (p : ℝ → ℝ) (T : ℝ) (K : ℕ) {P : ℝ}
    (hP : ∀ t, ∑ k ∈ range K, |p (t - k * T)| ≤ P) :
    ∑ j, |(D.toDeclared h C hV p T K hP).C j true - (D.toDeclared h C hV p T K hP).C j false| =
      (D.pairs.map fun q => |C q.t - C q.f|).sum := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

end DualRailNetlist

end Cslib.Digital
