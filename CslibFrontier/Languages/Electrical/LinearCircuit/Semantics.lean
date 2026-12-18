/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Rat.Cast.Defs

/-!
# Linear circuits: component language and Kirchhoff semantics

## The component language

A netlist (`Cslib.Electrical.Netlist`) has `nodes` numbered `1, …, nodes`, with node `0` the
ground (datum), `inputs` input ports, and a list of two-terminal branches
(`Cslib.Electrical.Branch`), each with a positive terminal `pos`, a negative terminal `neg` and
an element (`Cslib.Electrical.Element`). Values are exact rationals in SI units: potentials and
voltages in volts, currents in amperes, time in seconds.

* `resistor R` (ohms), `capacitor C` (farads), `inductor L` (henries): linear, `R, C, L > 0`.
* `voltageSource E input` (volts), `currentSource J input` (amperes): an independent source of
  constant value `E` (`J`), plus the input signal `u_k` when `input = some k`.
* `vccs g cp cn` (siemens): the branch current is `g (φ_cp - φ_cn)`.
* `vcvs μ cp cn` (dimensionless): the branch voltage is `μ (φ_cp - φ_cn)`.

Branch `b` has voltage `v_b = φ_pos - φ_neg`, with `φ_0 = 0`, and current `i_b` flowing from
`pos` through the element to `neg` (passive sign convention); a source supplying power has
`v_b i_b < 0`. `Netlist.check` rejects a netlist that names a node above `nodes`, an input port
at or above `inputs`, or a nonpositive `R`, `C` or `L`.

## Kirchhoff semantics

`Netlist.IsTrajectoryOn c u φ i s` is the semantic definition, on a time set `s`: node potentials
`φ t` and branch currents `i t` such that, at every `t ∈ s`,

* **KCL**: the currents leaving each non-ground node through its branches sum to zero;
* **KVL**, through the potentials: each branch voltage is `φ_pos - φ_neg`;
* the **element laws**: `v = R i`; `v' = i / C` (`i = C v'`); `i' = v / L` (`v = L i'`);
  `v = E + u_k`; `i = J + u_k`; `i = g v_c`; `v = μ v_c`.

Only capacitor voltages and inductor currents are required to be differentiable.

## Main definitions

* `Cslib.Electrical.Element`, `Cslib.Electrical.Branch`, `Cslib.Electrical.Netlist`,
  `Cslib.Electrical.Probe`.
* `Cslib.Electrical.Element.check`, `Cslib.Electrical.Netlist.check`,
  `Cslib.Electrical.Netlist.size`, `Cslib.Electrical.Probe.check`: well-formedness and unknown
  count of a netlist and of a probe.
* `Cslib.Electrical.potential`, `Cslib.Electrical.inputValue`,
  `Cslib.Electrical.Branch.incidence`, `Cslib.Electrical.Element.Law`,
  `Cslib.Electrical.Netlist.IsTrajectoryOn`: Kirchhoff semantics.

## Main results

* `Cslib.Electrical.potential_eq_sum`: node potential written as an indicator sum over nodes.
-/

public section

open Set

namespace Cslib.Electrical

/-- A circuit element. Values are exact rationals in SI units; see the module documentation for
the element laws and sign conventions. -/
inductive Element where
  /-- A linear resistor of resistance `R` ohms: `v = R i`. -/
  | resistor (R : ℚ)
  /-- A linear capacitor of capacitance `C` farads: `i = C v'`. -/
  | capacitor (C : ℚ)
  /-- A linear inductor of inductance `L` henries: `v = L i'`. -/
  | inductor (L : ℚ)
  /-- An independent voltage source `v = E + u_k` (volts), with `u_k = 0` for `input = none`. -/
  | voltageSource (E : ℚ) (input : Option ℕ)
  /-- An independent current source `i = J + u_k` (amperes). -/
  | currentSource (J : ℚ) (input : Option ℕ)
  /-- A voltage-controlled current source `i = g (φ_cp - φ_cn)`, `g` in siemens. -/
  | vccs (g : ℚ) (cp cn : ℕ)
  /-- A voltage-controlled voltage source `v = μ (φ_cp - φ_cn)`. -/
  | vcvs (μ : ℚ) (cp cn : ℕ)
  deriving Inhabited

/-- A two-terminal branch: its current flows from `pos` through the element to `neg`. Node `0`
is ground. -/
structure Branch where
  /-- The positive terminal. -/
  pos : ℕ
  /-- The negative terminal. -/
  neg : ℕ
  /-- The element. -/
  elem : Element
  deriving Inhabited

/-- A netlist with non-ground nodes `1, …, nodes`, `inputs` input ports and its branches. -/
structure Netlist where
  /-- The number of non-ground nodes. -/
  nodes : ℕ
  /-- The number of input ports. -/
  inputs : ℕ
  /-- The branches. -/
  branches : List Branch

/-- An output probe: the voltage `φ_p - φ_q`, or the current of a branch.

Nodes and branches are indexed differently. Nodes are **1-based**: `p, q ∈ {0, 1, …, nodes}`,
with `0` the ground. Branches are **0-based**: `b ∈ {0, …, branches.length - 1}` is the position
of the branch in `Netlist.branches`. An out-of-range probe evaluates to `0` (`Probe.eval`,
`Netlist.probeRows`); `Probe.check` rejects it. -/
inductive Probe where
  /-- The voltage `φ_p - φ_q` between nodes `p` and `q` (1-based, `0` is ground). -/
  | voltage (p q : ℕ)
  /-- The current of branch `b` (0-based position in `Netlist.branches`). -/
  | current (b : ℕ)

@[expose] section

deriving instance DecidableEq for Element, Branch, Netlist, Probe

end

/-! ### Well-formedness -/

namespace Element

/-- Whether the element's parameters and references are supported for a netlist with `n` nodes
and `m` inputs. -/
@[expose] def check (n m : ℕ) : Element → Bool
  | resistor R => 0 < R
  | capacitor C => 0 < C
  | inductor L => 0 < L
  | voltageSource _ input => input.all (· < m)
  | currentSource _ input => input.all (· < m)
  | vccs _ cp cn => cp ≤ n && cn ≤ n
  | vcvs _ cp cn => cp ≤ n && cn ≤ n

end Element

namespace Netlist

variable (c : Netlist)

/-- Whether every branch refers to existing nodes and inputs and has supported parameters. -/
@[expose] def check : Bool :=
  c.branches.all fun br => br.pos ≤ c.nodes && br.neg ≤ c.nodes && br.elem.check c.nodes c.inputs

/-- The number of unknowns of the modified nodal equations: potentials, then branch currents. -/
abbrev size : ℕ := c.nodes + c.branches.length

end Netlist

/-- Whether a probe refers to existing nodes (`≤ nodes`, 1-based with ground `0`) or an existing
branch (`< branches.length`, 0-based). -/
@[expose] def Probe.check (c : Netlist) : Probe → Bool
  | .voltage p q => p ≤ c.nodes && q ≤ c.nodes
  | .current b => b < c.branches.length

/-! ### Kirchhoff semantics -/

/-- The potential of node `k`: `0` for the ground `k = 0`, and `φ (k - 1)` for `1 ≤ k ≤ n`. (A
well-formed netlist names no other node.) The values are real for the time-domain semantics and
complex for a phasor (frequency-domain) semantics. -/
@[expose] def potential {α : Type*} [Zero α] {n : ℕ} (φ : Fin n → α) (k : ℕ) : α :=
  if h : k ≠ 0 ∧ k - 1 < n then φ ⟨k - 1, h.2⟩ else 0

/-- The potential of node `p` as a sum over the nodes, one indicator term per node. -/
theorem potential_eq_sum {K : Type*} [AddCommMonoid K] {n : ℕ} (φ : Fin n → K) (p : ℕ) :
    potential φ p = ∑ k : Fin n, if p = k.val + 1 then φ k else 0 := by
  unfold potential
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨p - 1, h.2⟩]
    · simp only [show (⟨p - 1, h.2⟩ : Fin n).val + 1 = p by simp only; omega, ↓reduceIte]
    · intro j _ hj
      have : p ≠ j.val + 1 := fun hp => hj (Fin.ext (by simp; omega))
      simp [this]
    · simp
  · refine (Finset.sum_eq_zero fun j _ => ?_).symm
    have : p ≠ j.val + 1 := fun hp => h ⟨by omega, by omega⟩
    simp [this]

/-- The value of an input port, `0` for `none`. -/
@[expose] def inputValue {α : Type*} [Zero α] {m : ℕ} (w : Fin m → α) : Option ℕ → α
  | none => 0
  | some k => if h : k < m then w ⟨k, h⟩ else 0

/-- Every input port reads `0` from the zero input. -/
@[simp] theorem inputValue_zero {α : Type*} [Zero α] {m : ℕ} (o : Option ℕ) :
    inputValue (0 : Fin m → α) o = 0 := by
  cases o <;> simp [inputValue]

/-- `1` if branch `br` leaves node `k`, `-1` if it enters it, `0` otherwise (or for a self
loop). -/
@[expose] def Branch.incidence (br : Branch) (k : ℕ) : ℚ :=
  (if br.pos = k then 1 else 0) - (if br.neg = k then 1 else 0)

/-- The law of an element at time `t`, for its branch voltage `v`, its branch current `i`, the
node potentials `φ` (for controlled sources) and the input `w`. -/
@[expose] def Element.Law {n m : ℕ} (v i : ℝ → ℝ) (φ : ℝ → Fin n → ℝ) (w : ℝ → Fin m → ℝ)
    (s : Set ℝ) (t : ℝ) : Element → Prop
  | resistor R => v t = R * i t
  | capacitor C => HasDerivWithinAt v (i t / C) s t
  | inductor L => HasDerivWithinAt i (v t / L) s t
  | voltageSource E input => v t = E + inputValue (w t) input
  | currentSource J input => i t = J + inputValue (w t) input
  | vccs g cp cn => i t = g * (potential (φ t) cp - potential (φ t) cn)
  | vcvs μ cp cn => v t = μ * (potential (φ t) cp - potential (φ t) cn)

namespace Netlist

variable (c : Netlist)

/-- **Kirchhoff semantics.** Node potentials `φ` and branch currents `i` form a trajectory of the
circuit with input `u` on the time set `s`: KCL holds at every non-ground node and every branch
obeys its element law, with branch voltage `φ_pos - φ_neg`. -/
structure IsTrajectoryOn (u : ℝ → Fin c.inputs → ℝ) (φ : ℝ → Fin c.nodes → ℝ)
    (i : ℝ → Fin c.branches.length → ℝ) (s : Set ℝ) : Prop where
  /-- Kirchhoff's current law at node `k + 1`. -/
  kcl : ∀ t ∈ s, ∀ k : Fin c.nodes,
    ∑ b, ((c.branches.get b).incidence (k + 1) : ℝ) * i t b = 0
  /-- The element law of each branch. -/
  law : ∀ t ∈ s, ∀ b, (c.branches.get b).elem.Law
    (fun τ => potential (φ τ) (c.branches.get b).pos - potential (φ τ) (c.branches.get b).neg)
    (fun τ => i τ b) φ u s t

end Netlist

end Cslib.Electrical
