/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.Port

/-!
# Phasor semantics of netlists, Tellegen's theorem and the energy identity

## Phasor semantics

At a complex frequency `s`, a **phasor solution** of a netlist (`Cslib.Electrical.Netlist.IsPhasor`)
is a vector of complex node potentials `φ` and branch currents `i` such that KCL holds at every
non-ground node, each branch voltage is `φ_pos - φ_neg` (`Netlist.branchVoltage`), and each element
obeys its law with `d/dt` replaced by `s` (`Cslib.Electrical.Element.PhasorLaw`):

  `v = R i`, `i = s C v`, `v = s L i`, `v = U_k`, `i = U_k`, `i = g v_c`, `v = μ v_c`,

for an input phasor `U`. The constant values `E` and `J` of the independent sources are dropped:
this is the small-signal (Laplace-domain) form of the Kirchhoff semantics `Netlist.IsTrajectoryOn`
of `CslibFrontier.Languages.Electrical.LinearCircuit`. It is that semantics evaluated on
exponentials: if all source constants are `0`, the real parts of `φ e^{st}`, `i e^{st}` and
`U e^{st}` form a circuit trajectory (`Netlist.IsPhasor.isTrajectoryOn`).

The **phasor port behaviour** `Netlist.PhasorPortBehavior c ports s V I` is the phasor analogue of
the DC port behaviour `Netlist.DCPortBehavior` of `CslibFrontier.Languages.Electrical.Port`: the
port voltages `V` and inward port currents `I` for which `c.withPorts ports` has a phasor
solution with zero input.

## Tellegen's theorem and the energy identity

**Tellegen's theorem** (`Netlist.sum_branchVoltage_mul_eq_zero`): for any potentials `φ` and any
branch quantities `j` that satisfy KCL, `Σ_b (φ_pos - φ_neg) j_b = 0`. Only the two Kirchhoff
laws are used, so `φ` and `j` may come from different solutions, at different frequencies, and
`j` may be the conjugate of a current vector. Evaluating on uniform potential `1` gives KCL at the
ground node for any well-formed netlist (`Netlist.sum_incidence_zero_mul`).

For a netlist of resistors, capacitors and inductors with positive values (`Netlist.isRLC`), the
theorem applied to `c.withPorts ports` and the conjugate currents gives the **energy identity**
(`Netlist.IsPhasor.sum_port_mul_conj`)

  `Σ_k V_k conj(I_k) = Σ_R R |i|² + s Σ_L L |i|² + conj(s) Σ_C C |v|²`

(`Netlist.lossSum`, `Netlist.inductorSum`, `Netlist.capacitorSum`). At `s = i ω` with `ω ≠ 0` and
one port, `Σ_C C |v|² = Σ_C |i|² / (ω² C)` and this is Desoer–Kuh's Eq. (5.5); for peak phasors the
three sums are twice the average dissipated power and four times the average magnetic and electric
energies (their Eq. (5.6)). Its real part (`Netlist.IsPhasor.re_sum_port_mul_conj`) is
`Σ_R R |i|² + Re(s) (Σ_L L |i|² + Σ_C C |v|²)`: the port behaviour is passive, with
`Re Σ_k V_k conj(I_k) ≥ 0` for `Re s ≥ 0` (`Netlist.PhasorPortBehavior.re_sum_mul_conj_nonneg`), and
a lossless (LC-only, `Netlist.isLC`) netlist absorbs no average power on the imaginary axis
(`Netlist.PhasorPortBehavior.re_sum_mul_conj_eq_zero`). These are the starting points of Foster's
reactance theorem and of the other necessity results of cslib-community/cslib-frontier#11877.

## Main definitions

* `Cslib.Electrical.Element.PhasorLaw`, `Cslib.Electrical.Netlist.branchVoltage`,
  `Cslib.Electrical.Netlist.IsPhasor`, `Cslib.Electrical.Netlist.PhasorPortBehavior`.
* `Cslib.Electrical.Element.isRLC`, `Cslib.Electrical.Element.isLC`,
  `Cslib.Electrical.Netlist.isRLC`, `Cslib.Electrical.Netlist.isLC`.
* `Cslib.Electrical.Element.resistance`, `Element.inductance`, `Element.capacitance`,
  `Cslib.Electrical.Netlist.lossSum`, `Netlist.inductorSum`, `Netlist.capacitorSum`.

## Main results

* `Cslib.Electrical.Netlist.IsPhasor.isTrajectoryOn`: phasor solutions are exponential circuit
  trajectories.
* `Cslib.Electrical.Netlist.sum_branchVoltage_mul_eq_zero`: Tellegen's theorem;
  `Cslib.Electrical.Netlist.sum_incidence_zero_mul`: KCL at the ground node.
* `Cslib.Electrical.Netlist.IsPhasor.sum_port_mul_conj`: the energy identity.
* `Cslib.Electrical.Netlist.IsPhasor.re_sum_port_mul_conj`: its real part.
* `Cslib.Electrical.Netlist.PhasorPortBehavior.re_sum_mul_conj_nonneg`: passivity;
  `Cslib.Electrical.Netlist.PhasorPortBehavior.re_sum_mul_conj_eq_zero`: losslessness on the
  imaginary axis.

## References

* [DesoerKuh1969], Ch. 9, §4 (p. 392ff): Tellegen's theorem, from the two Kirchhoff laws alone;
  §5.3–§5.4 (pp. 399–402): the real part of the driving-point impedance of an LC one-port is `0`
  (Case 4, Eq. (5.3)), and the complex power of an RLC one-port driven by a sinusoidal current
  (Eqs. (5.5), (5.6)), at `s = i ω` and for one port. The statement here holds at every complex
  `s` and for `n` ports; its proof is the book's.
-/

public section

open Complex ComplexConjugate

namespace Cslib.Electrical

/-- The **phasor law** of an element at complex frequency `s`, for its branch voltage `v`, its
branch current `i`, the node potentials `φ` (for controlled sources) and the input phasor `U`: the
element law of `Element.Law` with `d/dt` replaced by `s` and the source constants dropped. -/
@[expose] def Element.PhasorLaw {n m : ℕ} (s v i : ℂ) (φ : Fin n → ℂ) (U : Fin m → ℂ) :
    Element → Prop
  | .resistor R => v = R * i
  | .capacitor C => i = s * C * v
  | .inductor L => v = s * L * i
  | .voltageSource _ input => v = inputValue U input
  | .currentSource _ input => i = inputValue U input
  | .vccs g cp cn => i = g * (potential φ cp - potential φ cn)
  | .vcvs μ cp cn => v = μ * (potential φ cp - potential φ cn)

namespace Netlist

variable (c : Netlist)

/-- The voltage `φ_pos - φ_neg` of branch `b`. -/
@[expose] def branchVoltage {α : Type*} [AddGroup α] (φ : Fin c.nodes → α)
    (b : Fin c.branches.length) : α :=
  potential φ (c.branches.get b).pos - potential φ (c.branches.get b).neg

/-- **Phasor semantics** at complex frequency `s`: complex potentials `φ` and branch currents `i`
with KCL at every non-ground node and the phasor law of every element, with input phasor `U`. -/
structure IsPhasor (s : ℂ) (U : Fin c.inputs → ℂ) (φ : Fin c.nodes → ℂ)
    (i : Fin c.branches.length → ℂ) : Prop where
  /-- Kirchhoff's current law at node `k + 1`. -/
  kcl : ∀ k : Fin c.nodes, ∑ b, ((c.branches.get b).incidence (k + 1) : ℂ) * i b = 0
  /-- The phasor law of each branch. -/
  law : ∀ b, (c.branches.get b).elem.PhasorLaw s (c.branchVoltage φ b) (i b) φ U

/-- The **phasor port behaviour** at `s`: the port voltages `V` and inward port currents `I` for
which the netlist with its ports driven has a phasor solution with zero input. -/
@[expose] def PhasorPortBehavior {n : ℕ} (ports : Fin n → Port) (s : ℂ) (V I : Fin n → ℂ) :
    Prop :=
  ∃ φ i, (c.withPorts ports).IsPhasor s 0 φ i ∧ ∀ k,
    V k = potential φ (ports k).pos - potential φ (ports k).neg ∧
      I k = potential φ (c.portNode k)

end Netlist

/-! ### Phasor solutions are exponential trajectories -/

/-- The potential of an image `f ∘ φ` is the image of the potential, for `f 0 = 0`. -/
private theorem potential_comp {α β : Type*} [Zero α] [Zero β] {n : ℕ} (f : α → β) (hf : f 0 = 0)
    (φ : Fin n → α) (k : ℕ) : potential (fun j => f (φ j)) k = f (potential φ k) := by
  unfold potential
  split_ifs <;> simp [hf]

private theorem inputValue_comp {α β : Type*} [Zero α] [Zero β] {m : ℕ} (f : α → β)
    (hf : f 0 = 0) (w : Fin m → α) (o : Option ℕ) :
    inputValue (fun j => f (w j)) o = f (inputValue w o) := by
  cases o with
  | none => simp [inputValue, hf]
  | some k => simp only [inputValue]; split_ifs <;> simp [hf]

/-- The real exponential signal `t ↦ Re (z e^{s t})`. -/
private noncomputable def expRe (s z : ℂ) (t : ℝ) : ℝ := (z * exp (s * t)).re

private theorem hasDerivAt_expRe (s z : ℂ) (t : ℝ) :
    HasDerivAt (expRe s z) (expRe s (s * z) t) t := by
  have h : HasDerivAt (fun τ : ℝ => z * exp (s * τ)) (z * (exp (s * t) * (s * 1))) t :=
    ((((hasDerivAt_id t).ofReal_comp).const_mul s).cexp).const_mul z
  refine (reCLM.hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_
  simp only [expRe, reCLM_apply]
  congr 1
  ring

private theorem expRe_sub (s z w : ℂ) (t : ℝ) :
    expRe s (z - w) t = expRe s z t - expRe s w t := by
  simp [expRe, sub_mul]

private theorem expRe_ofReal_mul (s z : ℂ) (r : ℝ) (t : ℝ) :
    expRe s (r * z) t = r * expRe s z t := by
  simp [expRe, mul_assoc]

private theorem expRe_zero (s : ℂ) (t : ℝ) : expRe s 0 t = 0 := by simp [expRe]

namespace Netlist

variable {c : Netlist}

/-- **Phasor solutions are exponential circuit trajectories.** If every independent source of a
well-formed netlist has the constant value `0`, a phasor solution `(φ, i)` at `s` with input `U`
gives the circuit trajectory `(Re (φ e^{s t}), Re (i e^{s t}))` of `Netlist.IsTrajectoryOn`, with
input `Re (U e^{s t})`, on every time set. -/
theorem IsPhasor.isTrajectoryOn (hc : c.check = true)
    (hsrc : ∀ b, (c.branches.get b).elem.stamp.src = 0) {s : ℂ} {U : Fin c.inputs → ℂ}
    {φ : Fin c.nodes → ℂ} {i : Fin c.branches.length → ℂ} (h : c.IsPhasor s U φ i)
    (T : Set ℝ) :
    c.IsTrajectoryOn (fun t k => (U k * exp (s * t)).re) (fun t k => (φ k * exp (s * t)).re)
      (fun t b => (i b * exp (s * t)).re) T := by
  change c.IsTrajectoryOn (fun t k => expRe s (U k) t) (fun t k => expRe s (φ k) t)
    (fun t b => expRe s (i b) t) T
  have hpot (t : ℝ) (p : ℕ) := potential_comp (fun z => expRe s z t) (expRe_zero s t) φ p
  have hin (t : ℝ) (o : Option ℕ) := inputValue_comp (fun z => expRe s z t) (expRe_zero s t) U o
  refine ⟨fun t _ k => ?_, fun t _ b => ?_⟩
  · simpa [expRe, Finset.sum_mul, Complex.re_sum, mul_assoc, ← Complex.ofReal_ratCast] using
      congrArg (fun z => expRe s z t) (h.kcl k)
  · have hl := h.law b
    have hck := (Bool.and_eq_true _ _ ▸ List.all_eq_true.1 hc _ (List.get_mem c.branches b)).2
    have hderiv {q : ℚ} {x y : ℂ} (hq : decide (0 < q) = true) (hxy : x = s * q * y) :
        HasDerivWithinAt (expRe s y) (expRe s x t / q) T t := by
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (of_decide_eq_true hq).ne'
      refine (hasDerivAt_expRe s y t).hasDerivWithinAt.congr_deriv ?_
      rw [hxy, mul_comm s (q : ℂ), mul_assoc, ← Complex.ofReal_ratCast, expRe_ofReal_mul,
        mul_div_cancel_left₀ _ hq']
    have hsb := hsrc b
    generalize (c.branches.get b).elem = e at hl hsb hck ⊢
    cases e <;>
      simp only [Element.Law, Element.PhasorLaw, Element.stamp, Element.check, branchVoltage,
        hpot, hin, ← expRe_sub] at hl hsb hck ⊢
    all_goals first
      | rw [hl, ← Complex.ofReal_ratCast, expRe_ofReal_mul]
      | rw [hl, hsb, Rat.cast_zero, zero_add]
      | exact hderiv hck hl

end Netlist

/-! ### Tellegen's theorem -/

namespace Netlist

variable (c : Netlist)

/-- A branch voltage is the incidence row times the potentials. -/
private theorem branchVoltage_eq_sum {K : Type*} [DivisionRing K]
    (φ : Fin c.nodes → K) (b : Fin c.branches.length) :
    c.branchVoltage φ b = ∑ k : Fin c.nodes, ((c.branches.get b).incidence (k + 1) : K) * φ k := by
  rw [branchVoltage, potential_eq_sum, potential_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Branch.incidence]
  split_ifs <;> simp

/-- **Tellegen's theorem.** For any potentials `φ` and any branch quantities `j` satisfying KCL at
every non-ground node, `Σ_b (φ_pos - φ_neg) j_b = 0`. -/
theorem sum_branchVoltage_mul_eq_zero {K : Type*} [DivisionRing K] (φ : Fin c.nodes → K)
    (j : Fin c.branches.length → K)
    (hj : ∀ k : Fin c.nodes, ∑ b, ((c.branches.get b).incidence (k + 1) : K) * j b = 0) :
    ∑ b, c.branchVoltage φ b * j b = 0 := by
  simp_rw [branchVoltage_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp_rw [Rat.cast_comm _ (φ k), mul_assoc, ← Finset.mul_sum, hj k, mul_zero]

private theorem potential_one {K : Type*} [Zero K] [One K] {n k : ℕ} (hk : k ≤ n) :
    potential (fun _ : Fin n => (1 : K)) k = if k = 0 then 0 else 1 := by
  unfold potential
  split_ifs <;> first | rfl | omega

/-- **KCL at the ground node**: in a well-formed netlist, the branch quantities at the ground node
sum to zero as a consequence of KCL at every non-ground node. -/
theorem sum_incidence_zero_mul {c : Netlist} {K : Type*} [DivisionRing K]
    (hck : ∀ b : Fin c.branches.length,
      (c.branches.get b).pos ≤ c.nodes ∧ (c.branches.get b).neg ≤ c.nodes)
    {i : Fin c.branches.length → K}
    (hkcl : ∀ k : Fin c.nodes, ∑ b, ((c.branches.get b).incidence (k + 1) : K) * i b = 0) :
    ∑ b, ((c.branches.get b).incidence 0 : K) * i b = 0 := by
  have h := c.sum_branchVoltage_mul_eq_zero (fun _ => (1 : K)) i hkcl
  rw [← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨hp, hn⟩ := hck b
  simp only [branchVoltage, potential_one hp, potential_one hn, Branch.incidence]
  split_ifs <;> simp

end Netlist

/-! ### Passive elements and the energy sums -/

namespace Element

/-- A resistor, capacitor or inductor with a positive value. -/
@[expose] def isRLC : Element → Bool
  | .resistor R => 0 < R
  | .capacitor C => 0 < C
  | .inductor L => 0 < L
  | _ => false

/-- A capacitor or inductor with a positive value (a lossless element). -/
@[expose] def isLC : Element → Bool
  | .capacitor C => 0 < C
  | .inductor L => 0 < L
  | _ => false

/-- The resistance of a resistor, `0` for every other element. -/
@[expose] def resistance : Element → ℚ
  | .resistor R => R
  | _ => 0

/-- The inductance of an inductor, `0` for every other element. -/
@[expose] def inductance : Element → ℚ
  | .inductor L => L
  | _ => 0

/-- The capacitance of a capacitor, `0` for every other element. -/
@[expose] def capacitance : Element → ℚ
  | .capacitor C => C
  | _ => 0

/-- The complex power of a passive element: `v conj(i) = R |i|² + s L |i|² + conj(s) C |v|²`. -/
private theorem mul_conj_eq {e : Element} (he : e.isRLC = true) {n m : ℕ} {s v i : ℂ}
    {φ : Fin n → ℂ} {U : Fin m → ℂ} (h : e.PhasorLaw s v i φ U) :
    v * conj i = (e.resistance : ℂ) * (‖i‖ ^ 2 : ℝ) + s * e.inductance * (‖i‖ ^ 2 : ℝ) +
      conj s * e.capacitance * (‖v‖ ^ 2 : ℝ) := by
  cases e <;> simp only [isRLC, Bool.false_eq_true] at he <;>
    simp only [PhasorLaw, resistance, inductance, capacitance, Rat.cast_zero] at h ⊢ <;>
    subst h <;>
    simp only [map_mul, map_ratCast, Complex.ofReal_pow, ← Complex.mul_conj'] <;> ring

end Element

namespace Netlist

variable (c : Netlist)

/-- Every branch is a resistor, capacitor or inductor with a positive value. -/
@[expose] def isRLC : Bool := c.branches.all (·.elem.isRLC)

/-- Every branch is a capacitor or inductor with a positive value: a lossless netlist. -/
@[expose] def isLC : Bool := c.branches.all (·.elem.isLC)

/-- `Σ_R R |i|²` over the resistors. -/
@[expose] noncomputable def lossSum (i : Fin c.branches.length → ℂ) : ℝ :=
  ∑ b, ((c.branches.get b).elem.resistance : ℝ) * ‖i b‖ ^ 2

/-- `Σ_L L |i|²` over the inductors. -/
@[expose] noncomputable def inductorSum (i : Fin c.branches.length → ℂ) : ℝ :=
  ∑ b, ((c.branches.get b).elem.inductance : ℝ) * ‖i b‖ ^ 2

/-- `Σ_C C |v|²` over the capacitors, with `v` the branch voltages of the potentials `φ`. -/
@[expose] noncomputable def capacitorSum (φ : Fin c.nodes → ℂ) : ℝ :=
  ∑ b, ((c.branches.get b).elem.capacitance : ℝ) * ‖c.branchVoltage φ b‖ ^ 2

variable {c} {n : ℕ} {ports : Fin n → Port}

/-! #### Branches of `withPorts` -/

private theorem get_withPorts_inner (b : Fin c.branches.length) :
    (c.withPorts ports).branches.get ⟨b, lt_length_withPorts ports b⟩ = c.branches.get b :=
  get_withPorts_left ports b.isLt _

private theorem get_withPorts_port (k : Fin n) :
    (c.withPorts ports).branches.get ⟨c.branches.length + k, add_lt_length_withPorts ports k⟩ =
      ⟨(ports k).neg, (ports k).pos, .vccs 1 (c.portNode k) 0⟩ :=
  get_withPorts_right ports k _

private theorem branchVoltage_withPorts_port (φ : Fin (c.withPorts ports).nodes → ℂ) (k : Fin n) :
    (c.withPorts ports).branchVoltage φ ⟨c.branches.length + k, add_lt_length_withPorts ports k⟩ =
      -(potential φ (ports k).pos - potential φ (ports k).neg) := by
  rw [branchVoltage, get_withPorts_port]; ring

/-- The weights of the port branches (controlled sources) are `0`, so the energy sums of
`c.withPorts ports` are sums over the branches of `c`. -/
private theorem withPorts_sum_weight (w : Element → ℚ) (hw : ∀ g p q, w (.vccs g p q) = 0)
    (x : Fin (c.withPorts ports).branches.length → ℝ) :
    ∑ b, ((((c.withPorts ports).branches.get b).elem) |> w : ℝ) * x b =
      ∑ b : Fin c.branches.length, ((c.branches.get b).elem |> w : ℝ) *
        x ⟨b, lt_length_withPorts ports b⟩ := by
  rw [sum_withPorts]
  simp only [get_withPorts_inner, get_withPorts_port, hw, Rat.cast_zero, zero_mul,
    Finset.sum_const_zero, add_zero]

private theorem weightSum_withPorts_nonneg (hc : c.isRLC = true) (w : Element → ℚ)
    (hw : ∀ g p q, w (.vccs g p q) = 0) (hpos : ∀ e : Element, e.isRLC = true → 0 ≤ w e)
    (x : Fin (c.withPorts ports).branches.length → ℝ) (hx : ∀ b, 0 ≤ x b) :
    0 ≤ ∑ b, ((((c.withPorts ports).branches.get b).elem) |> w : ℝ) * x b := by
  rw [withPorts_sum_weight w hw]
  exact Finset.sum_nonneg fun b _ => mul_nonneg
    (by exact_mod_cast hpos _ (List.all_eq_true.1 hc _ (List.get_mem _ _))) (hx _)

/-- The loss sum of a netlist of positive resistors, capacitors and inductors with driven ports
is nonnegative. -/
theorem lossSum_withPorts_nonneg (hc : c.isRLC = true)
    (i : Fin (c.withPorts ports).branches.length → ℂ) : 0 ≤ (c.withPorts ports).lossSum i :=
  weightSum_withPorts_nonneg hc _ (fun _ _ _ => rfl)
    (fun e he => by cases e <;> simp_all [Element.isRLC, Element.resistance, le_of_lt]) _
    fun _ => sq_nonneg _

/-- The inductor sum of a netlist of positive resistors, capacitors and inductors with driven
ports is nonnegative. -/
theorem inductorSum_withPorts_nonneg (hc : c.isRLC = true)
    (i : Fin (c.withPorts ports).branches.length → ℂ) : 0 ≤ (c.withPorts ports).inductorSum i :=
  weightSum_withPorts_nonneg hc _ (fun _ _ _ => rfl)
    (fun e he => by cases e <;> simp_all [Element.isRLC, Element.inductance, le_of_lt]) _
    fun _ => sq_nonneg _

/-- The capacitor sum of a netlist of positive resistors, capacitors and inductors with driven
ports is nonnegative. -/
theorem capacitorSum_withPorts_nonneg (hc : c.isRLC = true)
    (φ : Fin (c.withPorts ports).nodes → ℂ) : 0 ≤ (c.withPorts ports).capacitorSum φ :=
  weightSum_withPorts_nonneg hc _ (fun _ _ _ => rfl)
    (fun e he => by cases e <;> simp_all [Element.isRLC, Element.capacitance, le_of_lt]) _
    fun _ => sq_nonneg _

/-- The loss sum of a lossless netlist with driven ports is `0`. -/
theorem lossSum_withPorts_eq_zero (hc : c.isLC = true)
    (i : Fin (c.withPorts ports).branches.length → ℂ) : (c.withPorts ports).lossSum i = 0 := by
  rw [lossSum, withPorts_sum_weight Element.resistance (fun _ _ _ => rfl)]
  refine Finset.sum_eq_zero fun b _ => ?_
  have := List.all_eq_true.1 hc _ (List.get_mem c.branches b)
  cases h : (c.branches.get b).elem <;> simp_all [Element.isLC, Element.resistance]

/-- A lossless netlist is a netlist of positive resistors, capacitors and inductors. -/
theorem isRLC_of_isLC (hc : c.isLC = true) : c.isRLC = true :=
  List.all_eq_true.2 fun br hbr => by
    have := List.all_eq_true.1 hc br hbr
    cases h : br.elem <;> simp_all [Element.isLC, Element.isRLC]

/-! ### The energy identity -/

/-- **The energy identity.** For a netlist of positive resistors, capacitors and inductors whose
ports are driven, every phasor solution at `s`, with any input phasor (such a netlist has no
sources, so the input is unused), satisfies

  `Σ_k V_k conj(I_k) = Σ_R R |i|² + s Σ_L L |i|² + conj(s) Σ_C C |v|²`,

with `V_k = φ_pos - φ_neg` and `I_k` the potential of the port node (the port current). -/
theorem IsPhasor.sum_port_mul_conj (hc : c.isRLC = true) {s : ℂ}
    {φ : Fin (c.withPorts ports).nodes → ℂ} {i : Fin (c.withPorts ports).branches.length → ℂ}
    {U : Fin (c.withPorts ports).inputs → ℂ} (h : (c.withPorts ports).IsPhasor s U φ i) :
    ∑ k, (potential φ (ports k).pos - potential φ (ports k).neg) *
        conj (potential φ (c.portNode k)) =
      (c.withPorts ports).lossSum i + s * (c.withPorts ports).inductorSum i +
        conj s * (c.withPorts ports).capacitorSum φ := by
  have hT := (c.withPorts ports).sum_branchVoltage_mul_eq_zero φ (fun b => conj (i b)) fun k => by
    simpa only [map_sum, map_mul, map_ratCast, map_zero] using congrArg conj (h.kcl k)
  have hin (b : Fin c.branches.length) := Element.mul_conj_eq
    (List.all_eq_true.1 hc _ (List.get_mem _ _))
    (get_withPorts_inner b ▸ h.law ⟨b, lt_length_withPorts ports b⟩)
  have hport (k : Fin n) :
      i ⟨c.branches.length + k, add_lt_length_withPorts ports k⟩ = potential φ (c.portNode k) := by
    have hl := h.law ⟨c.branches.length + k, add_lt_length_withPorts ports k⟩
    rw [get_withPorts_port] at hl
    simpa [Element.PhasorLaw, potential] using hl
  simp only [sum_withPorts, hin, branchVoltage_withPorts_port, hport, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at hT
  rw [← hT, lossSum, inductorSum, capacitorSum,
    withPorts_sum_weight Element.resistance (fun _ _ _ => rfl),
    withPorts_sum_weight Element.inductance (fun _ _ _ => rfl),
    withPorts_sum_weight Element.capacitance (fun _ _ _ => rfl)]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **The real part of the energy identity**:
`Re Σ_k V_k conj(I_k) = Σ_R R |i|² + Re(s) (Σ_L L |i|² + Σ_C C |v|²)`. It is nonnegative for
`Re s ≥ 0` (`lossSum_withPorts_nonneg`, `inductorSum_withPorts_nonneg`,
`capacitorSum_withPorts_nonneg`), and for a lossless netlist (`lossSum_withPorts_eq_zero`) it is
`0` on the imaginary axis. -/
theorem IsPhasor.re_sum_port_mul_conj (hc : c.isRLC = true) {s : ℂ}
    {φ : Fin (c.withPorts ports).nodes → ℂ} {i : Fin (c.withPorts ports).branches.length → ℂ}
    {U : Fin (c.withPorts ports).inputs → ℂ} (h : (c.withPorts ports).IsPhasor s U φ i) :
    (∑ k, (potential φ (ports k).pos - potential φ (ports k).neg) *
        conj (potential φ (c.portNode k))).re =
      (c.withPorts ports).lossSum i + s.re * ((c.withPorts ports).inductorSum i +
        (c.withPorts ports).capacitorSum φ) := by
  rw [h.sum_port_mul_conj hc]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, mul_zero, sub_zero,
    conj_re]
  ring

/-- **Passivity.** A netlist of positive resistors, capacitors and inductors absorbs
nonnegative average power at its ports for `Re s ≥ 0`: `Re Σ_k V_k conj(I_k) ≥ 0`. -/
theorem PhasorPortBehavior.re_sum_mul_conj_nonneg (hc : c.isRLC = true) {s : ℂ}
    (hs : 0 ≤ s.re) {V I : Fin n → ℂ} (h : c.PhasorPortBehavior ports s V I) :
    0 ≤ (∑ k, V k * conj (I k)).re := by
  obtain ⟨φ, i, hφ, hV⟩ := h
  simp only [fun k => (hV k).1, fun k => (hV k).2, hφ.re_sum_port_mul_conj hc]
  exact add_nonneg (lossSum_withPorts_nonneg hc i)
    (mul_nonneg hs (add_nonneg (inductorSum_withPorts_nonneg hc i)
      (capacitorSum_withPorts_nonneg hc φ)))

/-- **Losslessness.** On the imaginary axis a lossless netlist absorbs no average power at its
ports: `Re Σ_k V_k conj(I_k) = 0` for `Re s = 0` (Desoer–Kuh, Ch. 9, §5.3, Case 4). -/
theorem PhasorPortBehavior.re_sum_mul_conj_eq_zero (hc : c.isLC = true) {s : ℂ}
    (hs : s.re = 0) {V I : Fin n → ℂ} (h : c.PhasorPortBehavior ports s V I) :
    (∑ k, V k * conj (I k)).re = 0 := by
  obtain ⟨φ, i, hφ, hV⟩ := h
  simp only [fun k => (hV k).1, fun k => (hV k).2, hφ.re_sum_port_mul_conj (isRLC_of_isLC hc),
    lossSum_withPorts_eq_zero hc, hs, zero_mul, add_zero]

/-! ### A non-vacuity witness -/

/-- A `3 Ω` resistor from node 1 to node 2 and a `2 H` inductor from node 2 to ground, driven at
the port `(1, 0)`, has a phasor solution at every `s` with port current `I` and port voltage
`(3 + 2 s) I`. -/
private example (s I : ℂ) :
    Netlist.PhasorPortBehavior ⟨2, 0, [⟨1, 2, .resistor 3⟩, ⟨2, 0, .inductor 2⟩]⟩
      (fun _ : Fin 1 => ⟨1, 0⟩) s (fun _ => (3 + 2 * s) * I) (fun _ => I) := by
  refine ⟨![(3 + 2 * s) * I, 2 * s * I, I], ![I, I, I], ⟨fun k => ?_, fun b => ?_⟩, fun _ => ?_⟩
  · fin_cases k <;> erw [Fin.sum_univ_three] <;>
      simp +decide [Branch.incidence, portNode]
  · fin_cases b
    · change (3 + 2 * s) * I - 2 * s * I = ((3 : ℚ) : ℂ) * I
      push_cast; ring
    · change 2 * s * I - 0 = s * ((2 : ℚ) : ℂ) * I
      push_cast; ring
    · change I = ((1 : ℚ) : ℂ) * (I - 0)
      push_cast; ring
  · simp [potential, portNode, withPorts]

end Netlist

end Cslib.Electrical
