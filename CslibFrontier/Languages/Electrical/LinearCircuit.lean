/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.DescriptorCertificate
public import CslibFrontier.Languages.Electrical.LinearCircuit.Semantics
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Linear circuits: Kirchhoff semantics, modified nodal equations and certified stability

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
at or above `inputs`, or a nonpositive `R`, `C` or `L`. No other element (diodes, transistors,
switches, mutual inductance, current-controlled sources, nonlinear or time-varying values) is in
the language. Diodes and level-1 MOSFETs, as nonlinear branches beside a netlist, are in
`CslibFrontier.Languages.Electrical.NonlinearCircuit`.

## Kirchhoff semantics

`Netlist.IsTrajectoryOn c u φ i s` is the semantic definition, on a time set `s`: node potentials
`φ t` and branch currents `i t` such that, at every `t ∈ s`,

* **KCL**: the currents leaving each non-ground node through its branches sum to zero;
* **KVL**, through the potentials: each branch voltage is `φ_pos - φ_neg`;
* the **element laws**: `v = R i`; `v' = i / C` (`i = C v'`); `i' = v / L` (`v = L i'`);
  `v = E + u_k`; `i = J + u_k`; `i = g v_c`; `v = μ v_c`.

Only capacitor voltages and inductor currents are required to be differentiable.

## Modified nodal equations

The unknowns are the node potentials followed by **all** branch currents, `z = (φ, i)` with
`N = nodes + #branches` entries (`Fin.append`). The equations are KCL at each non-ground node
followed by one equation per branch, its element law written with `v_b = φ_pos - φ_neg`:
`E ż = F z + G u + b` (`Netlist.mna`). This is modified nodal analysis with every branch current
kept as an unknown (Hachtel's sparse tableau with the branch voltages eliminated by KVL); the
classical MNA, which eliminates resistor, capacitor, current-source and VCCS currents, is one of
the eliminations that a decoupling certificate may perform. `E` is singular whenever the circuit
has a branch that is not a capacitor or inductor, and nothing assumes otherwise.

`Netlist.isTrajectoryOn_iff` proves that the circuit trajectories are exactly the solutions of
the descriptor system: `(φ, i)` is a trajectory if and only if `Fin.append φ i` solves
`E ż = F z + G u + b`.

## Certified stability and realizations

`Netlist.isExponentiallyStable_of_decoupling` composes the semantics with any index-one
decoupling of the equations, and `Netlist.isExponentiallyStable_of_check` with the exact checkers of
`CslibFrontier.Algorithms.LinearAlgebra.DescriptorCertificate`: a well-formed netlist, an
accepted index-one decoupling of its equations, an exactly checked equilibrium `z₀` and
exponential stability of the checked reduced matrix (for instance from an accepted dense or
sparse Lyapunov certificate) together prove that

* `z₀` is a circuit trajectory (the DC operating point),
* every differential state `x₀` (one coordinate per independent capacitor voltage or inductor
  current, after the decoupling) starts a circuit trajectory, and
* every circuit trajectory with zero input converges to `z₀` exponentially: all potentials and
  all branch currents, in the Euclidean norm of the full vector.

The supported class is the circuits whose equations have an index-one decoupling; nothing is
claimed for any other circuit. By DAE index theory, loops of capacitors and voltage sources,
cutsets of inductors and current sources, inconsistent sources and underdetermined subcircuits
have none; this characterization is not proved here, but acceptance implies existence and
uniqueness, so a circuit without trajectories, or with fewer than a decoupling would give, has no
accepted certificate (the tests prove this for an inconsistent and an index-two circuit). Failure
to find a certificate is not an instability proof.

`Netlist.isTrajectoryOn_iff_realization` gives, for selected output probes
(`Cslib.Electrical.Probe`: a node-pair voltage or a branch current) and the input ports, the
proper realization `ẋ = A x + B u`, `y - y₀ = C x + D u` after the equilibrium shift, on every
time set with unique derivatives and for every input signal, including direct feedthrough `D`.
No derivative of the input appears; an elimination that would need one has no index-one
decoupling.

## Main definitions

* `Cslib.Electrical.Element`, `Cslib.Electrical.Branch`, `Cslib.Electrical.Netlist`,
  `Cslib.Electrical.Probe`.
* `Cslib.Electrical.Netlist.check`, `Cslib.Electrical.Probe.check`: well-formedness of a netlist
  and of a probe (1-based nodes, 0-based branch positions).
* `Cslib.Electrical.Netlist.IsTrajectoryOn`: Kirchhoff semantics.
* `Cslib.Electrical.Netlist.eRows`, `fRows`, `gRows`, `bList`, `probeRows`: the rational
  modified nodal equations, computed by the kernel; `Netlist.mna` is their real descriptor
  system.

## Main results

* `Cslib.Electrical.Netlist.isTrajectoryOn_iff`: circuit trajectories are exactly the solutions
  of the modified nodal equations. The forward direction,
  `Cslib.Electrical.Netlist.IsTrajectoryOn.isSolutionOn`, holds on every time set.
* `Cslib.Electrical.Netlist.E_apply`, `F_apply`, `G_apply`, `b_apply`: the entries of `mna` are
  the rational stamps `eEntry`, `fEntry`, `gEntry` and `bEntry`.
* `Cslib.Electrical.Netlist.probeRows_mulVec`: the probe rows compute the probed quantities.
* `Cslib.Electrical.Netlist.isExponentiallyStable_of_decoupling`: exponential stability of every
  trajectory about an operating point, with existence, from any index-one decoupling of the
  modified nodal equations whose state matrix is exponentially stable.
* `Cslib.Electrical.Netlist.isExponentiallyStable_of_check`: its end-to-end certified instance
  for an accepted `Cslib.LinearAlgebra.DecouplingCert` and a checked operating point.
* `Cslib.Electrical.Netlist.isTrajectoryOn_iff_realization`: the checked proper realization for
  selected inputs and outputs.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

/-! ### Stamps and the modified nodal equations -/

/-- The coefficients of an element's equation `d/dt (eV v + eI i) = fV v + fI i + fC v_c + src
+ u_input`, with `v_c = φ_cp - φ_cn`. -/
structure Stamp where
  /-- The coefficient of the branch voltage under the derivative. -/
  eV : ℚ := 0
  /-- The coefficient of the branch current under the derivative. -/
  eI : ℚ := 0
  /-- The coefficient of the branch voltage. -/
  fV : ℚ := 0
  /-- The coefficient of the branch current. -/
  fI : ℚ := 0
  /-- The coefficient of the control voltage. -/
  fC : ℚ := 0
  /-- The positive control node. -/
  cp : ℕ := 0
  /-- The negative control node. -/
  cn : ℕ := 0
  /-- The constant source value. -/
  src : ℚ := 0
  /-- The input port added to the source value. -/
  input : Option ℕ := none

/-- The stamp of an element. -/
@[expose] def Element.stamp : Element → Stamp
  | resistor R => { fV := 1, fI := -R }
  | capacitor C => { eV := C, fI := 1 }
  | inductor L => { eI := L, fV := 1 }
  | voltageSource E input => { fV := -1, src := E, input := input }
  | currentSource J input => { fI := -1, src := J, input := input }
  | vccs g cp cn => { fI := -1, fC := g, cp := cp, cn := cn }
  | vcvs μ cp cn => { fV := -1, fC := μ, cp := cp, cn := cn }

/-- Column `j` of the row vector of the voltage `φ_p - φ_q`, with `n` potential columns. -/
@[expose] def vrow (n p q j : ℕ) : ℚ :=
  if j < n then (if p = j + 1 then 1 else 0) - (if q = j + 1 then 1 else 0) else 0

/-- Column `j` of the row vector of the current of branch `b`. -/
@[expose] def crow (n b j : ℕ) : ℚ := if j = n + b then 1 else 0

/-- The rows `f i j` for `i < a`, `j < b`. -/
@[expose] def rowsOf (a b : ℕ) (f : ℕ → ℕ → ℚ) : List (List ℚ) :=
  (List.range a).map fun i => (List.range b).map fun j => f i j

private theorem getD_rowsOf {a b : ℕ} (f : ℕ → ℕ → ℚ) {i j : ℕ} (hi : i < a) (hj : j < b) :
    ((rowsOf a b f).getD i []).getD j 0 = f i j := by
  simp [rowsOf, List.getD_eq_getElem?_getD, hi, hj]

private theorem realOfRows_rowsOf_apply {a b : ℕ} (f : ℕ → ℕ → ℚ) (i : Fin a) (j : Fin b) :
    realOfRows a b (rowsOf a b f) i j = (f i j : ℝ) := by
  rw [realOfRows, map_apply, ofLists_apply, ofList_apply, getD_rowsOf f i.is_lt j.is_lt]

/-- Entry `j` of the row of a probe. -/
@[expose] def Probe.entry (n : ℕ) : Probe → ℕ → ℚ
  | .voltage p q => vrow n p q
  | .current b => crow n b

namespace Netlist

variable (c : Netlist)

/-- The branch with index `b` (`default` beyond the list). -/
@[expose] def branch (b : ℕ) : Branch := c.branches.getD b default

/-- Entry `(r, j)` of `E`. -/
@[expose] def eEntry (r j : ℕ) : ℚ :=
  if r < c.nodes then 0 else
    let br := c.branch (r - c.nodes)
    br.elem.stamp.eV * vrow c.nodes br.pos br.neg j +
      br.elem.stamp.eI * crow c.nodes (r - c.nodes) j

/-- Entry `(r, j)` of `F`: `-incidence` in the KCL rows, the stamp in the branch rows. -/
@[expose] def fEntry (r j : ℕ) : ℚ :=
  if r < c.nodes then (if c.nodes ≤ j then -(c.branch (j - c.nodes)).incidence (r + 1) else 0)
  else
    let br := c.branch (r - c.nodes)
    br.elem.stamp.fV * vrow c.nodes br.pos br.neg j +
      br.elem.stamp.fI * crow c.nodes (r - c.nodes) j +
      br.elem.stamp.fC * vrow c.nodes br.elem.stamp.cp br.elem.stamp.cn j

/-- Entry `(r, q)` of `G`. -/
@[expose] def gEntry (r q : ℕ) : ℚ :=
  if r < c.nodes then 0 else if (c.branch (r - c.nodes)).elem.stamp.input = some q then 1 else 0

/-- Entry `r` of `b`. -/
@[expose] def bEntry (r : ℕ) : ℚ :=
  if r < c.nodes then 0 else (c.branch (r - c.nodes)).elem.stamp.src

/-- The rows of `E`. -/
@[expose] def eRows : List (List ℚ) := rowsOf c.size c.size c.eEntry
/-- The rows of `F`. -/
@[expose] def fRows : List (List ℚ) := rowsOf c.size c.size c.fEntry
/-- The rows of `G`. -/
@[expose] def gRows : List (List ℚ) := rowsOf c.size c.inputs c.gEntry
/-- The entries of `b`. -/
@[expose] def bList : List ℚ := (List.range c.size).map c.bEntry

/-- The modified nodal equations `E ż = F z + G u + b` over `ℝ`. -/
@[expose] noncomputable def mna : DescriptorSystem (Fin c.size) (Fin c.inputs) :=
  descriptorOfRows c.size c.inputs c.eRows c.fRows c.gRows c.bList

/-- The rows of the output map `H` of a list of probes. -/
@[expose] def probeRows (probes : List Probe) : List (List ℚ) :=
  rowsOf probes.length c.size fun o j => ((probes.getD o (.current 0)).entry c.nodes) j

end Netlist

/-- The value of a probe for potentials `φ` and branch currents `i`. -/
@[expose] def Probe.eval {n nb : ℕ} (φ : Fin n → ℝ) (i : Fin nb → ℝ) : Probe → ℝ
  | .voltage p q => potential φ p - potential φ q
  | .current b => if h : b < nb then i ⟨b, h⟩ else 0

/-! ### Row computations -/

section Rows

variable {K : Type*} [DivisionRing K] {n nb : ℕ} (φ : Fin n → K) (i : Fin nb → K)

/-- The voltage row `vrow n p q` applied to the unknowns `(φ, i)` is the voltage
`φ_p - φ_q`, over any division ring. -/
theorem sum_vrow (p q : ℕ) :
    ∑ j : Fin (n + nb), (vrow n p q j : K) * Fin.append φ i j = potential φ p - potential φ q := by
  rw [Fin.sum_univ_add, potential_eq_sum, potential_eq_sum, ← Finset.sum_sub_distrib]
  simp only [show ∀ j : Fin nb, vrow n p q (Fin.natAdd n j) = 0 from fun _ => by simp [vrow],
    Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.append_left, vrow, Fin.val_castAdd, j.is_lt, ↓reduceIte]
  split_ifs <;> simp

/-- The current row `crow n b` applied to the unknowns `(φ, i)` is the current `i b`, over any
division ring. -/
theorem sum_crow (b : Fin nb) :
    ∑ j : Fin (n + nb), (crow n b j : K) * Fin.append φ i j = i b := by
  rw [Fin.sum_univ_add,
    Finset.sum_eq_zero fun j _ => by simp [crow, show j.val ≠ n + b.val by omega], zero_add]
  simp [crow, ← Fin.ext_iff, apply_ite]

end Rows

namespace Netlist

variable {c : Netlist}

/-- `Netlist.branch` at a position of the list is the branch there. -/
theorem branch_eq (b : Fin c.branches.length) : c.branch b = c.branches.get b := by
  simp [branch, List.getD_eq_getElem?_getD]

/-- Entry `(r, j)` of `E` in the modified nodal equations is `eEntry r j`. -/
theorem E_apply (r j : Fin c.size) : c.mna.E r j = (c.eEntry r j : ℝ) :=
  realOfRows_rowsOf_apply _ r j

/-- Entry `(r, j)` of `F` in the modified nodal equations is `fEntry r j`. -/
theorem F_apply (r j : Fin c.size) : c.mna.F r j = (c.fEntry r j : ℝ) :=
  realOfRows_rowsOf_apply _ r j

/-- Entry `(r, q)` of `G` in the modified nodal equations is `gEntry r q`. -/
theorem G_apply (r : Fin c.size) (q : Fin c.inputs) :
    c.mna.G r q = (c.gEntry r q : ℝ) :=
  realOfRows_rowsOf_apply _ r q

/-- Entry `r` of `b` in the modified nodal equations is `bEntry r`. -/
theorem b_apply (r : Fin c.size) : c.mna.b r = (c.bEntry r : ℝ) := by
  simp [mna, descriptorOfRows, bList, ofList_apply, List.getD_eq_getElem?_getD]

private theorem E_mulVec_castAdd (z : Fin c.size → ℝ) (k : Fin c.nodes) :
    (c.mna.E *ᵥ z) (Fin.castAdd _ k) = 0 := by
  simp [mulVec, dotProduct, E_apply, eEntry]

private theorem E_mulVec_natAdd (φ : Fin c.nodes → ℝ) (i : Fin c.branches.length → ℝ)
    (b : Fin c.branches.length) :
    (c.mna.E *ᵥ Fin.append φ i) (Fin.natAdd _ b) =
      ((c.branches.get b).elem.stamp.eV : ℝ) *
          (potential φ (c.branches.get b).pos - potential φ (c.branches.get b).neg) +
        ((c.branches.get b).elem.stamp.eI : ℝ) * i b := by
  simp only [mulVec, dotProduct, E_apply, eEntry, Fin.val_natAdd,
    show ¬ (c.nodes + b.val < c.nodes) by omega, ↓reduceIte, Nat.add_sub_cancel_left, branch_eq,
    Rat.cast_add, Rat.cast_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, sum_vrow, sum_crow]

private theorem F_mulVec_castAdd (φ : Fin c.nodes → ℝ) (i : Fin c.branches.length → ℝ)
    (k : Fin c.nodes) :
    (c.mna.F *ᵥ Fin.append φ i) (Fin.castAdd _ k) =
      -∑ b, ((c.branches.get b).incidence (k + 1) : ℝ) * i b := by
  rw [mulVec, dotProduct, Fin.sum_univ_add,
    Finset.sum_eq_zero fun j _ => by simp [F_apply, fEntry, show ¬ c.nodes ≤ j.val by omega],
    zero_add, ← Finset.sum_neg_distrib]
  simp [F_apply, fEntry, branch_eq]

private theorem F_mulVec_natAdd (φ : Fin c.nodes → ℝ) (i : Fin c.branches.length → ℝ)
    (b : Fin c.branches.length) :
    (c.mna.F *ᵥ Fin.append φ i) (Fin.natAdd _ b) =
      ((c.branches.get b).elem.stamp.fV : ℝ) *
          (potential φ (c.branches.get b).pos - potential φ (c.branches.get b).neg) +
        ((c.branches.get b).elem.stamp.fI : ℝ) * i b +
        ((c.branches.get b).elem.stamp.fC : ℝ) *
          (potential φ (c.branches.get b).elem.stamp.cp -
            potential φ (c.branches.get b).elem.stamp.cn) := by
  simp only [mulVec, dotProduct, F_apply, fEntry, Fin.val_natAdd,
    show ¬ (c.nodes + b.val < c.nodes) by omega, ↓reduceIte, Nat.add_sub_cancel_left, branch_eq,
    Rat.cast_add, Rat.cast_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, sum_vrow, sum_crow]

private theorem G_mulVec_castAdd (w : Fin c.inputs → ℝ) (k : Fin c.nodes) :
    (c.mna.G *ᵥ w) (Fin.castAdd _ k) = 0 := by
  simp [mulVec, dotProduct, G_apply, gEntry]

private theorem G_mulVec_natAdd (w : Fin c.inputs → ℝ) (b : Fin c.branches.length) :
    (c.mna.G *ᵥ w) (Fin.natAdd _ b) = inputValue w (c.branches.get b).elem.stamp.input := by
  simp only [mulVec, dotProduct, G_apply, gEntry, Fin.val_natAdd,
    show ¬ (c.nodes + b.val < c.nodes) by omega, ↓reduceIte, Nat.add_sub_cancel_left, branch_eq]
  cases (c.branches.get b).elem.stamp.input with
  | none => simp [inputValue]
  | some q =>
    simp only [Option.some.injEq, inputValue]
    split_ifs with hq
    · simp only [show ∀ j : Fin c.inputs, (q = j.val) ↔ j = ⟨q, hq⟩ from
          fun _ => ⟨fun h => Fin.ext h.symm, fun h => h ▸ rfl⟩,
        apply_ite, Rat.cast_one, Rat.cast_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · exact Finset.sum_eq_zero fun j _ => by simp [show q ≠ j.val by omega]

private theorem b_castAdd (k : Fin c.nodes) : c.mna.b (Fin.castAdd _ k) = 0 := by
  simp [b_apply, bEntry]

private theorem b_natAdd (b : Fin c.branches.length) :
    c.mna.b (Fin.natAdd _ b) = ((c.branches.get b).elem.stamp.src : ℝ) := by
  simp [b_apply, bEntry, branch_eq]

end Netlist

/-! ### Element laws as stamped equations -/

private theorem hasDerivWithinAt_zero_iff {s : Set ℝ} {t y : ℝ} (hs : UniqueDiffWithinAt ℝ s t) :
    HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) y s t ↔ y = 0 :=
  ⟨fun h => hs.eq_deriv _ h (hasDerivWithinAt_const t s 0),
    fun h => by simpa [h] using hasDerivWithinAt_const t s (0 : ℝ)⟩

private theorem hasDerivWithinAt_const_mul_iff {f : ℝ → ℝ} {s : Set ℝ} {t y a : ℝ} (ha : a ≠ 0) :
    HasDerivWithinAt (fun τ => a * f τ) y s t ↔ HasDerivWithinAt f (y / a) s t :=
  ⟨fun h => by simpa [← mul_assoc, ha, div_eq_inv_mul] using h.const_mul a⁻¹,
    fun h => by simpa [mul_div_cancel₀ _ ha] using h.const_mul a⟩

/-- The element law is the stamped equation of its row. -/
private theorem Element.law_iff {n m : ℕ} {e : Element} (he : e.check n m = true) {v i : ℝ → ℝ}
    {φ : ℝ → Fin n → ℝ} {w : ℝ → Fin m → ℝ} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t) :
    e.Law v i φ w s t ↔ HasDerivWithinAt (fun τ => (e.stamp.eV : ℝ) * v τ + (e.stamp.eI : ℝ) * i τ)
      ((e.stamp.fV : ℝ) * v t + (e.stamp.fI : ℝ) * i t +
        (e.stamp.fC : ℝ) * (potential (φ t) e.stamp.cp - potential (φ t) e.stamp.cn) +
        inputValue (w t) e.stamp.input + (e.stamp.src : ℝ)) s t := by
  cases e with
  | capacitor C | inductor C =>
    have hC : (C : ℝ) ≠ 0 := by exact_mod_cast (by simpa [Element.check] using he : 0 < C).ne'
    simp [Element.Law, Element.stamp, inputValue, hasDerivWithinAt_const_mul_iff hC]
  | _ =>
    simp only [Element.Law, Element.stamp, Rat.cast_zero, zero_mul, add_zero, zero_add,
      Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, inputValue, hasDerivWithinAt_zero_iff hs]
    grind

/-- The forward direction of `Element.law_iff`, which needs no unique derivatives: the
algebraic laws give the constant `0` under the derivative. -/
private theorem Element.law_imp {n m : ℕ} {e : Element} (he : e.check n m = true) {v i : ℝ → ℝ}
    {φ : ℝ → Fin n → ℝ} {w : ℝ → Fin m → ℝ} {s : Set ℝ} {t : ℝ} (h : e.Law v i φ w s t) :
    HasDerivWithinAt (fun τ => (e.stamp.eV : ℝ) * v τ + (e.stamp.eI : ℝ) * i τ)
      ((e.stamp.fV : ℝ) * v t + (e.stamp.fI : ℝ) * i t +
        (e.stamp.fC : ℝ) * (potential (φ t) e.stamp.cp - potential (φ t) e.stamp.cn) +
        inputValue (w t) e.stamp.input + (e.stamp.src : ℝ)) s t := by
  cases e with
  | capacitor C | inductor C =>
    have hC : (C : ℝ) ≠ 0 := by exact_mod_cast (by simpa [Element.check] using he : 0 < C).ne'
    simpa [Element.Law, Element.stamp, inputValue, hasDerivWithinAt_const_mul_iff hC] using h
  | _ =>
    simp only [Element.Law, Element.stamp, Rat.cast_zero, zero_mul, add_zero, zero_add,
      Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, inputValue] at h ⊢
    convert hasDerivWithinAt_const t s (0 : ℝ)
    linarith

namespace Netlist

variable {c : Netlist}

/-- **Circuit trajectories solve the modified nodal equations**, on every time set: the forward
direction of `isTrajectoryOn_iff`, which needs no unique derivatives. -/
theorem IsTrajectoryOn.isSolutionOn (hc : c.check = true) {s : Set ℝ} {u : ℝ → Fin c.inputs → ℝ}
    {φ : ℝ → Fin c.nodes → ℝ} {i : ℝ → Fin c.branches.length → ℝ}
    (h : c.IsTrajectoryOn u φ i s) :
    c.mna.IsSolutionOn u (fun t => Fin.append (φ t) (i t)) s := by
  intro t ht
  rw [hasDerivWithinAt_pi, Fin.forall_fin_add]
  refine ⟨fun k => ?_, fun b => ?_⟩
  · simpa only [Pi.add_apply, E_mulVec_castAdd, F_mulVec_castAdd, G_mulVec_castAdd, b_castAdd,
      add_zero, h.kcl t ht k, neg_zero] using hasDerivWithinAt_const t s (0 : ℝ)
  · simpa only [Pi.add_apply, E_mulVec_natAdd, F_mulVec_natAdd, G_mulVec_natAdd, b_natAdd] using
      Element.law_imp ((Bool.and_eq_true _ _).mp (List.all_eq_true.1 hc _ (List.get_mem _ _))).2
        (h.law t ht b)

/-- **Circuit trajectories are the solutions of the modified nodal equations.** For a
well-formed netlist and a time set with unique derivatives (such as `[0, ∞)`), potentials `φ` and
branch currents `i` form a Kirchhoff trajectory with input `u` exactly when `z = (φ, i)` solves
`E ż = F z + G u + b`. -/
theorem isTrajectoryOn_iff (hc : c.check = true) {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ} {i : ℝ → Fin c.branches.length → ℝ} :
    c.IsTrajectoryOn u φ i s ↔ c.mna.IsSolutionOn u (fun t => Fin.append (φ t) (i t)) s := by
  refine ⟨fun h => h.isSolutionOn hc, fun h => ?_⟩
  have hrow (t : ℝ) (ht : t ∈ s) := (Fin.forall_fin_add _).1 (hasDerivWithinAt_pi.1 (h t ht))
  refine ⟨fun t ht k => ?_, fun t ht b => ?_⟩
  · simpa only [Pi.add_apply, E_mulVec_castAdd, F_mulVec_castAdd, G_mulVec_castAdd, b_castAdd,
      add_zero, hasDerivWithinAt_zero_iff (hs t ht), neg_eq_zero] using (hrow t ht).1 k
  · rw [Element.law_iff ((Bool.and_eq_true _ _).mp (List.all_eq_true.1 hc _ (List.get_mem _ _))).2
      (hs t ht)]
    simpa only [Pi.add_apply, E_mulVec_natAdd, F_mulVec_natAdd, G_mulVec_natAdd, b_natAdd]
      using (hrow t ht).2 b

/-- The probe rows compute the probed quantities. -/
theorem probeRows_mulVec (probes : List Probe) (φ : Fin c.nodes → ℝ)
    (i : Fin c.branches.length → ℝ) :
    realOfRows probes.length c.size (c.probeRows probes) *ᵥ Fin.append φ i =
      fun o => (probes.get o).eval φ i := by
  funext o
  simp only [probeRows, mulVec, dotProduct, realOfRows_rowsOf_apply,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem o.is_lt, Option.getD_some,
    List.get_eq_getElem]
  cases probes[o.val] with
  | voltage p q => exact sum_vrow φ i p q
  | current b =>
    simp only [Probe.entry, Probe.eval]
    split_ifs with hb
    · exact sum_crow φ i ⟨b, hb⟩
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hj : j.val < c.nodes + c.branches.length := j.is_lt
      simp [crow, show j.val ≠ c.nodes + b by omega]

/-- A vector of unknowns as a pair of potentials and branch currents. -/
private theorem append_split (z : Fin c.size → ℝ) :
    Fin.append (fun j => z (Fin.castAdd _ j)) (fun b => z (Fin.natAdd _ b)) = z :=
  Fin.append_castAdd_natAdd

/-- **Exponential stability of a circuit from a decoupling.** Let the netlist be well formed, `D`
an index-one decoupling of its modified nodal equations, `z₀` an equilibrium, and `ẋ = A x`
exponentially stable for the state matrix of `D`. Then, with zero input, `z₀` is a circuit
trajectory, every differential state `x₀` (read through `D.Q₁'`) starts a circuit trajectory on
`[0, ∞)`, and every circuit trajectory on `[0, ∞)` converges to `z₀` exponentially in the
Euclidean norm of all potentials and branch currents. -/
theorem isExponentiallyStable_of_decoupling {κ ρ : Type*} [Fintype κ] [Fintype ρ]
    [DecidableEq κ] [DecidableEq ρ] (hc : c.check = true) (D : c.mna.IndexOneDecoupling κ ρ)
    {z₀ : Fin c.size → ℝ} (heq : c.mna.IsEquilibrium z₀)
    (hA : (toEuclideanCLM (𝕜 := ℝ) D.A).IsExponentiallyStable) :
    c.IsTrajectoryOn 0 (fun _ j => z₀ (Fin.castAdd _ j)) (fun _ b => z₀ (Fin.natAdd _ b))
        (Ici 0) ∧
      (∀ x₀ : κ → ℝ, ∃ φ i, c.IsTrajectoryOn 0 φ i (Ici 0) ∧
        D.Q₁' *ᵥ Fin.append (φ 0) (i 0) = x₀) ∧
      ∃ M α : ℝ, 0 < α ∧ ∀ φ i, c.IsTrajectoryOn 0 φ i (Ici 0) → ∀ t ≥ 0,
        ‖WithLp.toLp 2 (Fin.append (φ t) (i t) - z₀)‖ ≤
          M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (Fin.append (φ 0) (i 0) - z₀)‖ := by
  have hs := uniqueDiffOn_Ici (0 : ℝ)
  refine ⟨(isTrajectoryOn_iff hc hs).2
    (by simpa only [append_split] using heq.isSolutionOn (Ici 0)), fun x₀ => ?_, ?_⟩
  · obtain ⟨z, hz, h0⟩ := (D.exists_isSolutionOn_Ici_iff (u := 0) continuousOn_const
      (D.reconstruct x₀ 0)).2 (by simp [D.Q₁'_mulVec_reconstruct])
    exact ⟨fun t j => z t (Fin.castAdd _ j), fun t b => z t (Fin.natAdd _ b),
      (isTrajectoryOn_iff hc hs).2 (by simpa only [append_split] using hz),
      by rw [append_split, h0, D.Q₁'_mulVec_reconstruct]⟩
  · obtain ⟨_, M, α, hα, hM⟩ := D.isExponentiallyStableAt heq hA
    exact ⟨M, α, hα, fun φ i h t ht => hM _ ((isTrajectoryOn_iff hc hs).1 h) t ht⟩

/-- **Certified exponential stability of a circuit.** Let the netlist be well formed, let `d`
be an accepted index-one decoupling of its modified nodal equations, `z₀` an exactly checked
equilibrium (`F z₀ + b = 0`), and let `ẋ = A x` be exponentially stable for the checked reduced
matrix `d.A`, for instance by an accepted Lyapunov certificate
(`Cslib.LinearAlgebra.LyapunovCert.isExponentiallyStable_of_check`). Then, with zero input,

1. the operating point `z₀ = (φ₀, i₀)` is a (constant) circuit trajectory;
2. every differential state `x₀`, read through `Q₁'`, starts a circuit trajectory on `[0, ∞)`;
3. every circuit trajectory on `[0, ∞)` converges to `z₀` exponentially: for constants `M` and
   `α > 0` independent of the trajectory, `‖(φ t, i t) - z₀‖ ≤ M exp (-α t) ‖(φ 0, i 0) - z₀‖`
   in the Euclidean norm of all potentials and branch currents.

This is `isExponentiallyStable_of_decoupling` for `DecouplingCert.toDecoupling`. -/
theorem isExponentiallyStable_of_check {d : DecouplingCert} {z₀ : List ℚ}
    (hc : c.check = true) (hd : d.check c.size c.eRows c.fRows = true)
    (hz : isEquilibriumRows c.size c.fRows c.bList z₀ = true)
    (hA : (toEuclideanCLM (𝕜 := ℝ) (realOfRows d.k d.k d.A)).IsExponentiallyStable) :
    c.IsTrajectoryOn 0 (fun _ j => realOfList c.size z₀ (Fin.castAdd _ j))
        (fun _ b => realOfList c.size z₀ (Fin.natAdd _ b)) (Ici 0) ∧
      (∀ x₀ : Fin d.k → ℝ, ∃ φ i, c.IsTrajectoryOn 0 φ i (Ici 0) ∧
        realOfRows d.k c.size d.Q₁' *ᵥ Fin.append (φ 0) (i 0) = x₀) ∧
      ∃ M α : ℝ, 0 < α ∧ ∀ φ i, c.IsTrajectoryOn 0 φ i (Ici 0) → ∀ t ≥ 0,
        ‖WithLp.toLp 2 (Fin.append (φ t) (i t) - realOfList c.size z₀)‖ ≤
          M * Real.exp (-(α * t)) *
            ‖WithLp.toLp 2 (Fin.append (φ 0) (i 0) - realOfList c.size z₀)‖ :=
  isExponentiallyStable_of_decoupling hc
    (DecouplingCert.toDecoupling (m := c.inputs) (G := c.gRows) (b := c.bList) hd)
    (isEquilibrium_of_isEquilibriumRows hz)
    (DecouplingCert.A_toDecoupling (m := c.inputs) (G := c.gRows) (b := c.bList) hd ▸ hA)

/-- The checked realization of a circuit for the probes `probes` and its input ports, with the
rational matrices computed from the decoupling `d` (`DecouplingCert.A`, `reducedB`,
`outputC` and `feedthroughD`). -/
@[expose] noncomputable def realization (d : DecouplingCert) (probes : List Probe) :
    LTISystem (Fin d.k) (Fin c.inputs) (Fin probes.length) where
  A := realOfRows d.k d.k d.A
  B := realOfRows d.k c.inputs (d.reducedB c.size c.inputs c.gRows)
  C := realOfRows probes.length d.k (d.outputC c.size probes.length (c.probeRows probes))
  D := realOfRows probes.length c.inputs
    (d.feedthroughD c.size probes.length c.inputs (c.probeRows probes) c.gRows)

/-- **Checked proper realization.** Let the netlist be well formed, `d` an accepted decoupling
and `z₀` a checked equilibrium. On a time set with unique derivatives (such as `[0, ∞)`) and for
every input signal `u`, `(φ, i)` is a circuit trajectory exactly when

1. the vector `z = (φ, i)` is reconstructed from the state `x = Q₁' (z - z₀)` and the input:
   `z = z₀ + Q₁ x - Q₂ P₂ G u`, and
2. `x` solves `ẋ = A x + B u` of `c.realization d probes`.

The probed outputs then satisfy `y - y₀ = C x + D u` (`IsTrajectoryOn.probe_sub_eq`). -/
theorem isTrajectoryOn_iff_realization {d : DecouplingCert} {z₀ : List ℚ} (hc : c.check = true)
    (hd : d.check c.size c.eRows c.fRows = true)
    (hz : isEquilibriumRows c.size c.fRows c.bList z₀ = true) (probes : List Probe)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin c.branches.length → ℝ} :
    c.IsTrajectoryOn u φ i s ↔
      (∀ t ∈ s, Fin.append (φ t) (i t) = realOfList c.size z₀ +
          realOfRows c.size d.k d.Q₁ *ᵥ (realOfRows d.k c.size d.Q₁' *ᵥ
            (Fin.append (φ t) (i t) - realOfList c.size z₀)) -
          realOfRows c.size d.r d.Q₂ *ᵥ (realOfRows d.r c.size d.P₂ *ᵥ
            (realOfRows c.size c.inputs c.gRows *ᵥ u t))) ∧
      (c.realization d probes).IsSolutionOn u
        (fun t => realOfRows d.k c.size d.Q₁' *ᵥ (Fin.append (φ t) (i t) - realOfList c.size z₀))
        s := by
  rw [isTrajectoryOn_iff hc hs]
  have h := (DecouplingCert.toDecoupling (m := c.inputs) (G := c.gRows) (b := c.bList)
    hd).isSolutionOn_iff_realization (u := u) (z := fun t => Fin.append (φ t) (i t))
    (realOfRows probes.length c.size (c.probeRows probes))
    (isEquilibrium_of_isEquilibriumRows hz) hs
  rwa [DecouplingCert.realization_toDecoupling] at h

/-- **Output equation.** Along a circuit trajectory, the probed outputs differ from their values
at the operating point by `C x + D u`, where `x = Q₁' (z - z₀)` is the realization's state. -/
theorem IsTrajectoryOn.probe_sub_eq {d : DecouplingCert} {z₀ : List ℚ} (hc : c.check = true)
    (hd : d.check c.size c.eRows c.fRows = true)
    (hz : isEquilibriumRows c.size c.fRows c.bList z₀ = true) (probes : List Probe)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin c.branches.length → ℝ} (h : c.IsTrajectoryOn u φ i s) {t : ℝ} (ht : t ∈ s) :
    (fun o => (probes.get o).eval (φ t) (i t)) -
        (fun o => (probes.get o).eval (fun j => realOfList c.size z₀ (Fin.castAdd _ j))
          (fun b => realOfList c.size z₀ (Fin.natAdd _ b))) =
      (c.realization d probes).C *ᵥ
          (realOfRows d.k c.size d.Q₁' *ᵥ (Fin.append (φ t) (i t) - realOfList c.size z₀)) +
        (c.realization d probes).D *ᵥ u t := by
  have hout := (DecouplingCert.toDecoupling (m := c.inputs) (G := c.gRows) (b := c.bList)
    hd).output_eq (realOfRows probes.length c.size (c.probeRows probes))
    (((isTrajectoryOn_iff_realization hc hd hz probes hs).1 h).1 t ht)
  rw [DecouplingCert.realization_toDecoupling] at hout
  rwa [← probeRows_mulVec, ← probeRows_mulVec, append_split]

end Netlist

end Cslib.Electrical
