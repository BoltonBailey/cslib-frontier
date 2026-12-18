/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.DCCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
import CslibFrontier.Algorithms.LinearAlgebra.PencilCertificate

/-!
# Ports of a netlist, DC port behaviour, and Thévenin and Norton equivalents

## Ports

A **port** (`Cslib.Electrical.Port`) of a netlist is a pair of nodes `pos`, `neg` (1-based, `0`
is the ground). Its signals are the **port voltage** `V = φ_pos - φ_neg` and the **port current**
`I`, which enters the netlist at `pos` and leaves it at `neg`. The ports of a netlist need not be
disjoint, and a port's two currents are paired by definition: whatever enters at `pos` leaves at
`neg`.

`Netlist.withPorts c ports` is `c` with every port driven by an ideal current source of arbitrary
value: for port `k` it adds a node `c.nodes + k + 1` (the **port node**, `Netlist.portNode`), to
which no branch is attached, and a branch from `neg` to `pos` carrying the current `φ_portNode`,
written as a voltage-controlled current source of gain `1` controlled by the port node. KCL puts
no constraint on the port node, so its potential is a free unknown and the port current is any
real number. Any trajectory or operating point of `c.withPorts ports` describes `c` with the
port currents injected; this is the netlist form of the port shared with
cslib-community/cslib-frontier#9010.

## DC port behaviour

An **operating point** (`Netlist.IsOperatingPoint`) is a constant circuit trajectory
(`Netlist.IsTrajectoryOn` on all times, with constant potentials, currents and input); for a
well-formed netlist it is a solution of `F z + G u + b = 0` (`Netlist.isOperatingPoint_iff`), in
which a capacitor carries no current and an inductor has no voltage. The **DC port behaviour**
`Netlist.DCPortBehavior c ports u V I` is the relation between port voltages `V` and currents
`I` for which `c.withPorts ports` has an operating point with input `u`.

The relation is affine (`Netlist.DCPortBehavior.affine`). Hence the **Thévenin theorem**
`Netlist.exists_impedance_of_unique`: if every port current vector `I` has exactly one port
voltage vector `V`, then `V = V₀ + Z I` for a vector `V₀` and a matrix `Z`, for every `I`; and
the **Norton theorem** `Netlist.exists_admittance_of_unique` with the roles exchanged. For one
port these are `V = V_th + Z_th I` and `I = I_N + Y_N V`.

## Computing the port behaviour over `ℚ`

`Netlist.portForm? c ports s` computes, for a selection `s` of the free signal of each port
(`s k = true`: the current `I k` is free and the voltage `V k` dependent, as with a test current
source; `false`: the reverse, as with a test voltage source), an offset `x₀` and a matrix `K` such
that the dependent signals are `x₀ + K` times the free signals (`Netlist.portSelect`). It works
on the modified nodal equations of `c.withPorts ports` with zero input:

* a solution `y₀` with zero free signals and one solution `d_k` per unit free signal, by
  Gaussian elimination (`Cslib.LinearAlgebra.ratSolve`), give `x₀` and the columns of `K`;
* rows `W` with `W F = D - K S`, where `S` and `D` read the free and dependent signals, show
  that every solution has the dependent signals `x₀ + K` times the free ones, even when the
  equations do not determine all potentials and currents.

The result is checked exactly (`Netlist.checkPortCert`), and returned only when the check
passes. `Netlist.dcPortBehavior_iff_of_checkPortCert` proves that an accepted certificate, from
this generator or any other, describes the port behaviour, and
`Netlist.dcPortBehavior_iff_of_portForm` that the computed result does:
`V = x₀ + Z I` (impedance parameters, all `s k = true`), `I = x₀ + Y V` (admittance), or a hybrid
form. `none` means only that no such form was found.

For one port, `Netlist.classifyOnePort` tries the Thévenin form, then the Norton form, and
otherwise looks for a certificate (`Netlist.checkDCContradiction`) that the netlist with the port
driven has **no operating point at all**, as for two ideal voltage sources of different values in
parallel. Such a one-port is reported (`OnePortForm.noOperatingPoint`), not given an equivalent;
anything else is `OnePortForm.unclassified`.

Joining netlists at ports (with the open-terminal semantics of
`CslibFrontier.Languages.Electrical.NetlistJoin`) is not done here; it is tracked in
cslib-community/cslib-frontier#9014. `CslibFrontier.Languages.Electrical.TwoPort` gives the
connections of port behaviours.

## Main definitions

* `Cslib.Electrical.Port`, `Cslib.Electrical.Netlist.withPorts`,
  `Cslib.Electrical.Netlist.IsOperatingPoint`, `Cslib.Electrical.Netlist.DCPortBehavior`.
* `Cslib.Electrical.Netlist.PortCert`, `Netlist.portCert`, `Netlist.PortCert.check`,
  `Netlist.checkPortCert`, `Netlist.portCertForm`, `Netlist.portForm?`,
  `Cslib.Electrical.Netlist.classifyOnePort`.

## Main results

* `Netlist.isOperatingPoint_iff`, `Netlist.withPorts_check`.
* `Netlist.DCPortBehavior.affine`, `Netlist.exists_impedance_of_unique`,
  `Netlist.exists_admittance_of_unique`: Thévenin and Norton.
* `Netlist.dcPortBehavior_iff_of_checkPortCert`: soundness of the certificate check.
* `Netlist.dcPortBehavior_iff_of_portForm`: soundness of the computation, and its impedance and
  admittance forms `Netlist.dcPortBehavior_iff_impedance`, `Netlist.dcPortBehavior_iff_admittance`.
* `Netlist.oneDC_iff_of_classify_thevenin`, `Netlist.oneDC_iff_of_classify_norton`,
  `Netlist.not_oneDC_of_classify_noOperatingPoint`.

## References

* [DesoerKuh1969], Ch. 16, §3 (pp. 667–678): the Thévenin–Norton theorem, stated on p. 669 and
  proved in §3.3 (p. 675), for one terminal pair of a linear network that may contain dependent
  sources, under the hypothesis that the network has a unique solution when the port is driven by
  a source (p. 669; Remark 1, p. 671). `Netlist.exists_impedance_of_unique` and
  `Netlist.exists_admittance_of_unique` state it for DC operating points and for `n` ports, which
  the book does not state, and assume only that the port signals, not the internal potentials and
  currents, are unique. The port convention (the two currents of a port paired, the current
  entering at `pos`) is Ch. 17, §2, Eq. 2.1 (pp. 715–716) and p. 746.

The computation and the proofs do not follow a source.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

/-- A port of a netlist: the current `I` enters at node `pos` and leaves at node `neg` (both
1-based, `0` is the ground), and the port voltage is `φ_pos - φ_neg`. -/
structure Port where
  /-- The terminal where the port current enters. -/
  pos : ℕ
  /-- The terminal where the port current leaves. -/
  neg : ℕ
  deriving Inhabited

/-- Whether a port names existing nodes of the netlist. -/
@[expose] def Port.check (c : Netlist) (p : Port) : Bool := p.pos ≤ c.nodes && p.neg ≤ c.nodes

/-- If `sumIsZero m (rowsMulVec m N A x) [] = true`, then
`realOfRows m N A *ᵥ realOfList N x = 0`. -/
theorem realOfRows_mulVec_eq_zero_of_sumIsZero {m N : ℕ} {A : List (List ℚ)} {x : List ℚ}
    (h : sumIsZero m (rowsMulVec m N A x) [] = true) :
    realOfRows m N A *ᵥ realOfList N x = 0 := by
  rw [realOfRows_mulVec]
  funext k
  have hk := sumIsZero_iff.1 h k k.is_lt
  simp only [List.getD_nil, add_zero] at hk
  simp only [realOfList, ofList_apply, hk, Rat.cast_zero, Pi.zero_apply]

namespace Netlist

variable (c : Netlist) {n : ℕ}

/-- The port node of port `k` in `c.withPorts ports`: `c.nodes + k + 1`. -/
@[expose] def portNode (k : ℕ) : ℕ := c.nodes + k + 1

/-- The netlist `c` with its ports driven by current sources of arbitrary value: for port `k`, a
new node `portNode k` with no branch attached, and a branch from `neg` to `pos` whose current is
the potential of that node. -/
@[expose] def withPorts (ports : Fin n → Port) : Netlist where
  nodes := c.nodes + n
  inputs := c.inputs
  branches := c.branches ++
    List.ofFn fun k : Fin n => ⟨(ports k).neg, (ports k).pos, .vccs 1 (c.portNode k) 0⟩

/-- An **operating point**: constant potentials and branch currents that form a circuit
trajectory, at all times, with the constant input `u`. -/
@[expose] def IsOperatingPoint (u : Fin c.inputs → ℝ) (φ : Fin c.nodes → ℝ)
    (i : Fin c.branches.length → ℝ) : Prop :=
  c.IsTrajectoryOn (fun _ => u) (fun _ => φ) (fun _ => i) univ

/-- The **DC port behaviour**: the port voltages `V` and inward port currents `I` for which the
netlist with its ports driven has an operating point with input `u`. -/
@[expose] def DCPortBehavior (ports : Fin n → Port) (u : Fin c.inputs → ℝ) (V I : Fin n → ℝ) :
    Prop :=
  ∃ φ i, (c.withPorts ports).IsOperatingPoint u φ i ∧ ∀ k,
    V k = potential φ (ports k).pos - potential φ (ports k).neg ∧
      I k = potential φ (c.portNode k)

variable {c}

/-- **Operating points are the solutions of the DC equations** `F z + G u + b = 0`. -/
theorem isOperatingPoint_iff (hc : c.check = true) {u : Fin c.inputs → ℝ} {φ : Fin c.nodes → ℝ}
    {i : Fin c.branches.length → ℝ} :
    c.IsOperatingPoint u φ i ↔ c.mna.F *ᵥ Fin.append φ i + c.mna.G *ᵥ u + c.mna.b = 0 := by
  rw [IsOperatingPoint, isTrajectoryOn_iff hc uniqueDiffOn_univ, DescriptorSystem.IsSolutionOn]
  simp only [mem_univ, forall_const, hasDerivWithinAt_univ]
  exact ⟨fun h => (h 0).unique (hasDerivAt_const _ _), fun h t => h ▸ hasDerivAt_const _ _⟩

private theorem Element.check_mono {e : Element} {n n' m : ℕ} (h : n ≤ n')
    (he : e.check n m = true) : e.check n' m = true := by
  cases e <;> simp_all [Element.check] <;> omega

/-- Driving well-formed ports keeps a netlist well formed. -/
theorem withPorts_check (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) : (c.withPorts ports).check = true := by
  simp only [check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
  dsimp only [withPorts]
  simp only [List.mem_append, List.mem_ofFn]
  rintro br (hbr | hbr)
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hc br hbr
    exact ⟨⟨by omega, by omega⟩, Element.check_mono (by omega) h3⟩
  · obtain ⟨k, rfl⟩ := hbr
    have := hp k
    simp only [Port.check, Bool.and_eq_true, decide_eq_true_eq] at this
    have := k.is_lt
    simp only [Element.check, portNode, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, decide_eq_true (by omega), by omega⟩

/-- `c.withPorts ports` has the branches of `c` and one branch per port. -/
theorem length_withPorts (ports : Fin n → Port) :
    (c.withPorts ports).branches.length = c.branches.length + n := by
  simp [withPorts]

/-- The position of branch `b` of `c` among the branches of `c.withPorts ports`. -/
theorem lt_length_withPorts (ports : Fin n → Port) (b : Fin c.branches.length) :
    (b : ℕ) < (c.withPorts ports).branches.length := by
  rw [length_withPorts]; omega

/-- The position of the branch of port `k` among the branches of `c.withPorts ports`. -/
theorem add_lt_length_withPorts (ports : Fin n → Port) (k : Fin n) :
    c.branches.length + k < (c.withPorts ports).branches.length := by
  rw [length_withPorts]; omega

/-- The branches of `c` come first in `c.withPorts ports`. -/
theorem get_withPorts_left (ports : Fin n → Port) {b : ℕ} (hb : b < c.branches.length)
    (h : b < (c.withPorts ports).branches.length) :
    (c.withPorts ports).branches.get ⟨b, h⟩ = c.branches.get ⟨b, hb⟩ := by
  simp [withPorts, List.getElem_append_left hb]

/-- The branch of port `j` in `c.withPorts ports`: from `neg` to `pos`, carrying the potential of
the port node. -/
theorem get_withPorts_right (ports : Fin n → Port) (j : Fin n)
    (h : c.branches.length + j < (c.withPorts ports).branches.length) :
    (c.withPorts ports).branches.get ⟨c.branches.length + j, h⟩ =
      ⟨(ports j).neg, (ports j).pos, .vccs 1 (c.portNode j) 0⟩ := by
  simp [withPorts, List.getElem_append_right]

/-- A sum over the branches of `c.withPorts ports` splits into the branches of `c` and the port
branches. -/
theorem sum_withPorts {M : Type*} [AddCommMonoid M] (ports : Fin n → Port)
    (f : Fin (c.withPorts ports).branches.length → M) :
    ∑ b, f b = ∑ b : Fin c.branches.length, f ⟨b, lt_length_withPorts ports b⟩ +
      ∑ k : Fin n, f ⟨c.branches.length + k, add_lt_length_withPorts ports k⟩ := by
  rw [Fintype.sum_equiv (finCongr (length_withPorts ports)) f
    (fun b => f (Fin.cast (length_withPorts ports).symm b)) fun b => rfl, Fin.sum_univ_add]
  rfl

/-! ### Affinity and the Thévenin and Norton theorems -/

private theorem potential_affine {m : ℕ} (φ₁ φ₂ : Fin m → ℝ) (t : ℝ) (p : ℕ) :
    potential (φ₁ + t • (φ₂ - φ₁)) p = potential φ₁ p + t * (potential φ₂ p - potential φ₁ p) := by
  unfold potential
  split_ifs <;> simp

private theorem append_affine {a b : ℕ} (φ₁ φ₂ : Fin a → ℝ) (i₁ i₂ : Fin b → ℝ) (t : ℝ) :
    Fin.append (φ₁ + t • (φ₂ - φ₁)) (i₁ + t • (i₂ - i₁)) =
      Fin.append φ₁ i₁ + t • (Fin.append φ₂ i₂ - Fin.append φ₁ i₁) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;> simp

/-- **The DC port behaviour is affine**: it contains the line through any two of its points. -/
theorem DCPortBehavior.affine (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) {u : Fin c.inputs → ℝ} {V₁ I₁ V₂ I₂ : Fin n → ℝ}
    (h₁ : c.DCPortBehavior ports u V₁ I₁) (h₂ : c.DCPortBehavior ports u V₂ I₂) (t : ℝ) :
    c.DCPortBehavior ports u (V₁ + t • (V₂ - V₁)) (I₁ + t • (I₂ - I₁)) := by
  have hc' := withPorts_check hc hp
  obtain ⟨φ₁, i₁, hop₁, hk₁⟩ := h₁
  obtain ⟨φ₂, i₂, hop₂, hk₂⟩ := h₂
  refine ⟨φ₁ + t • (φ₂ - φ₁), i₁ + t • (i₂ - i₁), ?_, fun k => ?_⟩
  · have e₁ := (isOperatingPoint_iff hc').1 hop₁
    have e₂ := (isOperatingPoint_iff hc').1 hop₂
    refine (isOperatingPoint_iff hc').2 ?_
    rw [append_affine, mulVec_add, mulVec_smul, mulVec_sub]
    linear_combination (norm := module) (1 - t) • e₁ + t • e₂
  · refine ⟨?_, ?_⟩
    · rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, potential_affine,
        potential_affine, (hk₁ k).1, (hk₂ k).1]
      ring
    · rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, potential_affine, (hk₁ k).2,
        (hk₂ k).2]

/-- A relation closed under affine combinations that is the graph of a function is the graph of
an affine function. -/
private theorem exists_affine_of_unique {R : (Fin n → ℝ) → (Fin n → ℝ) → Prop}
    (hR : ∀ x₁ y₁ x₂ y₂, R x₁ y₁ → R x₂ y₂ → ∀ t : ℝ,
      R (x₁ + t • (x₂ - x₁)) (y₁ + t • (y₂ - y₁)))
    (h : ∀ x, ∃! y, R x y) :
    ∃ (y₀ : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ), ∀ x y, R x y ↔ y = y₀ + K *ᵥ x := by
  choose f hf huniq using h
  have hsmul : ∀ x (t : ℝ), f (t • x) = f 0 + t • (f x - f 0) := fun x t =>
    (huniq _ _ (by simpa using hR 0 (f 0) x (f x) (hf 0) (hf x) t)).symm
  have hmid : ∀ x y, f ((1 / 2 : ℝ) • (x + y)) = f x + (1 / 2 : ℝ) • (f y - f x) := fun x y =>
    (huniq _ _ (by
      convert hR x (f x) y (f y) (hf x) (hf y) (1 / 2) using 1
      module)).symm
  let g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x => f x - f 0
      map_add' := fun x y => by
        have h2 := hsmul ((1 / 2 : ℝ) • (x + y)) 2
        rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, hmid] at h2
        rw [h2]
        module
      map_smul' := fun t x => by
        simp only [RingHom.id_apply, hsmul x t]
        module }
  refine ⟨f 0, LinearMap.toMatrix' g, fun x y => ⟨fun hxy => ?_, fun hy => hy ▸ ?_⟩⟩
  · rw [LinearMap.toMatrix'_mulVec, huniq x y hxy]
    simp [g]
  · rw [LinearMap.toMatrix'_mulVec]
    simpa [g] using hf x

/-- **Thévenin's theorem** for DC port behaviours (`n` ports, independent and controlled
sources): if every vector of port currents `I` has exactly one vector of port voltages `V`, then
`V = V₀ + Z I` for every `I`, with the open-circuit voltages `V₀` and the impedance matrix `Z`. -/
theorem exists_impedance_of_unique (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) {u : Fin c.inputs → ℝ}
    (h : ∀ I, ∃! V, c.DCPortBehavior ports u V I) :
    ∃ (V₀ : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
      ∀ V I, c.DCPortBehavior ports u V I ↔ V = V₀ + Z *ᵥ I :=
  exists_affine_of_unique (R := fun I V => c.DCPortBehavior ports u V I)
    (fun _ _ _ _ h₁ h₂ t => DCPortBehavior.affine hc hp h₁ h₂ t) h |>.imp
    fun _ ⟨Z, hZ⟩ => ⟨Z, fun V I => hZ I V⟩

/-- **Norton's theorem** for DC port behaviours: if every vector of port voltages `V` has exactly
one vector of port currents `I`, then `I = I₀ + Y V` for every `V`. -/
theorem exists_admittance_of_unique (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) {u : Fin c.inputs → ℝ}
    (h : ∀ V, ∃! I, c.DCPortBehavior ports u V I) :
    ∃ (I₀ : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ),
      ∀ V I, c.DCPortBehavior ports u V I ↔ I = I₀ + Y *ᵥ V :=
  exists_affine_of_unique (R := fun V I => c.DCPortBehavior ports u V I)
    (fun _ _ _ _ h₁ h₂ t => DCPortBehavior.affine hc hp h₁ h₂ t) h

/-! ### Computing the port behaviour -/

/-- The signals selected by `s`: the current `I k` where `s k`, the voltage `V k` elsewhere. -/
@[expose] def portSelect (s : Fin n → Bool) (V I : Fin n → ℝ) (k : Fin n) : ℝ :=
  if s k then I k else V k

variable (c)

/-- The rows of `c.withPorts ports` that read the selected signals: for port `k`, the port
node's potential (the current) where `s k`, the port voltage elsewhere. -/
@[expose] def portRows (ports : Fin n → Port) (s : Fin n → Bool) : List (List ℚ) :=
  (c.withPorts ports).probeRows (List.ofFn fun k =>
    if s k then .voltage (c.portNode k) 0 else .voltage (ports k).pos (ports k).neg)

/-- A certificate for the port behaviour of a netlist with a selection of free signals: a
solution `y₀` with zero free signals, the solutions `d_k` for unit free signals (the columns of
`dirs`, `size × n`), and rows `dual` (`n × size`) that combine the equations into the dependent
signals minus `K` times the free ones. -/
structure PortCert where
  /-- A solution with zero free signals. -/
  y₀ : List ℚ
  /-- One solution of the homogeneous equations per unit free signal, as columns. -/
  dirs : List (List ℚ)
  /-- Rows combining the equations into the relation. -/
  dual : List (List ℚ)

/-- The checks of a port certificate, for the equations `F y + b = 0` in `N` unknowns and the
rows `S` (free signals) and `D` (dependent signals) of `n` ports, with `K = D · dirs`:
`F y₀ + b = 0`, `S y₀ = 0`, `F · dirs = 0`, `S · dirs = 1` and `dual · F = D - K S`. -/
@[expose] def PortCert.check (N n : ℕ) (F : List (List ℚ)) (b : List ℚ) (S D : List (List ℚ))
    (cert : PortCert) : Bool :=
  isEquilibriumRows N F b cert.y₀ && sumIsZero n (rowsMulVec n N S cert.y₀) [] &&
    isZeroRows N n (rowsMul N N n F cert.dirs) && isOneRows n (rowsMul n N n S cert.dirs) &&
    isZeroRows n N (rowsMap₂ (· - ·) n N (rowsMul n N N cert.dual F)
      (rowsMap₂ (· - ·) n N D (rowsMul n n N (rowsMul n N n D cert.dirs) S)))

/-- **The generator** (untrusted): solves the equations of `c.withPorts ports` by Gaussian
elimination (`Cslib.LinearAlgebra.ratSolve`). -/
@[expose] def portCert (ports : Fin n → Port) (s : Fin n → Bool) : PortCert :=
  let c' := c.withPorts ports
  let N := c'.size
  let S := c.portRows ports s
  let D := c.portRows ports fun k => !s k
  let A : RatTable := ⟨N + n, N, c'.fRows ++ S⟩
  let solve (rhs : List ℚ) := ((ratSolve ⟨A, rhs⟩).solution).getD []
  let y₀ := solve (c'.bList.map (- ·) ++ List.replicate n 0)
  let ds := (List.range n).map fun k =>
    solve (List.replicate N 0 ++ (List.range n).map fun j => if j = k then 1 else 0)
  let dirs := (List.range N).map fun j => ds.map (·.getD j 0)
  let T := rowsMap₂ (· - ·) n N D (rowsMul n n N (rowsMul n N n D dirs) S)
  let Ft : RatTable := ⟨N, N, ListMatrix.transpose N c'.fRows⟩
  let dual := (List.range n).map fun j => ((ratSolve ⟨Ft, T.getD j []⟩).solution).getD []
  { y₀, dirs, dual }

/-- The check of a port certificate against the equations of `c.withPorts ports` with zero input
and the rows of the free and dependent signals of the selection `s`. -/
@[expose] def checkPortCert (ports : Fin n → Port) (s : Fin n → Bool) (cert : PortCert) : Bool :=
  cert.check (c.withPorts ports).size n (c.withPorts ports).fRows (c.withPorts ports).bList
    (c.portRows ports s) (c.portRows ports fun k => !s k)

/-- An affine port relation: the dependent signals are `offset + matrix` times the free ones. -/
structure PortForm where
  /-- The dependent signals when the free ones are zero. -/
  offset : List ℚ
  /-- The matrix from the free to the dependent signals (`n × n`). -/
  matrix : List (List ℚ)

@[expose] section

deriving instance DecidableEq for PortForm

end

/-- The relation a port certificate describes: the offset `D y₀` and the matrix `D · dirs`, with
`D` the rows of the dependent signals. -/
@[expose] def portCertForm (ports : Fin n → Port) (s : Fin n → Bool) (cert : PortCert) :
    PortForm :=
  ⟨rowsMulVec n (c.withPorts ports).size (c.portRows ports fun k => !s k) cert.y₀,
    rowsMul n (c.withPorts ports).size n (c.portRows ports fun k => !s k) cert.dirs⟩

/-- **The port behaviour computed over `ℚ`**, for zero input and the selection `s` of free
signals, or `none` if the generated certificate is not accepted. -/
@[expose] def portForm? (ports : Fin n → Port) (s : Fin n → Bool) : Option PortForm :=
  let cert := c.portCert ports s
  if c.checkPortCert ports s cert then some (c.portCertForm ports s cert) else none

variable {c}

private theorem probeRows_mulVec_of_length (c : Netlist) {probes : List Probe} {m : ℕ}
    (hm : probes.length = m) (φ : Fin c.nodes → ℝ) (i : Fin c.branches.length → ℝ) :
    realOfRows m c.size (c.probeRows probes) *ᵥ Fin.append φ i =
      fun o => (probes.get (o.cast hm.symm)).eval φ i := by
  subst hm
  exact c.probeRows_mulVec probes φ i

/-- The selection rows read the selected port signals. -/
private theorem portRows_mulVec (ports : Fin n → Port) (s : Fin n → Bool)
    (φ : Fin (c.withPorts ports).nodes → ℝ) (i : Fin (c.withPorts ports).branches.length → ℝ) :
    realOfRows n (c.withPorts ports).size (c.portRows ports s) *ᵥ Fin.append φ i =
      portSelect s (fun k => potential φ (ports k).pos - potential φ (ports k).neg)
        (fun k => potential φ (c.portNode k)) := by
  have key : ∀ (m : ℕ) (h₁ : n = m) (h₂ : m = n) (k : Fin n), Fin.cast h₂ (Fin.cast h₁ k) = k :=
    fun _ _ _ _ => Fin.ext rfl
  rw [portRows, probeRows_mulVec_of_length _ (List.length_ofFn) φ i]
  funext k
  rw [List.get_ofFn, key]
  simp only [portSelect]
  split_ifs <;> simp [Probe.eval, potential]

private theorem portSelect_eq_iff {s : Fin n → Bool} {V I V' I' : Fin n → ℝ} :
    (portSelect s V I = portSelect s V' I' ∧
      portSelect (fun k => !s k) V I = portSelect (fun k => !s k) V' I') ↔ V = V' ∧ I = I' := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨funext fun k => ?_, funext fun k => ?_⟩ <;>
    · have e₁ := congrFun h₁ k
      have e₂ := congrFun h₂ k
      cases h : s k <;> simp_all [portSelect]
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- **Soundness of the port certificate check.** For a well-formed netlist with well-formed ports
and an accepted certificate `cert` for the selection `s`, with zero input the port voltages `V`
and currents `I` are a DC port behaviour exactly when the dependent signals are the offset plus
the matrix of `portCertForm` times the free signals. -/
theorem dcPortBehavior_iff_of_checkPortCert (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) {s : Fin n → Bool} {cert : PortCert}
    (hcert : c.checkPortCert ports s cert = true) (V I : Fin n → ℝ) :
    c.DCPortBehavior ports 0 V I ↔
      portSelect (fun k => !s k) V I =
        realOfList n (c.portCertForm ports s cert).offset +
          realOfRows n n (c.portCertForm ports s cert).matrix *ᵥ portSelect s V I := by
  have hc' := withPorts_check hc hp
  simp only [checkPortCert, PortCert.check, Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hcert
  have h0' : realOfRows (c.withPorts ports).size (c.withPorts ports).size
      (c.withPorts ports).fRows *ᵥ realOfList _ cert.y₀ +
      realOfList _ (c.withPorts ports).bList = 0 :=
    isEquilibrium_of_isEquilibriumRows (m := 0) (E := []) (G := []) h0
  have h1' : realOfRows n (c.withPorts ports).size (c.portRows ports s) *ᵥ
      realOfList _ cert.y₀ = 0 :=
    realOfRows_mulVec_eq_zero_of_sumIsZero h1
  have h2' := realOfRows_eq_zero h2
  rw [← realOfRows_mul] at h2'
  have h3' := realOfRows_eq_one h3
  rw [← realOfRows_mul] at h3'
  have h4' := realOfRows_eq_zero h4
  rw [← realOfRows_sub, ← realOfRows_sub, ← realOfRows_mul, ← realOfRows_mul,
    ← realOfRows_mul] at h4'
  dsimp only [portCertForm]
  rw [← realOfRows_mulVec, ← realOfRows_mul, ← exists_mulVec_eq_iff_of_cert h0' h1' h2' h3'
    (sub_eq_zero.1 h4')]
  constructor
  · rintro ⟨φ, i, hop, hk⟩
    replace hop := (isOperatingPoint_iff hc').1 hop
    erw [mulVec_zero, add_zero] at hop
    have hV : V = fun k => potential φ (ports k).pos - potential φ (ports k).neg :=
      funext fun k => (hk k).1
    have hI : I = fun k : Fin n => potential φ (c.portNode k) := funext fun k => (hk k).2
    refine ⟨Fin.append φ i, hop, ?_, ?_⟩ <;> rw [portRows_mulVec, hV, hI]
  · rintro ⟨z, hz, hS, hD⟩
    have hz' := Fin.append_castAdd_natAdd (f := z)
    refine ⟨fun j => z (Fin.castAdd _ j), fun b => z (Fin.natAdd _ b), ?_, fun k => ?_⟩
    · refine (isOperatingPoint_iff hc').2 ?_
      erw [mulVec_zero, add_zero, hz']
      exact hz
    · rw [← hz', portRows_mulVec] at hS hD
      have := (portSelect_eq_iff.1 ⟨hS, hD⟩)
      exact ⟨(congrFun this.1 k).symm, (congrFun this.2 k).symm⟩

/-- **Soundness of the computed port behaviour.** For a well-formed netlist with well-formed
ports, if `portForm? ports s` returns `f`, then with zero input the port voltages `V` and
currents `I` are a DC port behaviour exactly when the dependent signals are `f.offset` plus
`f.matrix` times the free signals. -/
theorem dcPortBehavior_iff_of_portForm (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) {s : Fin n → Bool} {f : PortForm}
    (h : c.portForm? ports s = some f) (V I : Fin n → ℝ) :
    c.DCPortBehavior ports 0 V I ↔
      portSelect (fun k => !s k) V I =
        realOfList n f.offset + realOfRows n n f.matrix *ᵥ portSelect s V I := by
  dsimp only [portForm?] at h
  split at h
  · cases h
    exact dcPortBehavior_iff_of_checkPortCert hc hp (by assumption) V I
  · cases h

/-- **Impedance parameters of a netlist**, computed with test current sources at all ports:
`V = V₀ + Z I`, with `V₀` the open-circuit voltages. -/
theorem dcPortBehavior_iff_impedance (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) {f : PortForm}
    (h : c.portForm? ports (fun _ => true) = some f) (V I : Fin n → ℝ) :
    c.DCPortBehavior ports 0 V I ↔ V = realOfList n f.offset + realOfRows n n f.matrix *ᵥ I := by
  rw [dcPortBehavior_iff_of_portForm hc hp h]
  rfl

/-- **Admittance parameters of a netlist**, computed with test voltage sources at all ports:
`I = I₀ + Y V`, with `I₀` the short-circuit currents. -/
theorem dcPortBehavior_iff_admittance (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) {f : PortForm}
    (h : c.portForm? ports (fun _ => false) = some f) (V I : Fin n → ℝ) :
    c.DCPortBehavior ports 0 V I ↔ I = realOfList n f.offset + realOfRows n n f.matrix *ᵥ V := by
  rw [dcPortBehavior_iff_of_portForm hc hp h]
  rfl

/-! ### One-ports -/

/-- The DC port behaviour of the one-port `p` with zero input, in scalars: port voltage `v`,
current `i` into `p.pos`. -/
@[expose] def OneDC (c : Netlist) (p : Port) (v i : ℝ) : Prop := c.DCPortBehavior ![p] 0 ![v] ![i]

/-- The form of a one-port found by `classifyOnePort`. -/
inductive OnePortForm where
  /-- `v = vth + zth i`. -/
  | thevenin (vth zth : ℚ)
  /-- `i = iN + yN v`; returned only when no Thévenin form was found. -/
  | norton (iN yN : ℚ)
  /-- The netlist with the port driven has no operating point, for any port current. -/
  | noOperatingPoint
  /-- None of the above was certified. -/
  | unclassified

@[expose] section

deriving instance DecidableEq for OnePortForm

end

variable (c)

/-- **Classify a one-port** at zero input: the Thévenin form by MNA with a test current source,
else the Norton form with a test voltage source, else a certificate that there is no operating
point (a vector of the kernel basis of `Fᵀ` accepted by `Netlist.checkDCContradiction`). -/
@[expose] def classifyOnePort (p : Port) : OnePortForm :=
  match c.portForm? ![p] fun _ => true with
  | some f => .thevenin (f.offset.getD 0 0) ((f.matrix.getD 0 []).getD 0 0)
  | none =>
    match c.portForm? ![p] fun _ => false with
    | some f => .norton (f.offset.getD 0 0) ((f.matrix.getD 0 []).getD 0 0)
    | none =>
      let c' := c.withPorts ![p]
      let ws := ratKernelBasis ⟨c'.size, c'.size, ListMatrix.transpose c'.size c'.fRows⟩
      if ws.any (c'.checkDCContradiction []) then .noOperatingPoint else .unclassified

variable {c}

private theorem oneDC_iff_of_portForm (hc : c.check = true) {p : Port} (hp : p.check c = true)
    {b : Bool} {f : PortForm} (h : c.portForm? ![p] (fun _ => b) = some f) (v i : ℝ) :
    c.OneDC p v i ↔ (if b then v else i) =
      (f.offset.getD 0 0 : ℝ) + ((f.matrix.getD 0 []).getD 0 0 : ℝ) * (if b then i else v) := by
  rw [OneDC, dcPortBehavior_iff_of_portForm hc (fun k => by fin_cases k; exact hp) h, funext_iff,
    Fin.forall_fin_one]
  have h1 : ∀ l : List ℚ, realOfList 1 l 0 = (l.getD 0 0 : ℝ) := fun l => by
    change ((ofList 1 l 0 : ℚ) : ℝ) = _
    rw [ofList_apply]
    rfl
  cases b <;> simp [portSelect, mulVec, dotProduct, ofLists_apply, ofList_apply, h1]

/-- **Thévenin equivalent of a one-port**, computed: `v = vth + zth i` for every port current. -/
theorem oneDC_iff_of_classify_thevenin (hc : c.check = true) {p : Port}
    (hp : p.check c = true) {vth zth : ℚ} (h : c.classifyOnePort p = .thevenin vth zth)
    (v i : ℝ) : c.OneDC p v i ↔ v = vth + zth * i := by
  unfold classifyOnePort at h
  split at h
  · next f hf =>
    cases h
    simpa using oneDC_iff_of_portForm hc hp hf v i
  · split at h
    · cases h
    · dsimp only at h
      split_ifs at h

/-- **Norton equivalent of a one-port**, computed: `i = iN + yN v` for every port voltage. -/
theorem oneDC_iff_of_classify_norton (hc : c.check = true) {p : Port}
    (hp : p.check c = true) {iN yN : ℚ} (h : c.classifyOnePort p = .norton iN yN)
    (v i : ℝ) : c.OneDC p v i ↔ i = iN + yN * v := by
  unfold classifyOnePort at h
  split at h
  · cases h
  · split at h
    · next f hf =>
      cases h
      simpa using oneDC_iff_of_portForm hc hp hf v i
    · dsimp only at h
      split_ifs at h

/-- **A one-port without an operating point** is reported: no port voltage and current are
compatible with it, so it has neither a Thévenin nor a Norton equivalent. -/
theorem not_oneDC_of_classify_noOperatingPoint (hc : c.check = true) {p : Port}
    (hp : p.check c = true) (h : c.classifyOnePort p = .noOperatingPoint) (v i : ℝ) :
    ¬ c.OneDC p v i := by
  unfold classifyOnePort at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split_ifs at h with hw
      obtain ⟨w, -, hw⟩ := List.any_eq_true.1 hw
      rintro ⟨φ, j, hop, -⟩
      have hc' := withPorts_check (ports := ![p]) hc (fun k => by fin_cases k; exact hp)
      refine not_isTrajectoryOn_const_of_checkDCContradiction hc' hw uniqueDiffOn_univ
        univ_nonempty φ j ?_
      have h0 : (fun _ : ℝ => realOfList (c.withPorts ![p]).inputs []) = fun _ => 0 := by
        funext t k
        simp [realOfList, ofList_apply]
      rw [h0]
      exact hop

end Netlist

end Cslib.Electrical
