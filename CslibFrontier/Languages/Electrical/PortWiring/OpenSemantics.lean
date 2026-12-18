/-
Copyright (c) 2026 Matthew Doty, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.Port
public import CslibFrontier.Languages.Electrical.NetlistJoin
public import CslibFrontier.Languages.Electrical.PhasorCircuit

/-!
# Open port semantics of netlists

Connects `CslibFrontier.Languages.Electrical.Port` (`Netlist.withPorts`, `Netlist.DCPortBehavior`)
with the open-terminal semantics `Netlist.IsOpenTrajectoryOn` of
`CslibFrontier.Languages.Electrical.NetlistJoin`, and the phasor port behaviour
`Netlist.PhasorPortBehavior` of `CslibFrontier.Languages.Electrical.PhasorCircuit` with phasor
solutions whose terminal currents are the injected port currents.

## Main definitions

* `Cslib.Electrical.Port.incidence`, `Port.rename`, `Port.injection`.
* `Cslib.Electrical.Netlist.IsPortOperatingPoint`, `Cslib.Electrical.Netlist.IsPhasorPortSolution`.

## Main results

* `Netlist.dcPortBehavior_iff_isPortOperatingPoint`: the DC port behaviour of `Netlist.withPorts`
  is the existence of an operating point whose terminal currents equal the injected port currents.
* `Netlist.isPortOperatingPoint_iff_isOpenTrajectoryOn`: `IsPortOperatingPoint` agrees with the
  open semantics `Netlist.IsOpenTrajectoryOn` when the ports' non-ground endpoints lie in `T`.
* `Netlist.isPhasor_withPorts_iff`, `Netlist.phasorPortBehavior_iff_isPhasorPortSolution`: the
  same for the phasor port behaviour at a complex frequency.
-/

public section

open Set

namespace Cslib.Electrical

namespace Port

/-- `1` at the terminal where the port current enters, `-1` at the terminal where it leaves, `0`
elsewhere (and at both if the two terminals coincide). This is `Branch.incidence` of any branch
from `p.pos` to `p.neg`. -/
@[expose] def incidence (p : Port) (x : ℕ) : ℚ :=
  (if p.pos = x then 1 else 0) - (if p.neg = x then 1 else 0)

/-- The port with its terminals renamed by `f`. A part `P` renames its ports into global names by
`Port.rename P.node`. -/
@[expose] def rename (f : ℕ → ℕ) (p : Port) : Port := ⟨f p.pos, f p.neg⟩

/-- The current that the port currents `J` inject into node `x`: the sum of the currents of the
ports entering at `x`, minus those of the ports leaving at `x`. The currents are real (DC) or
complex phasors. -/
@[expose] def injection {K : Type*} [DivisionRing K] {n : ℕ} (ports : Fin n → Port) (J : Fin n → K)
    (x : ℕ) : K :=
  ∑ j, ((ports j).incidence x : K) * J j

/-- If no port in `P` connects to node `y`, the injected current at `y` is zero. -/
theorem injection_eq_zero {K' : Type*} [DivisionRing K'] {m : ℕ} {P : Fin m → Port}
    (K : Fin m → K') {y : ℕ}
    (h : ∀ j, (P j).pos ≠ y ∧ (P j).neg ≠ y) : Port.injection P K y = 0 :=
  Finset.sum_eq_zero fun j _ => by simp [Port.incidence, (h j).1, (h j).2]

end Port

namespace Netlist

variable {c : Netlist} {n : ℕ}

/-- Reading `potential Φ` at a 1-based non-ground node `y ≤ Nn`. -/
theorem potential_of {α : Type*} [Zero α] {Nn : ℕ} (Φ : Fin Nn → α) {y : ℕ} (hy : y ≠ 0)
    (hyN : y ≤ Nn) :
    potential Φ y = Φ ⟨y - 1, by omega⟩ := by
  unfold potential
  rw [dite_eq_left (show y ≠ 0 ∧ y - 1 < Nn from ⟨hy, by omega⟩)]

/-- The ground node `0` always has potential `0`. -/
theorem potential_zero {α : Type*} [Zero α] {a : ℕ} (ψ : Fin a → α) : potential ψ 0 = 0 := by
  simp [potential]

variable (c) in
/-- **A DC operating point with the port currents injected**: constant potentials `φ` and branch
currents `i` such that every branch obeys its element law with the constant input `u`, and the
current leaving each non-ground node through the branches of `c` is the current that the port
currents `J` inject there. -/
structure IsPortOperatingPoint (ports : Fin n → Port) (u : Fin c.inputs → ℝ)
    (φ : Fin c.nodes → ℝ) (i : Fin c.branches.length → ℝ) (J : Fin n → ℝ) : Prop where
  /-- The element law of each branch, at every time. -/
  law : ∀ t b, (c.branches.get b).elem.Law
    (fun _ => potential φ (c.branches.get b).pos - potential φ (c.branches.get b).neg)
    (fun _ => i b) (fun _ => φ) (fun _ => u) univ t
  /-- Kirchhoff's current law with the injected port currents. -/
  kcl : ∀ k : Fin c.nodes,
    c.terminalCurrent i ((k : ℕ) + 1) = Port.injection ports J ((k : ℕ) + 1)

private theorem potential_append_left {α : Type*} [Zero α] {a b : ℕ} (φ : Fin a → α)
    (ψ : Fin b → α) {x : ℕ}
    (hx : x ≤ a) : potential (Fin.append φ ψ) x = potential φ x := by
  by_cases h0 : x = 0
  · simp [h0, potential]
  · rw [potential_of _ h0 (by omega), potential_of _ h0 hx]
    exact Fin.append_left φ ψ ⟨x - 1, by omega⟩

private theorem potential_append_right {α : Type*} [Zero α] {a b : ℕ} (φ : Fin a → α)
    (ψ : Fin b → α) (j : Fin b) :
    potential (Fin.append φ ψ) (a + j + 1) = ψ j := by
  rw [potential_of _ (by omega) (by omega)]
  have : (⟨a + j + 1 - 1, by omega⟩ : Fin (a + b)) = Fin.natAdd a j := Fin.ext (by simp)
  rw [this, Fin.append_right]

private theorem law_append_iff {e : Element} {a b m m' : ℕ} (he : e.check a m = true)
    (φ : Fin a → ℝ) (ψ : Fin b → ℝ) (v i : ℝ → ℝ) (w : ℝ → Fin m' → ℝ) (s : Set ℝ) (t : ℝ) :
    e.Law v i (fun _ => Fin.append φ ψ) w s t ↔ e.Law v i (fun _ => φ) w s t := by
  cases e <;> simp_all [Element.Law, Element.check, potential_append_left]

private theorem forall_split {a b d : ℕ} (h : d = a + b) (P : Fin d → Prop) :
    (∀ x, P x) ↔ (∀ x : Fin a, P ⟨x, by omega⟩) ∧ ∀ y : Fin b, P ⟨a + y, by omega⟩ := by
  subst h
  exact ⟨fun h => ⟨fun x => h _, fun y => h _⟩, fun h x => Fin.addCases (fun x => h.1 x)
    (fun y => h.2 y) x⟩

/-- The currents of the branches of `c` among the branch currents of `c.withPorts ports`. -/
@[expose] def innerCurrents {α : Type*} (ports : Fin n → Port)
    (i : Fin (c.withPorts ports).branches.length → α) (b : Fin c.branches.length) : α :=
  i ⟨b, lt_length_withPorts ports b⟩

/-- The currents of the port branches among the branch currents of `c.withPorts ports`. -/
@[expose] def portCurrents {α : Type*} (ports : Fin n → Port)
    (i : Fin (c.withPorts ports).branches.length → α) (j : Fin n) : α :=
  i ⟨c.branches.length + j, add_lt_length_withPorts ports j⟩

private theorem terminalCurrent_withPorts {K : Type*} [DivisionRing K] (ports : Fin n → Port)
    (i : Fin (c.withPorts ports).branches.length → K) (x : ℕ) :
    (c.withPorts ports).terminalCurrent i x =
      c.terminalCurrent (innerCurrents ports i) x -
        Port.injection ports (portCurrents ports i) x := by
  rw [terminalCurrent, sum_withPorts ports, terminalCurrent, Port.injection,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [get_withPorts_left ports b.isLt]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [get_withPorts_right]
    simp only [Branch.incidence, Port.incidence, portCurrents]
    rw [← neg_mul, ← Rat.cast_neg, neg_sub]

private theorem incidence_eq_zero_of_check (hc : c.check = true) (b : Fin c.branches.length)
    {x : ℕ} (hx : c.nodes < x) : (c.branches.get b).incidence x = 0 := by
  simp only [check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h1, h2⟩, -⟩ := hc (c.branches.get b) (List.get_mem c.branches b)
  have h3 : (c.branches.get b).pos ≠ x := by omega
  have h4 : (c.branches.get b).neg ≠ x := by omega
  simp only [Branch.incidence, List.get_eq_getElem] at h3 h4 ⊢
  simp [h3, h4]

private theorem injection_eq_zero_of_check {K : Type*} [DivisionRing K] {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) (J : Fin n → K) {x : ℕ} (hx : c.nodes < x) :
    Port.injection ports J x = 0 := by
  refine Port.injection_eq_zero J fun j => ?_
  have := hp j
  simp only [Port.check, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

private theorem terminalCurrent_eq_zero_of_check {K : Type*} [DivisionRing K] (hc : c.check = true)
    (i : Fin c.branches.length → K) {x : ℕ} (hx : c.nodes < x) : c.terminalCurrent i x = 0 :=
  Finset.sum_eq_zero fun b _ => by rw [incidence_eq_zero_of_check hc b hx]; simp

private theorem branch_check_of_check (hc : c.check = true) (b : Fin c.branches.length) :
    (c.branches.get b).pos ≤ c.nodes ∧ (c.branches.get b).neg ≤ c.nodes ∧
      (c.branches.get b).elem.check c.nodes c.inputs := by
  simp only [check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc (c.branches.get b) (List.get_mem c.branches b)
  exact ⟨h1, h2, h3⟩

/-- Kirchhoff's current law of `c.withPorts ports` is that of `c` with the port currents
injected, over any scalars (shared by the DC and the phasor semantics). -/
private theorem kcl_withPorts_iff {K : Type*} [DivisionRing K] (hc : c.check = true)
    {ports : Fin n → Port} (hp : ∀ k, (ports k).check c = true)
    (i : Fin (c.withPorts ports).branches.length → K) :
    (∀ k : Fin (c.withPorts ports).nodes,
      (c.withPorts ports).terminalCurrent i ((k : ℕ) + 1) = 0) ↔
      ∀ k : Fin c.nodes, c.terminalCurrent (innerCurrents ports i) ((k : ℕ) + 1) =
        Port.injection ports (portCurrents ports i) ((k : ℕ) + 1) := by
  constructor
  · intro h k
    have := h (Fin.castAdd n k)
    rw [terminalCurrent_withPorts] at this
    simpa [sub_eq_zero] using this
  · intro hk k
    rw [terminalCurrent_withPorts, sub_eq_zero]
    by_cases hk' : (k : ℕ) < c.nodes
    · exact hk ⟨k, hk'⟩
    · rw [terminalCurrent_eq_zero_of_check hc _ (by omega),
        injection_eq_zero_of_check hp _ (by omega)]

/-- **Operating points of the netlist with its ports driven**, split into the branches of `c` and
the port branches: the potentials are `Fin.append φ I`, with `I` the port currents on the port
nodes, and the currents of the port branches are `I`. -/
theorem isOperatingPoint_withPorts_iff (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) {u : Fin c.inputs → ℝ} {φ : Fin c.nodes → ℝ}
    {I : Fin n → ℝ} {i : Fin (c.withPorts ports).branches.length → ℝ} :
    (c.withPorts ports).IsOperatingPoint u (Fin.append φ I) i ↔
      c.IsPortOperatingPoint ports u φ (innerCurrents ports i) I ∧ portCurrents ports i = I := by
  have hc' := branch_check_of_check hc
  have hlaw : ∀ t, (∀ b, ((c.withPorts ports).branches.get b).elem.Law
      (fun _ => potential (Fin.append φ I) ((c.withPorts ports).branches.get b).pos -
        potential (Fin.append φ I) ((c.withPorts ports).branches.get b).neg)
      (fun _ => i b) (fun _ => Fin.append φ I) (fun _ => u) univ t) ↔
      (∀ b, (c.branches.get b).elem.Law
        (fun _ => potential φ (c.branches.get b).pos - potential φ (c.branches.get b).neg)
        (fun _ => innerCurrents ports i b) (fun _ => φ) (fun _ => u) univ t) ∧
      portCurrents ports i = I := by
    intro t
    rw [forall_split (length_withPorts ports)]
    refine and_congr (forall_congr' fun b => ?_) ?_
    · rw [get_withPorts_left ports b.isLt, law_append_iff (hc' b).2.2,
        potential_append_left _ _ (hc' b).1, potential_append_left _ _ (hc' b).2.1]
      rfl
    · rw [funext_iff]
      refine forall_congr' fun j => ?_
      rw [get_withPorts_right]
      simp only [Element.Law, potential_append_right, portCurrents, portNode]
      simp [potential]
  constructor
  · rintro ⟨hkcl, hl⟩
    obtain ⟨hl', hr⟩ := (hlaw 0).1 (hl 0 (mem_univ _))
    subst hr
    exact ⟨⟨fun t => ((hlaw t).1 (hl t (mem_univ _))).1,
      (kcl_withPorts_iff hc hp i).1 (hkcl 0 (mem_univ _))⟩, rfl⟩
  · rintro ⟨⟨hl, hk⟩, rfl⟩
    exact ⟨fun t _ => (kcl_withPorts_iff hc hp i).2 hk, fun t _ => ((hlaw t).2 ⟨hl t, rfl⟩)⟩

/-- Branch currents of `c` and port currents combine into branch currents of
`c.withPorts ports`. -/
theorem exists_withPorts_currents {α : Type*} (ports : Fin n → Port)
    (i : Fin c.branches.length → α) (I : Fin n → α) :
    ∃ i' : Fin (c.withPorts ports).branches.length → α,
      innerCurrents ports i' = i ∧ portCurrents ports i' = I := by
  refine ⟨fun b => if hb : (b : ℕ) < c.branches.length then i ⟨b, hb⟩ else
    I ⟨b - c.branches.length, by
      have hblt := b.isLt
      have hlen := length_withPorts (c := c) ports
      omega⟩, ?_, ?_⟩
  · funext b
    simp [innerCurrents]
  · funext j
    simp [portCurrents]

/-- The argument shared by `dcPortBehavior_iff_isPortOperatingPoint` and
`phasorPortBehavior_iff_isPhasorPortSolution`, for any scalars: if the solutions `Sol` of
`c.withPorts ports` split into port solutions `PSol` of `c` and the port currents (as in
`isOperatingPoint_withPorts_iff`), then the port behaviour read off `Sol` is the existence of a
port solution with the port voltages. -/
private theorem portBehavior_iff_of_withPorts_iff {K : Type*} [AddGroup K] {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true)
    (Sol : (Fin (c.withPorts ports).nodes → K) → (Fin (c.withPorts ports).branches.length → K) →
      Prop)
    (PSol : (Fin c.nodes → K) → (Fin c.branches.length → K) → (Fin n → K) → Prop)
    (hS : ∀ (φ : Fin c.nodes → K) (I : Fin n → K) i,
      Sol (Fin.append φ I) i ↔ PSol φ (innerCurrents ports i) I ∧ portCurrents ports i = I)
    {V I : Fin n → K} :
    (∃ φ i, Sol φ i ∧ ∀ k, V k = potential φ (ports k).pos - potential φ (ports k).neg ∧
      I k = potential φ (c.portNode k)) ↔
      ∃ φ i, PSol φ i I ∧ ∀ k, V k = potential φ (ports k).pos - potential φ (ports k).neg := by
  have hpos : ∀ k, (ports k).pos ≤ c.nodes ∧ (ports k).neg ≤ c.nodes := fun k => by
    simpa [Port.check] using hp k
  constructor
  · rintro ⟨φ', i, hop, hk⟩
    obtain ⟨φ, ψ, rfl⟩ : ∃ (φ : Fin c.nodes → K) (ψ : Fin n → K), φ' = Fin.append φ ψ :=
      ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    obtain rfl : ψ = I := funext fun j => by
      rw [(hk j).2, portNode]
      exact (potential_append_right φ ψ j).symm
    refine ⟨φ, _, ((hS _ _ _).1 hop).1, fun k => ?_⟩
    rw [(hk k).1]
    exact congrArg₂ (· - ·) (potential_append_left φ ψ (hpos k).1)
      (potential_append_left φ ψ (hpos k).2)
  · rintro ⟨φ, i, h, hV⟩
    obtain ⟨i', hl, hr⟩ := exists_withPorts_currents (c := c) ports i I
    refine ⟨Fin.append φ I, i', (hS _ _ _).2 ⟨hl ▸ h, hr⟩, fun k => ⟨?_, ?_⟩⟩
    · rw [hV k]
      exact (congrArg₂ (· - ·) (potential_append_left φ I (hpos k).1)
        (potential_append_left φ I (hpos k).2)).symm
    · rw [portNode]
      exact (potential_append_right φ I k).symm

/-- **The DC port behaviour is the open semantics with the port currents injected**: the port
voltages `V` and currents `I` are a DC port behaviour exactly when the netlist has an operating
point whose terminal currents are the currents that `I` injects. -/
theorem dcPortBehavior_iff_isPortOperatingPoint (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) {u : Fin c.inputs → ℝ} {V I : Fin n → ℝ} :
    c.DCPortBehavior ports u V I ↔ ∃ φ i, c.IsPortOperatingPoint ports u φ i I ∧
      ∀ k, V k = potential φ (ports k).pos - potential φ (ports k).neg :=
  portBehavior_iff_of_withPorts_iff hp (fun φ i => (c.withPorts ports).IsOperatingPoint u φ i)
    (c.IsPortOperatingPoint ports u) fun _ _ _ => isOperatingPoint_withPorts_iff hc hp

/-- **Port operating points in the open semantics** (`Netlist.IsOpenTrajectoryOn`): if every
non-ground terminal of a port is in `T`, an operating point with injected port currents is an
open DC trajectory with terminals `T` whose terminal currents at `T` are the injected ones. -/
theorem isPortOperatingPoint_iff_isOpenTrajectoryOn {ports : Fin n → Port} {T : List ℕ}
    (hT : ∀ j, ((ports j).pos ≠ 0 → (ports j).pos ∈ T) ∧ ((ports j).neg ≠ 0 → (ports j).neg ∈ T))
    {u : Fin c.inputs → ℝ} {φ : Fin c.nodes → ℝ} {i : Fin c.branches.length → ℝ}
    {J : Fin n → ℝ} :
    c.IsPortOperatingPoint ports u φ i J ↔
      c.IsOpenTrajectoryOn T (fun _ => u) (fun _ => φ) (fun _ => i) univ ∧
        ∀ k : Fin c.nodes, (k : ℕ) + 1 ∈ T →
          c.terminalCurrent i ((k : ℕ) + 1) = Port.injection ports J ((k : ℕ) + 1) := by
  have h0 : ∀ k : Fin c.nodes, (k : ℕ) + 1 ∉ T → Port.injection ports J ((k : ℕ) + 1) = 0 :=
    fun k hk => Port.injection_eq_zero J fun j =>
      ⟨fun h => hk (h ▸ (hT j).1 (by omega)), fun h => hk (h ▸ (hT j).2 (by omega))⟩
  constructor
  · rintro ⟨hl, hk⟩
    exact ⟨⟨fun _ _ k hkT => (hk k).trans (h0 k hkT), fun t _ b => hl t b⟩, fun k _ => hk k⟩
  · rintro ⟨⟨hkcl, hl⟩, hk⟩
    refine ⟨fun t b => hl t (mem_univ _) b, fun k => ?_⟩
    by_cases hkT : (k : ℕ) + 1 ∈ T
    · exact hk k hkT
    · rw [hkcl 0 (mem_univ _) k hkT, h0 k hkT]

/-! ### Phasor port solutions -/

variable (c) in
/-- **A phasor port solution** at the complex frequency `s` (the phasor counterpart of
`Netlist.IsPortOperatingPoint`): complex potentials `φ` and branch currents `i` such that every
branch obeys its phasor law with zero input, and the current leaving each non-ground node through
the branches of `c` is the current that the port currents `J` inject there. -/
structure IsPhasorPortSolution (ports : Fin n → Port) (s : ℂ) (φ : Fin c.nodes → ℂ)
    (i : Fin c.branches.length → ℂ) (J : Fin n → ℂ) : Prop where
  /-- The phasor law of each branch, with zero input. -/
  law : ∀ b, (c.branches.get b).elem.PhasorLaw s (c.branchVoltage φ b) (i b) φ
    (0 : Fin c.inputs → ℂ)
  /-- Kirchhoff's current law with the injected port currents. -/
  kcl : ∀ k : Fin c.nodes,
    c.terminalCurrent i ((k : ℕ) + 1) = Port.injection ports J ((k : ℕ) + 1)

private theorem phasorLaw_append_iff {e : Element} {a b m m' : ℕ} (he : e.check a m = true)
    (φ : Fin a → ℂ) (ψ : Fin b → ℂ) (s v i : ℂ) :
    e.PhasorLaw s v i (Fin.append φ ψ) (0 : Fin m' → ℂ) ↔ e.PhasorLaw s v i φ (0 : Fin m → ℂ) := by
  cases e <;> simp_all [Element.PhasorLaw, Element.check, potential_append_left, inputValue_zero]

/-- **Phasor solutions of the netlist with its ports driven**, split into the branches of `c` and
the port branches (the phasor counterpart of `Netlist.isOperatingPoint_withPorts_iff`). -/
theorem isPhasor_withPorts_iff (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) {s : ℂ} {φ : Fin c.nodes → ℂ} {I : Fin n → ℂ}
    {i : Fin (c.withPorts ports).branches.length → ℂ} :
    (c.withPorts ports).IsPhasor s 0 (Fin.append φ I) i ↔
      c.IsPhasorPortSolution ports s φ (innerCurrents ports i) I ∧ portCurrents ports i = I := by
  have hc' := branch_check_of_check hc
  have hlaw : (∀ b, ((c.withPorts ports).branches.get b).elem.PhasorLaw s
      ((c.withPorts ports).branchVoltage (Fin.append φ I) b) (i b) (Fin.append φ I)
        (0 : Fin c.inputs → ℂ)) ↔
      (∀ b, (c.branches.get b).elem.PhasorLaw s (c.branchVoltage φ b)
        (innerCurrents ports i b) φ (0 : Fin c.inputs → ℂ)) ∧ portCurrents ports i = I := by
    have hpa : ∀ x ≤ c.nodes,
        potential (Fin.append φ I : Fin (c.withPorts ports).nodes → ℂ) x = potential φ x :=
      fun x hx => potential_append_left φ I hx
    rw [forall_split (length_withPorts ports), funext_iff]
    refine and_congr (forall_congr' fun b => ?_) (forall_congr' fun j => ?_)
    · simp only [branchVoltage]
      rw [get_withPorts_left ports b.isLt]
      simp only [Fin.eta]
      rw [phasorLaw_append_iff (hc' b).2.2]
      erw [hpa _ (hc' b).1, hpa _ (hc' b).2.1]
      rfl
    · simp only [branchVoltage]
      rw [get_withPorts_right]
      simp only [Element.PhasorLaw, potential_append_right, portCurrents, portNode]
      simp [potential]
  constructor
  · rintro ⟨hkcl, hl⟩
    obtain ⟨hl', rfl⟩ := hlaw.1 hl
    exact ⟨⟨hl', (kcl_withPorts_iff hc hp i).1 hkcl⟩, rfl⟩
  · rintro ⟨⟨hl, hk⟩, rfl⟩
    exact ⟨(kcl_withPorts_iff hc hp i).2 hk, hlaw.2 ⟨hl, rfl⟩⟩

/-- **The phasor port behaviour is the existence of a phasor port solution** (the phasor
counterpart of `Netlist.dcPortBehavior_iff_isPortOperatingPoint`). -/
theorem phasorPortBehavior_iff_isPhasorPortSolution (hc : c.check = true) {ports : Fin n → Port}
    (hp : ∀ k, (ports k).check c = true) {s : ℂ} {V I : Fin n → ℂ} :
    c.PhasorPortBehavior ports s V I ↔ ∃ φ i, c.IsPhasorPortSolution ports s φ i I ∧
      ∀ k, V k = potential φ (ports k).pos - potential φ (ports k).neg :=
  portBehavior_iff_of_withPorts_iff hp (fun φ i => (c.withPorts ports).IsPhasor s 0 φ i)
    (c.IsPhasorPortSolution ports s) fun _ _ _ => isPhasor_withPorts_iff hc hp

end Netlist

end Cslib.Electrical
